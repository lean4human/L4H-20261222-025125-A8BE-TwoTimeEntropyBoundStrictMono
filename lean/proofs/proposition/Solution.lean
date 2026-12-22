import Target
import Mathlib

theorem wishpool_solution : wishpool_target_prop := by
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let arg := fun a : ℝ => (1 + a + Real.sqrt (1 - 2 * a)) / 4
  have argContinuous : Continuous arg := by dsimp [arg]; fun_prop
  have argPos (a : ℝ) (ha : 0 ≤ a) : 0 < arg a := by
    dsimp [arg]
    positivity
  have identity (a : ℝ) (ha : a ≤ 1 / 2) :
      8 * arg a = 4 - (1 - Real.sqrt (1 - 2 * a)) ^ 2 := by
    have sq := Real.sq_sqrt (show 0 ≤ 1 - 2 * a by linarith)
    dsimp [arg]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy xy
    have insideY : 0 ≤ 1 - 2 * y := by linarith [hy.2]
    have rootLT := Real.sqrt_lt_sqrt insideY (show 1 - 2 * y < 1 - 2 * x by linarith)
    have rootLe : Real.sqrt (1 - 2 * x) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1 - 2 * x ≤ 1 by linarith [hx.1])
    have gapX : 0 ≤ 1 - Real.sqrt (1 - 2 * x) := by linarith
    have gapY : 0 ≤ 1 - Real.sqrt (1 - 2 * y) := by linarith
    have sqLT : (1 - Real.sqrt (1 - 2 * x)) ^ 2 < (1 - Real.sqrt (1 - 2 * y)) ^ 2 :=
      (sq_lt_sq₀ gapX gapY).mpr (by linarith)
    have argsLT : arg y < arg x := by
      linarith [identity x hx.2, identity y hy.2]
    have logsLT := Real.log_lt_log (argPos y hy.1) argsLT
    change -Real.log (arg x) / Real.log 2 < -Real.log (arg y) / Real.log 2
    exact div_lt_div_of_pos_right (neg_lt_neg logsLT) logTwoPos
  · have logContinuous : ContinuousOn (Real.log ∘ arg) (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine Real.continuousOn_log.comp argContinuous.continuousOn ?_
      intro a ha
      exact Set.mem_compl_singleton_iff.mpr (argPos a ha.1).ne'
    exact logContinuous.neg.div_const _
  · have h : arg 0 = (2 : ℝ)⁻¹ := by norm_num [arg]
    change -Real.log (arg 0) / Real.log 2 = 1
    rw [h, Real.log_inv, neg_neg, div_self logTwoPos.ne']
  · have h : arg (1 / 2) = (8 / 3 : ℝ)⁻¹ := by norm_num [arg]
    change -Real.log (arg (1 / 2)) / Real.log 2 = Real.log (8 / 3) / Real.log 2
    rw [h, Real.log_inv, neg_neg]
