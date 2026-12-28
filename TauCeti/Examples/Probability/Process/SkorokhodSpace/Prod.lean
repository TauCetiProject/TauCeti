/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Prod

/-!
# Checks: addition of càdlàg paths is not continuous

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Prod` on the
paths `1_{[a, ∞)}`:

* addition of real paths is continuous at `(1_{[1, ∞)}, 1_{[2, ∞)})`, whose jump times differ, but
  not at `(1_{[1, ∞)}, -1_{[1, ∞)})`. So addition is not continuous, and the real càdlàg paths are
  not a topological group under pointwise addition;
* when `a i < 1` tends to `1`, the paths `1_{[a i, ∞)}` converge to `1_{[1, ∞)}`, but their sums
  `1_{[a i, 1)}` with `-1_{[1, ∞)}` do not converge to `0`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Problem 12.2, p. 137.
-/

open Filter Set TauCeti.Cadlag
open TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology

public noncomputable section

namespace TauCeti.Examples.CadlagProd

-- Addition is continuous at two paths which jump at different times.
example : ContinuousAt (fun p : Cadlag ℝ × Cadlag ℝ ↦ ofFun (⇑p.1 + ⇑p.2))
    (unitStep 1, unitStep 2) := by
  refine continuousAt_ofFun_add_iff.2 fun t ↦ ?_
  rcases eq_or_ne t 1 with rfl | ht
  · exact .inr (continuousAt_unitStep one_lt_two.ne)
  · exact .inl (continuousAt_unitStep ht)

/-- The path `-1_{[1, ∞)}`. -/
def negStep : Cadlag ℝ := map (- ·) (unitStep 1)

/-- The values of `-1_{[1, ∞)}`. -/
theorem negStep_apply (t : ℝ≥0) : negStep t = -unitStep 1 t :=
  map_apply _ continuous_neg t

/-- The path `-1_{[1, ∞)}` jumps at `1`. -/
theorem not_continuousAt_negStep : ¬ContinuousAt negStep 1 := fun h ↦
  not_continuousAt_unitStep one_pos <| h.neg.congr <| .of_forall fun t ↦ by
    simp [negStep_apply]

-- Addition is not continuous at `(1_{[1, ∞)}, -1_{[1, ∞)})`.
example : ¬ContinuousAt (fun p : Cadlag ℝ × Cadlag ℝ ↦ ofFun (⇑p.1 + ⇑p.2))
    (unitStep 1, negStep) := fun h ↦
  (continuousAt_ofFun_add_iff.1 h 1).elim (not_continuousAt_unitStep one_pos)
    not_continuousAt_negStep

/-- The values of `1_{[a, ∞)} + (-1_{[1, ∞)})`, which is `1_{[a, 1)}` for `a ≤ 1`. -/
theorem ofFun_unitStep_add_negStep_apply (a t : ℝ≥0) :
    ofFun (⇑(unitStep a) + ⇑negStep) t = unitStep a t - unitStep 1 t := by
  rw [coe_ofFun_add, Pi.add_apply, negStep_apply, sub_eq_add_neg]

-- When `a i < 1` tends to `1`, for instance `a i = 1 - 1 / i`, the sums `1_{[a i, 1)}` do not
-- converge to `1_{[1, ∞)} - 1_{[1, ∞)} = 0`, although both summands converge.
example {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → ℝ≥0} (ha : Tendsto a l (𝓝[<] 1)) :
    Tendsto (fun i ↦ unitStep (a i)) l (𝓝 (unitStep 1)) ∧
      ¬Tendsto (fun i ↦ ofFun (⇑(unitStep (a i)) + ⇑negStep)) l (𝓝 (const 0)) := by
  rw [tendsto_nhdsWithin_iff] at ha
  refine ⟨(tendsto_unitStep_nhds one_pos).comp ha.1, fun h ↦ ?_⟩
  -- The supremum on `[0, 1]` is `1` along the family and `0` for the limit.
  have hsup := (continuousAt_runningSup_apply (x := const 0) (t := 1)
    (by simpa using continuousAt_const)).tendsto.comp h
  refine absurd (ge_of_tendsto hsup (b := 1) ?_) (by simp)
  filter_upwards [ha.2] with i hi
  refine le_trans ?_ (le_runningSup _ (mem_Iio.1 hi).le)
  simp [ofFun_unitStep_add_negStep_apply, unitStep_apply, (mem_Iio.1 hi).not_ge]

end TauCeti.Examples.CadlagProd
