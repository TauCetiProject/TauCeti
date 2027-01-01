/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.RoughPath.RoughIntegral.ContinuousIntegrand
import TauCeti.Topology.MetricSpace.Holder

/-!
# Consistency of the rough integral with the Riemann integral

For a path `X : ℝ → ℝ^d` of class `C¹`, the rough integral against its canonical lift
`canonicalLift X s t = ∫_s^t (X r - X s) ⊗ X' r dr` is the Riemann integral: for every integrand
`Y` controlled by `X` on `[0, T]` with exponent `0 < α`, whatever its Gubinelli derivative `Y'`,
`∫_s^t Y dX = ∫_s^t Y r (X' r) dr` for `0 ≤ s ≤ t ≤ T`. More generally, for the lift
`canonicalLift X s t + (t - s) A` with a fixed second-level tensor `A` the rough integral acquires
the area correction `∫_s^t contract2 (Y' r) A dr`. The identity holds for every `A`; antisymmetry
of `A` matters only for the perturbed lift to be weakly geometric, which is not used here.

We first lower the control exponent to `β = min α 1`. Since `X` is Lipschitz on `[0, T]`,
both `Y` and `Y'` are `β`-Hölder there. We then apply
`TauCeti.roughIntegral_canonicalLift_add_smul_of_continuousOn`, which splits the dyadic sums
into the canonical part and the Riemann sums for the area correction.

## Main results

* `TauCeti.roughIntegral_canonicalLift_add_smul`: the rough integral against
  `canonicalLift X + (t - s) A` is `∫ Y r (X' r) dr + ∫ contract2 (Y' r) A dr`.
* `TauCeti.roughIntegral_canonicalLift`: the rough integral against the canonical lift of a `C¹`
  path is the Riemann integral `∫_s^t Y r (X' r) dr`.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Section 4.2
  (the rough integral is the Riemann–Stieltjes integral for smooth paths, and the effect of
  perturbing the area of a rough path).
-/

public section

noncomputable section

open Set

namespace TauCeti

open RoughPath

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [CompleteSpace W]

/-- **Area correction of the rough integral.** For a `C¹` path `X`, a fixed tensor `A`, and `Y`
controlled by `X` on `[0, T]` with Gubinelli derivative `Y'`, `0 < α`, the rough integral
against the lift `canonicalLift X u v + (v - u) A` is
`∫_s^t Y r (X' r) dr + ∫_s^t contract2 (Y' r) A dr` for `0 ≤ s ≤ t ≤ T`. -/
theorem roughIntegral_canonicalLift_add_smul {α T : ℝ} (hα : 0 < α)
    {X : ℝ → Vec d} (hX : ContDiff ℝ 1 X) {Y : ℝ → Vec d →L[ℝ] W}
    {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y') (A : Ten2 d)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    roughIntegral X (fun u v ↦ canonicalLift X u v + (v - u) • A) Y Y' s t =
      (∫ r in s..t, Y r (deriv X r)) + ∫ r in s..t, contract2 (Y' r) A := by
  have hβ : 0 < min α 1 := lt_min hα one_pos
  have hYβ := hY.of_exponent_le (min_le_left α 1)
  have hXβ := (isHolderRoughPath_canonicalLift (T := T) (min_le_right α 1) hX).1.holder
  obtain ⟨C, hC⟩ := hYβ.exists_norm_sub_le hβ.le hXβ
  obtain ⟨D, hD⟩ := hY.deriv_holder
  have hsub := Icc_subset_Icc hs ht
  exact roughIntegral_canonicalLift_add_smul_of_continuousOn hst
    (fun r _ ↦ (hX.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt)
    (hX.continuous_deriv le_rfl).continuousOn
    ((continuousOn_of_norm_sub_le_mul_rpow hβ hC).mono hsub)
    ((continuousOn_of_norm_sub_le_mul_rpow hα hD).mono hsub) A

/-- **Consistency of the rough integral.** For a `C¹` path `X` with its canonical lift and `Y`
controlled by `X` on `[0, T]`, `0 < α`, the rough integral is the Riemann integral
`∫_s^t Y r (X' r) dr` for `0 ≤ s ≤ t ≤ T`, whatever the Gubinelli derivative `Y'`. -/
theorem roughIntegral_canonicalLift {α T : ℝ} (hα : 0 < α) {X : ℝ → Vec d} (hX : ContDiff ℝ 1 X)
    {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}
    (hY : IsControlled α T X Y Y') {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    roughIntegral X (canonicalLift X) Y Y' s t = ∫ r in s..t, Y r (deriv X r) := by
  simpa using roughIntegral_canonicalLift_add_smul hα hX hY 0 hs hst ht

end TauCeti
