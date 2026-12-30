/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Resolvent
import TauCeti.Topology.Instances.Matrix

/-!
# The contour solution of the Sylvester equation over a cycle

Let `A` and `B` be complex square matrices of sizes `m` and `n`, and let `Γ` be a cycle that
avoids both spectra. If its winding numbers on the spectra of `A` and `B` are constant integers
`j` and `k`, respectively, then the normalized contour integral

`X = (2πi)⁻¹ ∫_Γ (z I - A)⁻¹ C (z I - B)⁻¹ dz`

solves `A X - X B = (j - k) • C` (`Matrix.sylvesterMap_cycleIntegral`). It is written with
Mathlib's `resolvent A z = (z I - A)⁻¹` and integrated for the spectral norm. A common extra turn
around both spectra therefore does not affect the solution.

When `j = k + 1`, the winding numbers force the spectra to be disjoint, so `X` is the only solution
of `A X - X B = C`, both as a matrix-valued integral
(`Matrix.sylvesterMap_eq_iff_eq_smul_cycleIntegral`) and with the integral taken entry by entry
(`Matrix.sylvesterMap_eq_iff_eq_cycleIntegral`). The circle formula
`Matrix.sylvesterMap_circleIntegral` takes `j = 1` and `k = 0`.

Applying `X ↦ A X - X B` to the integrand gives `(z I - A)⁻¹ C - C (z I - B)⁻¹`
(`Matrix.sylvesterMap_resolvent_mul_mul_resolvent`). The integral of the resolvent of `A` over
`Γ` is `2πi j I`, and that of the resolvent of `B` is `2πi k I`.

A circle need not separate disjoint spectra: every disc containing both `-1` and `1`
also contains `0`. A separating cycle always exists
(`TauCeti.Contour.Cycle.exists_separating_cycle_of_disjoint_spectrum`).

## Main results

* `Matrix.sylvesterMap_cycleIntegral`: the formula with arbitrary constant winding numbers.
* `Matrix.sylvesterMap_eq_iff_eq_smul_cycleIntegral`: the matrix-valued integral is the only
  solution for a difference of one.
* `Matrix.sylvesterMap_eq_iff_eq_cycleIntegral`: the same with the integral taken entry by entry.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015: Lemma 15.4 and
  (15.4), p. 372, for `A X + X B = C` over a circle (here with `B` replaced by `-B`).
-/

public section

open Complex TauCeti.Contour
open scoped Matrix.Norms.L2Operator Real

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Moving the Sylvester map under the integral leaves a difference of resolvent integrals. -/
private theorem sylvesterMap_integral_resolvent_mul_mul_resolvent
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {Γ : Cycle} (hA : Γ.IsIn (resolventSet ℂ A)) (hB : Γ.IsIn (resolventSet ℂ B)) :
    sylvesterMap A B (Cycle.integral (fun z => resolvent A z * C * resolvent B z) Γ) =
      Cycle.integral (resolvent A) Γ * C - C * Cycle.integral (resolvent B) Γ := by
  have ha := Cycle.continuousOn_resolvent hA
  have hb := Cycle.continuousOn_resolvent hB
  have hac : ContinuousOn (fun z => resolvent A z * C) (Cycle.trace Γ) :=
    ha.matrix_mul continuousOn_const
  have hcb : ContinuousOn (fun z => C * resolvent B z) (Cycle.trace Γ) :=
    continuousOn_const.matrix_mul hb
  have hs := Cycle.integral_comp_comm_of_continuousOn (hac.matrix_mul hb)
    (sylvesterMap A B).toContinuousLinearMap
  have hr := Cycle.integral_comp_comm_of_continuousOn ha
    (mulRightLinearMap m ℂ C).toContinuousLinearMap
  have hl := Cycle.integral_comp_comm_of_continuousOn hb
    (mulLeftLinearMap n ℂ C).toContinuousLinearMap
  simp only [LinearMap.coe_toContinuousLinearMap', mulRightLinearMap_apply,
    mulLeftLinearMap_apply] at hs hr hl
  rw [← hs, ← hr, ← hl]
  rw [← Cycle.integral_sub hac hcb]
  refine Cycle.integral_congr fun z hz => ?_
  exact sylvesterMap_resolvent_mul_mul_resolvent A B C (Cycle.isIn_iff.mp hA hz)
    (Cycle.isIn_iff.mp hB hz)

/-- **Sylvester equation on a general cycle.** Suppose the cycle avoids both spectra and
has constant integer winding numbers `j` on the spectrum of `A` and `k` on that of `B`.
The Sylvester map sends the normalized integral to `(j - k) • C`, which vanishes when
the cycle winds once around both spectra. -/
theorem sylvesterMap_cycleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {Γ : Cycle} (hA : Γ.IsIn (resolventSet ℂ A)) (hB : Γ.IsIn (resolventSet ℂ B))
    {j k : ℤ} (hj : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = j)
    (hk : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = k) :
    sylvesterMap A B ((2 * π * I)⁻¹ •
      Cycle.integral (fun z => resolvent A z * C * resolvent B z) Γ) = (j - k) • C := by
  rw [map_smul, sylvesterMap_integral_resolvent_mul_mul_resolvent A B C hA hB,
    Cycle.integral_resolvent_of_windingNumber_eq_int hA hj,
    Cycle.integral_resolvent_of_windingNumber_eq_int hB hk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [← sub_smul, smul_comm _ (j - k), inv_smul_smul₀ two_pi_I_ne_zero]

/-- **Matrix-valued solution on a separating cycle.** Suppose the cycle avoids both spectra.
If its winding number is `k + 1` on the spectrum of `A` and `k` on the spectrum of `B`
for some integer `k`, then `X = (2πi)⁻¹ ∫_Γ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, integrated for the
spectral norm, is the unique solution of `A X - X B = C`. -/
theorem sylvesterMap_eq_iff_eq_smul_cycleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {Γ : Cycle} (hA : Γ.IsIn (resolventSet ℂ A))
    (hB : Γ.IsIn (resolventSet ℂ B)) {k : ℤ}
    (ha : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = (k : ℂ) + 1)
    (hb : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = k) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ •
      Cycle.integral (fun z => resolvent A z * C * resolvent B z) Γ := by
  -- A common eigenvalue would have winding numbers `k + 1` and `k`.
  have hd : Disjoint (spectrum ℂ A) (spectrum ℂ B) := by
    refine Set.disjoint_left.mpr fun z h₁ h₂ => ?_
    simpa only [hb z h₂, left_eq_add, one_ne_zero] using ha z h₁
  have hu := ((bijective_sylvesterMap_iff A B).mpr hd).injective
  have hs := sylvesterMap_cycleIntegral A B C hA hB (j := k + 1)
    (fun z hz => by rw [ha z hz, Int.cast_add, Int.cast_one]) hb
  rw [add_sub_cancel_left, one_smul] at hs
  rw [← hu.eq_iff (a := X), hs]

/-- **Entrywise solution on a separating cycle.** Suppose the cycle avoids both spectra.
If its winding number is `k + 1` on the spectrum of `A` and `k` on the spectrum of `B`
for some integer `k`, then `X = (2πi)⁻¹ ∫_Γ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, taken entry by
entry, is the unique solution of `A X - X B = C`. -/
theorem sylvesterMap_eq_iff_eq_cycleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {Γ : Cycle} (hA : Γ.IsIn (resolventSet ℂ A))
    (hB : Γ.IsIn (resolventSet ℂ B)) {k : ℤ}
    (ha : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = (k : ℂ) + 1)
    (hb : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = k) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ • of fun i j =>
      Cycle.integral (fun z => (resolvent A z * C * resolvent B z) i j) Γ := by
  have hc : ContinuousOn (fun z => resolvent A z * C * resolvent B z) (Cycle.trace Γ) :=
    ((Cycle.continuousOn_resolvent hA).matrix_mul continuousOn_const).matrix_mul
      (Cycle.continuousOn_resolvent hB)
  have he : Cycle.integral (fun z => resolvent A z * C * resolvent B z) Γ =
      of fun i j => Cycle.integral (fun z => (resolvent A z * C * resolvent B z) i j) Γ := by
    ext i j
    simpa only [coe_entryContinuousLinearMap, of_apply] using
      (Cycle.integral_comp_comm_of_continuousOn hc (entryContinuousLinearMap ℂ ℂ i j)).symm
  rw [← he, sylvesterMap_eq_iff_eq_smul_cycleIntegral A B C hA hB ha hb]

end Matrix
