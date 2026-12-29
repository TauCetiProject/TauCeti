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
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Resolvent
import TauCeti.Topology.Instances.Matrix

/-!
# The contour solution of the Sylvester equation over a cycle

Let `A` and `B` be complex square matrices of sizes `m` and `n`, and let `Γ` be a cycle that
avoids both spectra, winds once around each eigenvalue of `A` and zero times around each
eigenvalue of `B`. Then the solution of the Sylvester equation `A X - X B = C` is the contour
integral

`X = (2πi)⁻¹ ∫_Γ (z I - A)⁻¹ C (z I - B)⁻¹ dz`

(`Matrix.sylvesterMap_cycleIntegral`), written with Mathlib's `resolvent A z = (z I - A)⁻¹` and
integrated for the spectral norm. The winding numbers force the spectra to be disjoint, so it is
the only solution (`Matrix.sylvesterMap_eq_iff_eq_cycleIntegral`). This extends the circle
formula `Matrix.sylvesterMap_circleIntegral` to general cycles.

Applying `X ↦ A X - X B` to the integrand gives `(z I - A)⁻¹ C - C (z I - B)⁻¹`
(`Matrix.sylvesterMap_resolvent_mul_mul_resolvent`). The integral of the resolvent of `A` over
`Γ` is `2πi I`, and that of the resolvent of `B` is `0` by the homology form of Cauchy's theorem,
since `Γ` is null-homologous in the complement of the spectrum of `B`.

## Main results

* `Matrix.sylvesterMap_cycleIntegral`: the cycle integral solves the Sylvester equation.
* `Matrix.sylvesterMap_eq_iff_eq_cycleIntegral`: it is the only solution.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015: Lemma 15.4 and
  (15.4), p. 372, for `A X + X B = C` over a circle (here with `B` replaced by `-B`).
-/

public section

open Complex TauCeti.Contour
open scoped Matrix.Norms.L2Operator Real

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The contour solution of the Sylvester equation over a cycle.** Let `Γ` be a cycle that
avoids the spectra of `A` and `B`, winds once around each eigenvalue of `A` and zero times around
each eigenvalue of `B`. Then `X = (2πi)⁻¹ ∫_Γ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, integrated for the
spectral norm, solves `A X - X B = C`. -/
theorem sylvesterMap_cycleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {Γ : Cycle} (hΓ : Γ.IsIn (resolventSet ℂ A ∩ resolventSet ℂ B))
    (hA : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = 1)
    (hB : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = 0) :
    sylvesterMap A B ((2 * π * I)⁻¹ •
      Cycle.integral (fun z ↦ resolvent A z * C * resolvent B z) Γ) = C := by
  have hΓA : Γ.IsIn (resolventSet ℂ A) := hΓ.mono Set.inter_subset_left
  have hΓB : Γ.IsIn (resolventSet ℂ B) := hΓ.mono Set.inter_subset_right
  have hRA := Cycle.continuousOn_resolvent hΓA
  have hRB := Cycle.continuousOn_resolvent hΓB
  have hRAC : ContinuousOn (fun z ↦ resolvent A z * C) (Cycle.trace Γ) :=
    hRA.matrix_mul continuousOn_const
  have hCRB : ContinuousOn (fun z ↦ C * resolvent B z) (Cycle.trace Γ) :=
    continuousOn_const.matrix_mul hRB
  -- The integral of the resolvent of `A` is `2πi I`; that of the resolvent of `B` is `0`, since
  -- `Γ` is null-homologous in the resolvent set of `B`.
  have hintA : Cycle.integral (fun z ↦ resolvent A z * C) Γ = (2 * π * I) • C := by
    have h := Cycle.integral_comp_comm (fun _ ↦ Cycle.intervalIntegrable_of_mem_support hRA)
      (mulRightLinearMap m ℂ C).toContinuousLinearMap
    simp only [LinearMap.coe_toContinuousLinearMap', mulRightLinearMap_apply] at h
    rw [h, Cycle.integral_resolvent hΓA hA, Matrix.smul_mul, Matrix.one_mul]
  have hintB : Cycle.integral (fun z ↦ C * resolvent B z) Γ = 0 := by
    have h := Cycle.integral_comp_comm (fun _ ↦ Cycle.intervalIntegrable_of_mem_support hRB)
      (mulLeftLinearMap n ℂ C).toContinuousLinearMap
    simp only [LinearMap.coe_toContinuousLinearMap', mulLeftLinearMap_apply] at h
    rw [h, Cycle.homologyCauchyTheorem (isOpen_resolventSet ℂ B) hΓB
        (spectrum.differentiableOn_resolvent B)
        (Cycle.isNullHomologous_iff.mpr fun z hz ↦
          hB z (spectrum.mem_iff.mpr (mt spectrum.mem_resolventSet_iff.mpr hz))),
      Matrix.mul_zero]
  -- Move the Sylvester map, as a continuous linear map, under the integral sign.
  have hmap := Cycle.integral_comp_comm
    (f := fun z ↦ resolvent A z * C * resolvent B z) (C := Γ)
    (fun _ ↦ Cycle.intervalIntegrable_of_mem_support (hRAC.matrix_mul hRB))
    (sylvesterMap A B).toContinuousLinearMap
  simp only [LinearMap.coe_toContinuousLinearMap'] at hmap
  rw [map_smul, ← hmap]
  rw [Cycle.integral_congr fun z hz ↦
    sylvesterMap_resolvent_mul_mul_resolvent A B C (Cycle.isIn_iff.mp hΓA hz)
      (Cycle.isIn_iff.mp hΓB hz)]
  rw [Cycle.integral_sub hRAC hCRB, hintA, hintB, sub_zero, inv_smul_smul₀ two_pi_I_ne_zero]

/-- Let `Γ` be a cycle that avoids the spectra of `A` and `B`, winds once around each eigenvalue
of `A` and zero times around each eigenvalue of `B`. Then the cycle integral of
`Matrix.sylvesterMap_cycleIntegral` is the only solution of the Sylvester equation
`A X - X B = C`. -/
theorem sylvesterMap_eq_iff_eq_cycleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {Γ : Cycle} (hΓ : Γ.IsIn (resolventSet ℂ A ∩ resolventSet ℂ B))
    (hA : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = 1)
    (hB : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = 0) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ •
      Cycle.integral (fun z ↦ resolvent A z * C * resolvent B z) Γ := by
  -- An eigenvalue of both `A` and `B` would have winding number `1` and `0`.
  have hdisj : Disjoint (spectrum ℂ A) (spectrum ℂ B) :=
    Set.disjoint_left.mpr fun z hzA hzB ↦ one_ne_zero ((hA z hzA).symm.trans (hB z hzB))
  have hinj := ((bijective_sylvesterMap_iff A B).2 hdisj).injective
  rw [← hinj.eq_iff (a := X), sylvesterMap_cycleIntegral A B C hΓ hA hB]

end Matrix
