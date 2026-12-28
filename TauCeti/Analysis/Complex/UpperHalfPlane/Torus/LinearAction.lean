/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.LinearAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus

/-!
# The integral linear action on normalized complex tori

In the normalized torus of `τ : ℍ`, the ordered periods `(1, τ)` give the basis for the lift and
for its action on first homology.

## Main declarations

* `UpperHalfPlane.torusLinearLift_apply_one` and `UpperHalfPlane.torusLinearLift_apply_coe`
  compute the real lift on the two ordered periods of a normalized torus.
* `UpperHalfPlane.singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass` identifies the
  action on each marked first homology class with the corresponding matrix column.
* `UpperHalfPlane.exists_diffeomorph_complexTorus_singularHomologyMap_eq` realizes every first
  homology automorphism by a pointed smooth diffeomorphism.
-/

public section

noncomputable section

open Matrix TauCeti
open scoped Manifold ContDiff

namespace UpperHalfPlane

/-- The lift sends the first period `1` to the combination given by the first matrix column. -/
@[simp]
theorem torusLinearLift_apply_one (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.torusPeriod.torusLinearLift A 1 = (A 0 0 : ℂ) + (A 1 0 : ℂ) * τ := by
  simpa only [coe_torusPeriod, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.ofReal_intCast, mul_one] using
    τ.torusPeriod.torusLinearLift_apply_basis A 0

/-- The lift sends the second period `τ` to the combination given by the second matrix column. -/
@[simp]
theorem torusLinearLift_apply_coe (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.torusPeriod.torusLinearLift A (τ : ℂ) = (A 0 1 : ℂ) + (A 1 1 : ℂ) * τ := by
  simpa only [coe_torusPeriod, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.ofReal_intCast, mul_one] using
    τ.torusPeriod.torusLinearLift_apply_basis A 1

/-- On each marked first homology class, the action is given by the corresponding matrix
column, with the periods ordered as `(1, τ)`. -/
@[simp]
theorem singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass (τ : ℍ)
    (A : GL (Fin 2) ℤ) (i : Fin 2) :
    ContinuousMap.singularHomologyMap ℤ 1
        (τ.torusPeriod.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap
        (τ.torusPeriodClass i) =
      ∑ j, A j i • τ.torusPeriodClass j := by
  simpa only [← τ.orbitRelQuotientFirstHomologyEquiv_symm_torusPeriod] using
    τ.torusPeriod.singularHomologyMap_torusLinearDiffeomorphHom_basis A i

/-- Every integral first homology automorphism of the normalized torus is induced by a real
smooth diffeomorphism fixing zero. -/
theorem exists_diffeomorph_complexTorus_singularHomologyMap_eq (τ : ℍ)
    (e : ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1) :
    ∃ f : Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, ℂ)) (n := ∞) ({0} : Set τ.ComplexTorus),
      ContinuousMap.singularHomologyMap ℤ 1 f.val.toHomeomorph.toContinuousMap =
        e.toLinearMap := by
  obtain ⟨A, hA⟩ := τ.torusPeriod.exists_torusLinearDiffeomorphHom_singularHomologyMap_eq e
  exact ⟨τ.torusPeriod.torusLinearDiffeomorphHom A, hA⟩

end UpperHalfPlane
