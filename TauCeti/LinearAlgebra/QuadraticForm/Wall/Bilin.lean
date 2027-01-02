/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Basic
public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition

/-!
# Wall forms as hermitian forms

If `ε ^ 2 = 1`, a Wall `ε`-quadratic form on `M` is a hermitian form on `M` for the quadratic form
parameter of the involution `x ↦ ε * x` of `R` (`TauCeti.ModuleWithInvolution.ofSqEqOne`): the
pairing is the underlying pairing, and the refinement takes values in the coinvariants
`R ⧸ (1 - ε)`. Through this identification, the decomposition of hermitian forms on projective
modules shows that every Wall form pulled back to a projective module comes from a bilinear form.
This is the converse of `TauCeti.WallQuadraticForm.ofBilin`.

## Main definitions

* `TauCeti.WallQuadraticForm.toHermitianForm`: a Wall form as a hermitian form.

## Main results

* `TauCeti.WallQuadraticForm.exists_bilin`: after pulling back along a linear map from a
  projective module, the pairing is `β + ε βᵗ` and the refinement is `x ↦ β x x` for a bilinear
  form `β`.
-/

public section

namespace TauCeti
namespace WallQuadraticForm

open ModuleWithInvolution FormParameter

variable {R : Type*} [CommRing R] {ε : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (hε : ε ^ 2 = 1)

private theorem formDualEquivDual_symm_comp_pairing (Q : WallQuadraticForm R ε M) (x y : M) :
    ((formDualEquivDual M (secondAction_ofSqEqOne hε)).symm.toLinearMap ∘ₗ Q.pairing) x y =
      Q.pairing x y := by simp

/-- A Wall form with `ε ^ 2 = 1` as a hermitian form for the quadratic form parameter of the
involution `x ↦ ε * x`: the pairing is unchanged, and the refinement is read in the
coinvariants. -/
noncomputable def toHermitianForm (Q : WallQuadraticForm R ε M) :
    (quadratic (ofSqEqOne hε)).HermitianForm M where
  pairing := (formDualEquivDual M (secondAction_ofSqEqOne hε)).symm.toLinearMap ∘ₗ Q.pairing
  toFun v := coinvariantsEquivOfSqEqOne hε (Q.refinement v)
  formTranspose_pairing := LinearMap.ext fun x ↦ FormDual.ext fun y ↦ by
    simp only [formTranspose_apply, formDualEquivDual_symm_comp_pairing, ofSqEqOne_apply]
    rw [Q.pairing_swap x y]
    linear_combination Q.pairing x y * hε
  apply_smul' r v := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement v)
    rw [QuadraticMap.map_smul, ← ha, coinvariantsEquivOfSqEqOne_mk, quadratic_action_mk,
      ← coinvariantsEquivOfSqEqOne_mk]
    simp [diagonalAction_apply, Algebra.smul_def, mul_assoc]
  apply_add' v w := by
    rw [Q.refinement_add, map_add, map_add, coinvariantsEquivOfSqEqOne_mk, quadratic_transfer,
      formDualEquivDual_symm_comp_pairing]
  restriction_toFun' v := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement v)
    simp only [← ha, coinvariantsEquivOfSqEqOne_mk, quadratic_restriction_mk, norm_apply,
      ofSqEqOne_apply, formDualEquivDual_symm_comp_pairing]
    rw [Q.pairing_self v a ha]
    ring

@[simp]
theorem toHermitianForm_pairing_apply (Q : WallQuadraticForm R ε M) (x y : M) :
    (Q.toHermitianForm hε).pairing x y = Q.pairing x y :=
  formDualEquivDual_symm_comp_pairing hε Q x y

@[simp]
theorem toHermitianForm_apply (Q : WallQuadraticForm R ε M) (x : M) :
    Q.toHermitianForm hε x = coinvariantsEquivOfSqEqOne hε (Q.refinement x) :=
  (rfl)

/-- After pulling back a Wall form along a linear map from a projective module, its pairing is
`β + ε βᵗ` and its refinement is `x ↦ β x x` for some bilinear form `β`. -/
theorem exists_bilin (Q : WallQuadraticForm R ε M) [Module.Projective R N] (f : N →ₗ[R] M) :
    ∃ β : LinearMap.BilinForm R N, (∀ x y, Q.pairing (f x) (f y) = β x y + ε * β y x) ∧
      ∀ x, Q.refinement (f x) = Ideal.Quotient.mk (Ideal.span {1 - ε}) (β x x) := by
  have hε := Q.sq_eq_one
  obtain ⟨φ, hφ⟩ := HermitianForm.ofPairing_surjective
    (quadratic_transfer_surjective (ofSqEqOne hε))
    (HermitianForm.comap f (Q.toHermitianForm hε))
  refine ⟨(formDualEquivDual N (secondAction_ofSqEqOne hε)).toLinearMap ∘ₗ φ, fun x y ↦ ?_,
    fun x ↦ ?_⟩
  · have h := congrArg
      (fun h : (quadratic (ofSqEqOne hε)).HermitianForm N ↦ h.pairing x y) hφ
    simp only [HermitianForm.pairing_ofPairing, HermitianForm.pairing_comap_apply,
      toHermitianForm_pairing_apply, LinearMap.add_apply, _root_.add_apply, formTranspose_apply,
      ofSqEqOne_apply] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, formDualEquivDual_apply]
    exact h.symm
  · apply (coinvariantsEquivOfSqEqOne hε).injective
    have h := congrArg (fun h : (quadratic (ofSqEqOne hε)).HermitianForm N ↦ h x) hφ
    simp only [HermitianForm.ofPairing_apply, quadratic_transfer, HermitianForm.comap_apply,
      toHermitianForm_apply] at h
    rw [← h, coinvariantsEquivOfSqEqOne_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      formDualEquivDual_apply]

end WallQuadraticForm
end TauCeti
