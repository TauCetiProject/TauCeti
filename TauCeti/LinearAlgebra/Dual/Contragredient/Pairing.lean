/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Dual.Contragredient.Basic

import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Determinant.Semilinear

/-!
# Contragredients for sesquilinear pairings

Transport inverse duality across the identification of the second module with the dual of the
first. The pairing is linear on the left and may be semilinear on the right. Only the
identification on the right is required. The contragredient acts on the second argument and
preserves the pairing when the original automorphism acts on the first argument.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {σ σ' : R →+* R} [RingHomInvPair σ σ']
  (p : M →ₗ[R] N →ₛₗ[σ] R)
  (hp : Function.Bijective p.flip)

/-- The contragredient of `g` for `p` is the action of the inverse dual map on the second
module, using `p` to identify it with the dual of the first. -/
noncomputable def pairingContragredient (g : M ≃ₗ[R] M) : N ≃ₗ[R] N :=
  letI := RingHomInvPair.symm σ σ'
  let e := LinearEquiv.ofBijective p.flip hp
  (e.trans (LinearEquiv.contragredientHom R M g)).trans e.symm

/-- Transport the inverse dual action along the semilinear identification given by the pairing. -/
theorem pairingContragredient_def (g : M ≃ₗ[R] M) :
    p.pairingContragredient hp g =
      letI := RingHomInvPair.symm σ σ'
      let e := LinearEquiv.ofBijective p.flip hp
      (e.trans (LinearEquiv.contragredientHom R M g)).trans e.symm :=
  (rfl)

/-- The flipped pairing intertwines the transported contragredient with the dual action. -/
theorem flip_pairingContragredient (g : M ≃ₗ[R] M) (y : N) :
    p.flip (p.pairingContragredient hp g y) = LinearEquiv.contragredientHom R M g (p.flip y) := by
  simp [pairingContragredient]

/-- Acting by the contragredient on the right is equivalent to acting by the inverse on the left. -/
@[simp]
theorem pairingContragredient_apply_right (g : M ≃ₗ[R] M) (x : M) (y : N) :
    p x (p.pairingContragredient hp g y) = p (g.symm x) y := by
  simp only [← flip_apply p x, flip_pairingContragredient,
    LinearEquiv.contragredientHom_apply_apply, flip_apply]

/-- An automorphism and its contragredient acting in the two arguments preserve the pairing. -/
theorem apply_pairingContragredient (g : M ≃ₗ[R] M) (x : M) (y : N) :
    p (g x) (p.pairingContragredient hp g y) = p x y := by
  simp

/-- The pairing preservation equation characterizes the contragredient. -/
theorem eq_pairingContragredient_iff (g : M ≃ₗ[R] M) (h : N ≃ₗ[R] N) :
    h = p.pairingContragredient hp g ↔ ∀ x y, p (g x) (h y) = p x y := by
  refine ⟨fun he x y ↦ he ▸ p.apply_pairingContragredient hp g x y, fun he ↦ ?_⟩
  apply LinearEquiv.ext
  intro y
  apply hp.injective
  ext x
  simpa only [LinearEquiv.apply_symm_apply, flip_apply] using
    (he (g.symm x) y).trans (p.apply_pairingContragredient hp g (g.symm x) y).symm

/-- The contragredient of the identity is the identity. -/
@[simp]
theorem pairingContragredient_refl :
    p.pairingContragredient hp (LinearEquiv.refl R M) = LinearEquiv.refl R N := by
  symm
  exact (p.eq_pairingContragredient_iff hp _ _).2 fun _ _ ↦ rfl

/-- The contragredient preserves the order of composition. -/
@[simp]
theorem pairingContragredient_trans (g h : M ≃ₗ[R] M) :
    p.pairingContragredient hp (g.trans h) =
      (p.pairingContragredient hp g).trans (p.pairingContragredient hp h) := by
  symm
  apply (p.eq_pairingContragredient_iff hp _ _).2
  intro x y
  simp only [LinearEquiv.trans_apply, apply_pairingContragredient]

/-- The contragredient of the inverse is the inverse contragredient. -/
@[simp]
theorem pairingContragredient_symm (g : M ≃ₗ[R] M) :
    p.pairingContragredient hp g.symm = (p.pairingContragredient hp g).symm := by
  symm
  apply (p.eq_pairingContragredient_iff hp _ _).2
  intro x y
  simpa only [LinearEquiv.apply_symm_apply] using
    (p.apply_pairingContragredient hp g (g.symm x) ((p.pairingContragredient hp g).symm y)).symm

/-- The contragredient of multiplication by a unit is multiplication by its inverse
transported through the inverse scalar map. -/
@[simp]
theorem pairingContragredient_smulOfUnit (a : Rˣ) :
    p.pairingContragredient hp (LinearEquiv.smulOfUnit a) =
      LinearEquiv.smulOfUnit (Units.map σ' a⁻¹) := by
  symm
  apply (p.eq_pairingContragredient_iff hp _ _).2
  intro x y
  simp [LinearEquiv.smulOfUnit_apply]

/-- The determinant of the contragredient for a pairing is the inverse determinant
transported by the inverse scalar map. -/
@[simp]
theorem det_pairingContragredient {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [AddCommGroup N] [Module R N] {σ σ' : R →+* R} [RingHomInvPair σ σ']
    (p : M →ₗ[R] N →ₛₗ[σ] R) (hp : Function.Bijective p.flip) (g : M ≃ₗ[R] M) :
    LinearEquiv.det (p.pairingContragredient hp g) = (Units.map σ' (LinearEquiv.det g))⁻¹ := by
  have hd : LinearEquiv.det g.symm.dualMap = LinearEquiv.det g.symm := by
    apply Units.ext
    rw [LinearEquiv.coe_det, LinearEquiv.coe_det, LinearEquiv.dualMap]
    by_cases h : Module.Finite R M
    · exact det_dualMap _
    · rw [det_eq_one_of_not_module_finite (mt (Module.finite_dual_iff R).mp h),
        det_eq_one_of_not_module_finite h]
  let := RingHomInvPair.symm σ σ'
  let e := LinearEquiv.ofBijective p.flip hp
  simpa only [pairingContragredient, LinearEquiv.symm_symm, LinearEquiv.contragredientHom_apply,
    hd, LinearEquiv.det_symm, map_inv] using LinearEquiv.det_conjₛₗ g.symm.dualMap e.symm

end LinearMap
