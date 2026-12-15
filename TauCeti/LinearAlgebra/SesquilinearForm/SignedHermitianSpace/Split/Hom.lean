/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Coordinates

/-!
# Maps between split Hermitian spaces

Write two split signed Hermitian spaces in the coordinates of
`TauCeti.SignedHermitianSpace.splitCoordinates` as `M × M∨` and `N × N∨`. A linear map over
the split algebra acts separately on the two idempotent summands. By biduality its coordinates
are a pair of ordinary linear maps `A : M → N` and `B : N → M`, acting by
`(x, ℓ) ↦ (A x, ℓ ∘ B)`. For spaces of the same sign, the adjoint exchanges the two maps.

These are the Hom coordinates for the split case of the unitary Friedberg–Jacquet symmetric
representation. Let `g` and `h` be linear automorphisms of the first summands `N` and `M`,
respectively. The inverse of `TauCeti.SignedHermitianSpace.splitIsometryGroupEquiv` lifts
`g` and `h⁻¹` to isometries. Postcomposing with the former and precomposing with the latter
sends `(A, B)` to `(g A h⁻¹, h B g⁻¹)`.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*, §2.1.
-/

public section

namespace TauCeti.SignedHermitianSpace

open Module

variable {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
  [Module (F × F) V] [Module (F × F) W] [Module F V] [Module F W]
  [IsScalarTower F (F × F) V] [IsScalarTower F (F × F) W]
  [Module.Finite F V] [Module.Finite F W] {ε ε' : ℤˣ}
  (H : SignedHermitianSpace (F × F) V (RingEquiv.prodComm : F × F ≃+* F × F) ε)
  (J : SignedHermitianSpace (F × F) W (RingEquiv.prodComm : F × F ≃+* F × F) ε')

/-- The first inverse Hom coordinate is recovered on vectors with zero functional coordinate. -/
@[simp]
theorem splitHomEquiv_symm_fst_apply (X : V →ₗ[F × F] W) (x : splitFst F V) :
    ((H.splitHomEquiv J).symm X).1 x =
      (J.splitCoordinates (X (H.splitCoordinates.symm (x, 0)))).1 := by
  obtain ⟨p, rfl⟩ := (H.splitHomEquiv J).surjective X
  simp

/-- The dual of the second inverse Hom coordinate is recovered on the functional summand. -/
@[simp]
theorem splitHomEquiv_symm_snd_dualMap_apply (X : V →ₗ[F × F] W) (ℓ : Dual F (splitFst F V)) :
    ((H.splitHomEquiv J).symm X).2.dualMap ℓ =
      (J.splitCoordinates (X (H.splitCoordinates.symm (0, ℓ)))).2 := by
  obtain ⟨p, rfl⟩ := (H.splitHomEquiv J).surjective X
  simp

/-- Pairing the second inverse Hom coordinate with a functional reads off the image of
that functional in split coordinates. -/
@[simp]
theorem apply_splitHomEquiv_symm_snd_apply (X : V →ₗ[F × F] W) (ℓ : Dual F (splitFst F V))
    (y : splitFst F W) :
    ℓ (((H.splitHomEquiv J).symm X).2 y) =
      (J.splitCoordinates (X (H.splitCoordinates.symm (0, ℓ)))).2 y := by
  rw [← LinearMap.dualMap_apply, splitHomEquiv_symm_snd_dualMap_apply]

section Adjoint

variable (J : SignedHermitianSpace (F × F) W (RingEquiv.prodComm : F × F ≃+* F × F) ε)

/-- The Hermitian adjoint of the map represented by `(A,B)` is represented by `(B,A)`. -/
theorem form_splitHomEquiv_apply
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitFst F W →ₗ[F] splitFst F V)) (v : V) (w : W) :
    J.form (H.splitHomEquiv J p v) w = H.form v (J.splitHomEquiv H p.swap w) := by
  rw [J.form_eq_splitCoordinates, H.form_eq_splitCoordinates]
  simp

/-- Two arbitrary split-linear maps are adjoint exactly when their coordinate pairs are
related by the exchange involution. -/
theorem forall_form_apply_eq_iff_splitHomEquiv_symm_eq_swap (X : V →ₗ[F × F] W)
    (Y : W →ₗ[F × F] V) :
    (∀ v w, J.form (X v) w = H.form v (Y w)) ↔
      (J.splitHomEquiv H).symm Y = ((H.splitHomEquiv J).symm X).swap := by
  obtain ⟨p, rfl⟩ := (H.splitHomEquiv J).surjective X
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  refine ⟨fun h ↦ LinearMap.ext fun w ↦ sub_eq_zero.mp (H.separatingRight _ fun v ↦ ?_), ?_⟩
  · rw [map_sub, ← h, form_splitHomEquiv_apply, sub_self]
  · rintro rfl
    exact H.form_splitHomEquiv_apply J p

end Adjoint

/-- In split Hom coordinates, changing the target by `g` and the source by `h` sends
`(A,B)` to `(g A h⁻¹, h B g⁻¹)`. -/
theorem splitHomEquiv_conj
    (g : splitFst F W ≃ₗ[F] splitFst F W) (h : splitFst F V ≃ₗ[F] splitFst F V)
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitFst F W →ₗ[F] splitFst F V)) :
    H.splitHomEquiv J (g.toLinearMap ∘ₗ p.1 ∘ₗ h.symm.toLinearMap,
      h.toLinearMap ∘ₗ p.2 ∘ₗ g.symm.toLinearMap) =
        (J.splitIsometryGroupEquiv.symm g : W ≃ₗ[F × F] W).toLinearMap ∘ₗ
          H.splitHomEquiv J p ∘ₗ (H.splitIsometryGroupEquiv.symm h.symm : V ≃ₗ[F × F] V) := by
  refine LinearMap.ext fun v ↦ J.splitCoordinates.injective ?_
  ext <;> simp [LinearEquiv.dualMap_apply]

end TauCeti.SignedHermitianSpace
