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
`(x, ℓ) ↦ (A x, ℓ ∘ B)`. The adjoint exchanges the two maps.

This gives the Hom model of the split unitary Friedberg–Jacquet symmetric representation.
Changing coordinates by isometries `g` at the target and `h` at the source acts on the pair by
`(g A h⁻¹, h B g⁻¹)`.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*, §2.1.
-/

public section

namespace TauCeti.SignedHermitianSpace

open Module

variable {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
  [Module (F × F) V] [Module (F × F) W] [Module F V] [Module F W]
  [IsScalarTower F (F × F) V] [IsScalarTower F (F × F) W]
  [Module.Finite F V] [Module.Finite F W] {ε : ℤˣ}
  (H : SignedHermitianSpace (F × F) V (RingEquiv.prodComm : F × F ≃+* F × F) ε)
  (J : SignedHermitianSpace (F × F) W (RingEquiv.prodComm : F × F ≃+* F × F) ε)

private noncomputable def splitHom
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitFst F W →ₗ[F] splitFst F V)) :
    V →ₗ[F × F] W :=
  let t := J.splitCoordinates.symm.toLinearMap ∘ₗ p.1.prodMap p.2.dualMap ∘ₗ
    H.splitCoordinates.toLinearMap
  { t.toAddHom with
    map_smul' a v := by
      apply J.splitCoordinates.injective
      simp [t, LinearMap.prodMap_apply] }

private theorem splitCoordinates_splitHom
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitFst F W →ₗ[F] splitFst F V)) (v : V) :
    J.splitCoordinates (H.splitHom J p v) =
      (p.1 (H.splitCoordinates v).1, p.2.dualMap (H.splitCoordinates v).2) := by
  simp [splitHom, LinearMap.prodMap_apply]

private theorem splitHom_injective : Function.Injective (H.splitHom J) := by
  intro p q hpq
  have h (x : splitFst F V) (ℓ : Dual F (splitFst F V)) :=
    congrArg J.splitCoordinates (LinearMap.congr_fun hpq (H.splitCoordinates.symm (x, ℓ)))
  simp only [splitCoordinates_splitHom, LinearEquiv.apply_symm_apply, Prod.mk.injEq] at h
  refine Prod.ext (LinearMap.ext fun x ↦ (h x 0).1) (LinearMap.ext fun y ↦ ?_)
  apply (evalEquiv F _).injective
  exact LinearMap.ext fun ℓ ↦ LinearMap.congr_fun (h 0 ℓ).2 y

private theorem splitHom_surjective : Function.Surjective (H.splitHom J) := by
  intro X
  let T := J.splitCoordinates.toLinearMap ∘ₗ X.restrictScalars F ∘ₗ
    H.splitCoordinates.symm.toLinearMap
  let A := LinearMap.fst F (splitFst F W) _ ∘ₗ T ∘ₗ LinearMap.inl F (splitFst F V) _
  let C := LinearMap.snd F (splitFst F W) _ ∘ₗ T ∘ₗ LinearMap.inr F (splitFst F V) _
  -- The second diagonal block is a map on duals. Transpose it back to the vector spaces.
  let B := (evalEquiv F (splitFst F V)).symm.toLinearMap ∘ₗ C.dualMap ∘ₗ Dual.eval F (splitFst F W)
  refine ⟨(A, B), LinearMap.ext fun v ↦ J.splitCoordinates.injective ?_⟩
  have h (a : F × F) := congrArg J.splitCoordinates (X.map_smul a v)
  have hv (a : F × F) :
      H.splitCoordinates.symm (a.1 • (H.splitCoordinates v).1, a.2 • (H.splitCoordinates v).2) =
        a • v := by rw [← H.splitCoordinates_smul, LinearEquiv.symm_apply_apply]
  -- The two idempotents isolate the two diagonal blocks of X.
  have h₁ := congrArg Prod.fst (h (1, 0))
  have h₂ := congrArg Prod.snd (h (0, 1))
  rw [← hv (1, 0)] at h₁
  rw [← hv (0, 1)] at h₂
  simp only [splitCoordinates_smul, one_smul, zero_smul] at h₁ h₂
  rw [splitCoordinates_splitHom]
  refine Prod.ext (by simpa [A, T, LinearMap.inl_apply] using h₁) (LinearMap.ext fun y ↦ ?_)
  simpa only [B, C, T, LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    apply_evalEquiv_symm_apply, Dual.eval_apply, LinearMap.snd_apply, LinearMap.inr_apply,
    LinearMap.restrictScalars_apply] using LinearMap.congr_fun h₂ y

/-- Split Hom coordinates. The pair `(A,B)` acts by `A` on the vector summand and by the
transpose of `B` on the functional summand. -/
noncomputable def splitHomEquiv :
    ((splitFst F V →ₗ[F] splitFst F W) × (splitFst F W →ₗ[F] splitFst F V)) ≃ₗ[F]
      (V →ₗ[F × F] W) :=
  LinearEquiv.ofBijective
    { toFun := H.splitHom J
      map_add' p q := LinearMap.ext fun v ↦ J.splitCoordinates.injective <| by
        ext <;> simp [splitCoordinates_splitHom]
      map_smul' c p := LinearMap.ext fun v ↦ J.splitCoordinates.injective <| by
        ext <;> simp [splitCoordinates_splitHom] }
    ⟨H.splitHom_injective J, H.splitHom_surjective J⟩

/-- Evaluation of a split Hom map in vector and functional coordinates. -/
@[simp]
theorem splitCoordinates_splitHomEquiv_apply
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitFst F W →ₗ[F] splitFst F V)) (v : V) :
    J.splitCoordinates (H.splitHomEquiv J p v) =
      (p.1 (H.splitCoordinates v).1, p.2.dualMap (H.splitCoordinates v).2) :=
  H.splitCoordinates_splitHom J p v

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
