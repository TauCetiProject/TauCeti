/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange

/-!
# Semilinear twists of base change for commutative algebras

Let `τ : R →+* R'` and `σ : S →+* S'` be commutative ring homomorphisms compatible with algebra
structures `R → S` and `R' → S'`. Given functors `Θ : C ⥤ CommAlgCat R` and
`Θ' : C ⥤ CommAlgCat R'` together with a natural transformation `s` between their underlying
commutative-ring functors lying over `τ`, `Algebra.TensorProduct.mapRingHom` induces a natural
transformation `CommAlgCat.extendScalarsTwist` between the underlying ring functors of
`Θ ⋙ extendScalars R S` and `Θ' ⋙ extendScalars R' S'`, sending `a ⊗ₜ x` to `σ a ⊗ₜ s.app c x`.

## Main definitions

* `CommAlgCat.extendScalarsTwist`: the twisted natural transformation on underlying rings of
  `Θ ⋙ extendScalars R S` and `Θ' ⋙ extendScalars R' S'`.
* `CommAlgCat.extendScalarsTwistIso`: the natural isomorphism when `τ`, `σ`, and `s` are
  isomorphisms.

## Main results

* `CommAlgCat.extendScalarsTwist_app_tmul`: action of `extendScalarsTwist` on pure tensors.
* `CommAlgCat.extendScalarsTwist_id`, `CommAlgCat.extendScalarsTwist_comp`: identity and
  composition laws.
* `CommAlgCat.extendScalarsTwistIso_hom`, `CommAlgCat.extendScalarsTwistIso_inv`:
  identification of the forward and inverse directions of `extendScalarsTwistIso` with
  `extendScalarsTwist`.
* `CommAlgCat.extendScalarsTwistIso_hom_app_tmul`, `CommAlgCat.extendScalarsTwistIso_inv_app_tmul`:
  action of the forward and inverse directions of `extendScalarsTwistIso` on pure tensors.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/CrystallineFrobenius.lean` (`New.Variety.exists_tensor_twist`).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe uC vC u u' u'' v w

variable {C : Type uC} [Category.{vC} C]
variable {R : Type u} {R' : Type u'} {S S' : Type v}
variable [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
variable {Θ : C ⥤ CommAlgCat.{w} R} {Θ' : C ⥤ CommAlgCat.{w} R'}

/-- Given `τ : R →+* R'`, `σ : S →+* S'` over `τ`, and a natural transformation `s` between the
underlying ring functors of `Θ : C ⥤ CommAlgCat R` and `Θ' : C ⥤ CommAlgCat R'` lying over `τ`,
the induced natural transformation on the underlying rings of `Θ ⋙ extendScalars R S` and
`Θ' ⋙ extendScalars R' S'`, sending `a ⊗ₜ x` to `σ a ⊗ₜ s.app c x`. -/
noncomputable def extendScalarsTwist {τ : R →+* R'} (σ : S →+* S')
    (hσ : σ.comp (algebraMap R S) = (algebraMap R' S').comp τ)
    (s : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ⟶
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (hs : ∀ c, ((s.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ) :
    (Θ ⋙ extendScalars R S) ⋙ forget₂ (CommAlgCat.{max v w} S) CommRingCat.{max v w} ⟶
      (Θ' ⋙ extendScalars R' S') ⋙ forget₂ (CommAlgCat.{max v w} S') CommRingCat.{max v w} where
  app c := CommRingCat.ofHom
    (Algebra.TensorProduct.mapRingHom τ σ ((s.app c).hom : Θ.obj c →+* Θ'.obj c) hσ (hs c))
  naturality c d f := by
    apply CommRingCat.hom_ext
    apply Algebra.TensorProduct.ringHom_ext
    · ext a
      simp [Algebra.TensorProduct.mapRingHom_tmul]
    · ext x
      have hnat := ConcreteCategory.congr_hom (s.naturality f) x
      simp only [Functor.comp_obj, Functor.comp_map, forget₂_commRingCat_map,
        CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, RingHom.coe_coe] at hnat
      simp [Algebra.TensorProduct.mapRingHom_tmul, hnat]

/-- `extendScalarsTwist` sends a pure tensor `a ⊗ₜ x` to `σ a ⊗ₜ s.app c x`. -/
@[simp]
theorem extendScalarsTwist_app_tmul {τ : R →+* R'} (σ : S →+* S')
    (hσ : σ.comp (algebraMap R S) = (algebraMap R' S').comp τ)
    (s : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ⟶
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (hs : ∀ c, ((s.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ)
    (c : C) (a : S) (x : Θ.obj c) :
    dsimp% only [Functor.comp_obj, forget₂_commRingCat_obj]
      ((extendScalarsTwist σ hσ s hs).app c).hom (a ⊗ₜ[R] x) =
      TensorProduct.tmul (N := Θ'.obj c) R' (σ a) ((s.app c).hom x) :=
  Algebra.TensorProduct.mapRingHom_tmul (T := Θ.obj c) (T' := Θ'.obj c) τ σ (s.app c).hom hσ
    (hs c) a x

/-- `extendScalarsTwist` of the identity maps is the identity natural transformation. -/
@[simp]
theorem extendScalarsTwist_id (Θ : C ⥤ CommAlgCat.{w} R) :
    extendScalarsTwist (Θ := Θ) (Θ' := Θ) (τ := RingHom.id R) (RingHom.id S) rfl (𝟙 _)
      (fun _ ↦ rfl) = 𝟙 _ := by
  ext c : 2
  apply CommRingCat.hom_ext
  apply Algebra.TensorProduct.ringHom_ext
  · ext a; simp
  · ext x; simp

/-- Composition law for `extendScalarsTwist`. -/
theorem extendScalarsTwist_comp {R'' : Type u''} {S'' : Type v}
    [CommRing R''] [CommRing S''] [Algebra R'' S''] {Θ'' : C ⥤ CommAlgCat.{w} R''}
    {τ₁ : R →+* R'} {τ₂ : R' →+* R''} (σ₁ : S →+* S') (σ₂ : S' →+* S'')
    (hσ₁ : σ₁.comp (algebraMap R S) = (algebraMap R' S').comp τ₁)
    (hσ₂ : σ₂.comp (algebraMap R' S') = (algebraMap R'' S'').comp τ₂)
    (s₁ : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ⟶
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (s₂ : Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w} ⟶
      Θ'' ⋙ forget₂ (CommAlgCat.{w} R'') CommRingCat.{w})
    (hs₁ : ∀ c, ((s₁.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ₁)
    (hs₂ : ∀ c, ((s₂.app c).hom : Θ'.obj c →+* Θ''.obj c).comp (algebraMap R' (Θ'.obj c)) =
      (algebraMap R'' (Θ''.obj c)).comp τ₂) :
    extendScalarsTwist σ₁ hσ₁ s₁ hs₁ ≫ extendScalarsTwist σ₂ hσ₂ s₂ hs₂ =
      extendScalarsTwist (τ := τ₂.comp τ₁) (σ₂.comp σ₁)
        (by rw [RingHom.comp_assoc, hσ₁, ← RingHom.comp_assoc, hσ₂, RingHom.comp_assoc])
        (s₁ ≫ s₂)
        (fun c ↦ by
          rw [NatTrans.comp_app, CommRingCat.hom_comp, RingHom.comp_assoc, hs₁ c,
            ← RingHom.comp_assoc, hs₂ c, RingHom.comp_assoc]) := by
  ext c : 2
  apply CommRingCat.hom_ext
  apply Algebra.TensorProduct.ringHom_ext
  · ext a; simp
  · ext x; simp

/-- When `τ`, `σ`, and `e` are isomorphisms compatible with the algebra structures,
`extendScalarsTwist` is a natural isomorphism. -/
noncomputable def extendScalarsTwistIso {τ : R ≃+* R'} (σ : S ≃+* S')
    (hσ : σ.toRingHom.comp (algebraMap R S) = (algebraMap R' S').comp τ.toRingHom)
    (e : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ≅
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (he : ∀ c, ((e.hom.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ.toRingHom) :
    (Θ ⋙ extendScalars R S) ⋙ forget₂ (CommAlgCat.{max v w} S) CommRingCat.{max v w} ≅
      (Θ' ⋙ extendScalars R' S') ⋙ forget₂ (CommAlgCat.{max v w} S') CommRingCat.{max v w} where
  hom := extendScalarsTwist σ.toRingHom hσ e.hom he
  inv := extendScalarsTwist (τ := τ.symm.toRingHom) σ.symm.toRingHom
    (by
      ext r
      apply σ.injective
      simpa using (RingHom.congr_fun hσ (τ.symm r)).symm)
    e.inv
    (fun c ↦ by
      ext r
      have hinv := ConcreteCategory.congr_hom (e.hom_inv_id_app c)
        (algebraMap R (Θ.obj c) (τ.symm r))
      simp only [Functor.comp_obj, CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
        RingHom.id_apply] at hinv
      simpa [RingHom.comp_apply, hinv] using
        congrArg (e.inv.app c) (RingHom.congr_fun (he c) (τ.symm r)).symm)
  hom_inv_id := by
    rw [extendScalarsTwist_comp]
    convert extendScalarsTwist_id (S := S) Θ using 1
    ext r
    simp
  inv_hom_id := by
    rw [extendScalarsTwist_comp]
    convert extendScalarsTwist_id (S := S') Θ' using 1
    ext r
    simp

/-- The forward direction of `extendScalarsTwistIso` is `extendScalarsTwist`. -/
theorem extendScalarsTwistIso_hom {τ : R ≃+* R'} (σ : S ≃+* S')
    (hσ : σ.toRingHom.comp (algebraMap R S) = (algebraMap R' S').comp τ.toRingHom)
    (e : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ≅
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (he : ∀ c, ((e.hom.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ.toRingHom) :
    (extendScalarsTwistIso σ hσ e he).hom = extendScalarsTwist σ.toRingHom hσ e.hom he :=
  (rfl)

/-- The inverse direction of `extendScalarsTwistIso` is `extendScalarsTwist` for the inverse
maps. -/
theorem extendScalarsTwistIso_inv {τ : R ≃+* R'} (σ : S ≃+* S')
    (hσ : σ.toRingHom.comp (algebraMap R S) = (algebraMap R' S').comp τ.toRingHom)
    (e : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ≅
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (he : ∀ c, ((e.hom.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ.toRingHom) :
    (extendScalarsTwistIso σ hσ e he).inv =
      extendScalarsTwist (τ := τ.symm.toRingHom) σ.symm.toRingHom
        (by
          ext r
          apply σ.injective
          simpa using (RingHom.congr_fun hσ (τ.symm r)).symm)
        e.inv
        (fun c ↦ by
          ext r
          have hinv := ConcreteCategory.congr_hom (e.hom_inv_id_app c)
            (algebraMap R (Θ.obj c) (τ.symm r))
          simp only [Functor.comp_obj, CommRingCat.hom_comp, CommRingCat.hom_id,
            RingHom.comp_apply, RingHom.id_apply] at hinv
          simpa [RingHom.comp_apply, hinv] using
            congrArg (e.inv.app c) (RingHom.congr_fun (he c) (τ.symm r)).symm) :=
  (rfl)

/-- The forward direction of `extendScalarsTwistIso` sends `a ⊗ₜ x` to `σ a ⊗ₜ e.hom.app c x`. -/
@[simp]
theorem extendScalarsTwistIso_hom_app_tmul {τ : R ≃+* R'} (σ : S ≃+* S')
    (hσ : σ.toRingHom.comp (algebraMap R S) = (algebraMap R' S').comp τ.toRingHom)
    (e : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ≅
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (he : ∀ c, ((e.hom.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ.toRingHom)
    (c : C) (a : S) (x : Θ.obj c) :
    dsimp% only [Functor.comp_obj, forget₂_commRingCat_obj]
      ((extendScalarsTwistIso σ hσ e he).hom.app c).hom (a ⊗ₜ[R] x) =
      TensorProduct.tmul (N := Θ'.obj c) R' (σ a) ((e.hom.app c).hom x) :=
  extendScalarsTwist_app_tmul σ.toRingHom hσ e.hom he c a x

/-- The inverse direction of `extendScalarsTwistIso` sends `a ⊗ₜ x` to
`σ.symm a ⊗ₜ e.inv.app c x`. -/
@[simp]
theorem extendScalarsTwistIso_inv_app_tmul {τ : R ≃+* R'} (σ : S ≃+* S')
    (hσ : σ.toRingHom.comp (algebraMap R S) = (algebraMap R' S').comp τ.toRingHom)
    (e : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ≅
      Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
    (he : ∀ c, ((e.hom.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
      (algebraMap R' (Θ'.obj c)).comp τ.toRingHom)
    (c : C) (a : S') (x : Θ'.obj c) :
    dsimp% only [Functor.comp_obj, forget₂_commRingCat_obj]
      ((extendScalarsTwistIso σ hσ e he).inv.app c).hom (a ⊗ₜ[R'] x) =
      TensorProduct.tmul (N := Θ.obj c) R (σ.symm a) ((e.inv.app c).hom x) :=
  extendScalarsTwist_app_tmul σ.symm.toRingHom _ e.inv _ c a x

end CommAlgCat
