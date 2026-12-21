/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic

/-!
# Transport of module morphisms along pullback comparisons

These formulas describe conjugation by the canonical comparisons for identities,
composites, pasted squares and squares with a section.
-/

public section

open CategoryTheory Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Transport of a morphism along the identity inclusion leaves it unchanged. -/
theorem pullbackComp_conjugate_id {X : Scheme.{u}} :
    ∀ {U₀ : Scheme.{u}} (u : U₀ ⟶ X) (j : U₀ ⟶ U₀), j = 𝟙 U₀ → ∀ (hu : j ≫ u = u)
      {M N : X.Modules} (φ : (pullback u).obj M ⟶ (pullback u).obj N),
      eqToHom (congrArg (fun k ↦ (pullback k).obj M) hu.symm) ≫
        (pullbackComp j u).inv.app M ≫ (pullback j).map φ ≫
        (pullbackComp j u).hom.app N ≫
        eqToHom (congrArg (fun k ↦ (pullback k).obj N) hu) = φ := by
  intro U₀ u j hj hu M N φ
  subst hj
  have h := pullHom_id (F := modulesPseudofunctor) (M₁ := M) (M₂ := N)
    (f₁ := u) (f₂ := u) φ
  rw [modulesPseudofunctor_pullHom] at h
  simp only [pullbackCongr, eqToIso.inv, eqToIso.hom, eqToHom_app] at h
  exact h

/-- Transport of a morphism along two successive maps agrees with direct transport. -/
theorem pullbackComp_conjugate_comp {X : Scheme.{u}} :
    ∀ {U₀ U₁ U₂ : Scheme.{u}} (u : U₀ ⟶ X) (v : U₁ ⟶ X) (w : U₂ ⟶ X)
      (j₁ : U₁ ⟶ U₀) (j₂ : U₂ ⟶ U₁) (k : U₂ ⟶ U₀)
      (hv : j₁ ≫ u = v) (hw : j₂ ≫ v = w) (_ : j₂ ≫ j₁ = k) (h₁₂ : k ≫ u = w)
      {M N : X.Modules} (φ : (pullback u).obj M ⟶ (pullback u).obj N),
      eqToHom (congrArg (fun l ↦ (pullback l).obj M) hw.symm) ≫
        (pullbackComp j₂ v).inv.app M ≫
        (pullback j₂).map
          (eqToHom (congrArg (fun l ↦ (pullback l).obj M) hv.symm) ≫
            (pullbackComp j₁ u).inv.app M ≫ (pullback j₁).map φ ≫
            (pullbackComp j₁ u).hom.app N ≫
            eqToHom (congrArg (fun l ↦ (pullback l).obj N) hv)) ≫
        (pullbackComp j₂ v).hom.app N ≫
        eqToHom (congrArg (fun l ↦ (pullback l).obj N) hw) =
      eqToHom (congrArg (fun l ↦ (pullback l).obj M) h₁₂.symm) ≫
        (pullbackComp k u).inv.app M ≫ (pullback k).map φ ≫
        (pullbackComp k u).hom.app N ≫
        eqToHom (congrArg (fun l ↦ (pullback l).obj N) h₁₂) := by
  intro U₀ U₁ U₂ u v w j₁ j₂ k hv hw hk h₁₂ M N φ
  subst hk
  have h := pullHom_pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N)
    (f₁ := u) (f₂ := u) φ j₁ v v j₂ w w hv hv hw hw
  simp only [modulesPseudofunctor_pullHom, pullbackCongr, eqToIso.inv, eqToIso.hom,
    eqToHom_app] at h
  exact h

/-- Transport of a morphism commutes with pasting two commutative squares of schemes. -/
theorem pullbackCompIsoOfCommSq_conjugate_paste {X X' : Scheme.{u}} (h : X' ⟶ X) :
    ∀ {U₀ U₁ V₀ V₁ : Scheme.{u}} {u : U₀ ⟶ X} {u' : U₁ ⟶ X} {v : V₀ ⟶ X'} {v' : V₁ ⟶ X'}
      {j : U₁ ⟶ U₀} {j' : V₁ ⟶ V₀} {a₁ : V₀ ⟶ U₀} {a₀ : V₁ ⟶ U₁}
      (hu : j ≫ u = u') (hv : j' ≫ v = v')
      (_ : CommSq j' a₀ a₁ j) (sq : CommSq a₁ v u h) (sq' : CommSq a₀ v' u' h)
      {M N : X.Modules} (ψ : (pullback u).obj M ⟶ (pullback u).obj N),
      (pullbackCompIsoOfCommSq sq').inv.app M ≫ (pullback a₀).map
        (eqToHom (by rw [hu]) ≫ (pullbackComp j u).inv.app M ≫
          (pullback j).map ψ ≫ (pullbackComp j u).hom.app N ≫
          eqToHom (by rw [hu])) ≫ (pullbackCompIsoOfCommSq sq').hom.app N =
      eqToHom (by rw [hv]; rfl) ≫ (pullbackComp j' v).inv.app _ ≫
        (pullback j').map ((pullbackCompIsoOfCommSq sq).inv.app M ≫
          (pullback a₁).map ψ ≫
          (pullbackCompIsoOfCommSq sq).hom.app N) ≫
        (pullbackComp j' v).hom.app _ ≫ eqToHom (by rw [hv]; rfl) := by
  intro U₀ U₁ V₀ V₁ u u' v v' j j' a₁ a₀ hu hv ha sq sq' M N ψ
  subst hu hv
  have hright (K : X.Modules) :
      (pullback j').map ((pullbackCompIsoOfCommSq sq).hom.app K) ≫
        (pullbackComp j' v).hom.app _ =
      (pullbackCompIsoOfCommSq ha).hom.app _ ≫
        (pullback a₀).map ((pullbackComp j u).hom.app K) ≫
        (pullbackCompIsoOfCommSq sq').hom.app K := by
    simpa only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl,
      NatTrans.id_app, Category.comp_id] using
      pullback_map_pullbackCompIsoOfCommSq_hom_app_comp_pullbackComp_hom_app
        h rfl rfl ha sq sq' K
  have hleft (K : X.Modules) :
      (pullbackCompIsoOfCommSq sq').inv.app K ≫
        (pullback a₀).map ((pullbackComp j u).inv.app K) =
      (pullbackComp j' v).inv.app _ ≫
        (pullback j').map ((pullbackCompIsoOfCommSq sq).inv.app K) ≫
        (pullbackCompIsoOfCommSq ha).hom.app _ := by
    rw [← cancel_epi ((pullback j').map
        ((pullbackCompIsoOfCommSq sq).hom.app K) ≫
        (pullbackComp j' v).hom.app _)]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app, reassoc_of% (hright K), ← Functor.map_comp, Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hleft M), hright N]
  have hnat := (pullbackCompIsoOfCommSq ha).hom.naturality ψ
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [reassoc_of% hnat]

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} in
/-- Diagram chase comparing the pulled-back endomorphisms around the restricted square. -/
lemma pullbackCompIsoOfCommSq_restrict_comp_eq {κ : Type*} {U : κ → Z.Opens}
    (h : CommSq i j f g) {L₁ L₂ : Z.Modules}
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom)
    (a : κ) (σ : (pullback (U a).ι).obj L₁ ≅ (pullback (U a).ι).obj L₂)
    {φX : (pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂) ⟶
      (pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂)}
    {φY : (pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂) ⟶
      (pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)}
    (hφX : φX = (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).hom.app L₂ ≫
      (pullback (f ⁻¹ᵁ U a).ι).map αX.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).inv.app L₁ ≫
      (pullback (f ∣_ U a)).map σ.hom)
    (hφY : φY = (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).hom.app L₂ ≫
      (pullback (g ⁻¹ᵁ U a).ι).map αY.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).inv.app L₁ ≫
      (pullback (g ∣_ U a)).map σ.hom) :
    (pullback (i ∣_ f ⁻¹ᵁ U a)).map φX ≫
        (pullbackCompIsoOfCommSq (h.restrict (U a))).hom.app ((pullback (U a).ι).obj L₂) =
      (pullbackCompIsoOfCommSq (h.restrict (U a))).hom.app ((pullback (U a).ι).obj L₂) ≫
        (pullback (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a)
          (h.preimage_preimage_eq (U a)).le)).map φY := by
  let jU := j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.preimage_preimage_eq (U a)).le
  let sqF := CommSq.mk (morphismRestrict_ι f (U a)).symm
  let sqG := CommSq.mk (morphismRestrict_ι g (U a)).symm
  let sqI := CommSq.mk (morphismRestrict_ι i (f ⁻¹ᵁ U a)).symm
  let sqJ := CommSq.mk (Scheme.Hom.resLE_comp_ι j (h.preimage_preimage_eq (U a)).le).symm
  have hαinv : (pullback i).map αX.inv ≫ (pullbackCompIsoOfCommSq h).hom.app L₁ =
      (pullbackCompIsoOfCommSq h).hom.app L₂ ≫ (pullback j).map αY.inv := by
    exact (CommSq.horiz_inv (f := (pullback i).mapIso αX)
      (i := (pullback j).mapIso αY) ⟨hα⟩).w
  have hc₁ := pullbackCompIsoOfCommSq_cube_comm h (h.restrict (U a))
    sqF sqG sqI sqJ L₁
  have hc₂ := reassoc_of% (pullbackCompIsoOfCommSq_cube_comm h
    (h.restrict (U a)) sqF sqG sqI sqJ L₂)
  have hnatσ := (pullbackCompIsoOfCommSq (h.restrict (U a))).hom.naturality σ.hom
  have hnatX := reassoc_of% ((pullbackCompIsoOfCommSq sqI).inv.naturality αX.inv)
  have hnatY := (pullbackCompIsoOfCommSq sqJ).hom.naturality αY.inv
  simp only [Functor.comp_map] at hnatσ hnatX hnatY
  rw [hφX, hφY, ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqF L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqF.flip L₁,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqG L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqG.flip L₁,
    show sqF.flip.flip = sqF from rfl, show sqG.flip.flip = sqG from rfl]
  simp only [Functor.map_comp, Category.assoc]
  rw [hnatσ, ← cancel_mono ((pullback jU).map ((pullback (g ∣_ U a)).map σ.inv)),
    ← cancel_mono ((pullback jU).map ((pullbackCompIsoOfCommSq sqG).inv.app L₁))]
  simp only [Category.assoc, jU]
  have hσ := Iso.hom_inv_id_map_assoc σ (pullback (g ∣_ U a) ⋙ pullback jU)
    ((pullback jU).map ((pullbackCompIsoOfCommSq sqG).inv.app L₁))
  dsimp only [Functor.comp_map, Functor.comp_obj, jU] at hσ
  rw [hσ, Iso.hom_inv_id_app_map]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, hc₁, hc₂, Iso.hom_inv_id_app_map_assoc, hnatX,
    ← Functor.map_comp_assoc, hαinv, Functor.map_comp_assoc, hnatY]

/-- Transport along a section reduces to conjugation by the identity comparison. -/
theorem pullbackCompIsoOfCommSq_conjugate_section {X : Scheme.{u}} :
    ∀ {U₀ V₀ : Scheme.{u}} {u : U₀ ⟶ X} {v : V₀ ⟶ X} {j₀ : U₀ ⟶ V₀} {i₀ : V₀ ⟶ U₀}
      (hv : j₀ ≫ v = u) (_ : j₀ ≫ i₀ = 𝟙 U₀) (sq : CommSq i₀ v u (𝟙 X))
      {M N : X.Modules} (ψ : (pullback u).obj M ⟶ (pullback u).obj N),
      eqToHom (by rw [hv]) ≫ (pullbackComp j₀ v).inv.app _ ≫
        (pullback j₀).map ((pullbackCompIsoOfCommSq sq).inv.app M ≫
          (pullback i₀).map ψ ≫
          (pullbackCompIsoOfCommSq sq).hom.app N) ≫
        (pullbackComp j₀ v).hom.app _ ≫ eqToHom (by rw [hv]) =
      (pullback u).map ((pullbackId X).hom.app M) ≫ ψ ≫
        (pullback u).map ((pullbackId X).inv.app N) := by
  intro U₀ V₀ u v j₀ i₀ hv hj₀ sq M N ψ
  subst hv
  have hleft (K : X.Modules) :
      (pullbackComp j₀ v).inv.app _ ≫
        (pullback j₀).map ((pullbackCompIsoOfCommSq sq).inv.app K) ≫
        (pullbackCompIsoId hj₀).hom.app _ =
      (pullback (j₀ ≫ v)).map ((pullbackId X).hom.app K) := by
    rw [pullbackCompIsoOfCommSq_inv_app_eq_flip]
    simpa only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl,
      NatTrans.id_app, Category.id_comp] using
      (pullbackCompIsoOfCommSq_section_hom_app
        (j := j₀ ≫ v) rfl sq.flip hj₀ (Category.comp_id (j₀ ≫ v)) K).trans
          (pullbackComp_id_hom (j₀ ≫ v) K)
  have hright (K : X.Modules) :
      (pullbackCompIsoId hj₀).inv.app _ ≫
        (pullback j₀).map ((pullbackCompIsoOfCommSq sq).hom.app K) ≫
        (pullbackComp j₀ v).hom.app _ =
      (pullback (j₀ ≫ v)).map ((pullbackId X).inv.app K) := by
    rw [← cancel_epi ((pullback (j₀ ≫ v)).map
        ((pullbackId X).hom.app K)),
      ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, ← hleft K]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  have hnat := NatIso.naturality_2 (pullbackCompIsoId hj₀) ψ
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [← hleft M, ← hright N, Category.assoc, Category.assoc, reassoc_of% hnat]

/-- The comparison for a square with identity sides is given by the unitors. -/
theorem pullbackCompIsoOfCommSq_id_inv_app {X Y : Scheme.{u}} (σ : X ⟶ Y)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 Y) (M : Y.Modules) :
    (pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app M =
      (pullbackId X).hom.app ((pullback σ).obj M) ≫
        (pullback σ).map ((pullbackId Y).inv.app M) := by
  rw [← cancel_epi ((pullbackId X).inv.app _), Iso.inv_hom_id_app_assoc,
    ← cancel_mono ((pullback σ).map ((pullbackId Y).hom.app _)),
    Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  simp only [Functor.id_obj, CategoryTheory.Functor.map_id]
  have hr : (pullbackId X).inv.app ((pullback σ).obj M) =
      eqToHom (by rw [Category.id_comp, Functor.id_obj]) ≫ (pullbackComp (𝟙 X) σ).inv.app M := by
    simpa only [pullbackCongr, eqToIso.inv, eqToHom_app, Iso.trans_inv, NatTrans.comp_app,
      Functor.rightUnitor_inv_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id] using
      (congrArg (fun e ↦ e.inv.app M) (pullback_id_comp σ)).symm
  simp only [pullbackCompIsoOfCommSq_inv_app]
  rw [reassoc_of% hr]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hl := pullbackComp_id_hom σ M
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app] at hl
  rw [← hl]
  simp only [pullbackCongr, eqToIso.inv, eqToHom_app,
    Iso.inv_hom_id_app_assoc, eqToHom_trans, eqToHom_refl]

end AlgebraicGeometry.Scheme.Modules
