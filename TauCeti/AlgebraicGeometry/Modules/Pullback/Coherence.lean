/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic

/-!
# Transport of module morphisms along pullback comparisons

These formulas describe conjugation by the canonical comparisons for identities,
composites, pasted squares, cubes of open restrictions over a commutative square,
and squares with a section. Conjugation around a commutative square also respects factorizations of
pulled back morphisms (`AlgebraicGeometry.Scheme.Modules.pullback_map_pullback_map_eq`).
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

/-- Let `φ : j^* M ⟶ j^* N`, and suppose that `φ` after the restriction of `u : A ⟶ M` is the
restriction of `a : A ⟶ N`. For a commutative square with bottom side `g : X' ⟶ X`, the same holds
for the pullbacks of `φ`, `u` and `a` to `X'`. -/
theorem pullback_map_pullback_map_eq {X U X' U' : Scheme.{u}} {j : U ⟶ X} {j' : U' ⟶ X'}
    {g : X' ⟶ X} {g' : U' ⟶ U} (sq : CommSq g' j' j g) {A M N : X.Modules}
    {φ : (pullback j).obj M ⟶ (pullback j).obj N} {a : A ⟶ N} {u : A ⟶ M}
    (h : (pullback j).map a = (pullback j).map u ≫ φ) :
    (pullback j').map ((pullback g).map a) = (pullback j').map ((pullback g).map u) ≫
      (pullbackCompIsoOfCommSq sq).inv.app M ≫
        (pullback g').map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N := by
  have h₁ := (pullbackCompIsoOfCommSq sq).inv.naturality a
  have h₂ := (pullbackCompIsoOfCommSq sq).inv.naturality u
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  rw [reassoc_of% h₂, ← Functor.map_comp_assoc, ← h, ← reassoc_of% h₁]
  simp

open Scheme.Opens (ι)
open Scheme.Hom (resLE_comp_ι)

/-- Conjugation along either pair of sides of a square of open restrictions agrees
after transporting by the pullback comparison for the underlying square. -/
theorem pullbackCompIsoOfCommSq_conjugate_cube {X Y Z W : Scheme.{u}}
    {p : Y ⟶ X} {q : W ⟶ Y} {r : Z ⟶ X} {s : W ⟶ Z} (sq : CommSq s q r p)
    {U : X.Opens} {U' : Z.Opens} {V : Y.Opens} {V' : W.Opens}
    (hr : U' ≤ r ⁻¹ᵁ U) (hp : V ≤ p ⁻¹ᵁ U) (hq : V' ≤ q ⁻¹ᵁ V) (hs : V' ≤ s ⁻¹ᵁ U')
    {M N : X.Modules} (φ : (pullback (ι U)).obj M ⟶ (pullback (ι U)).obj N) :
    (pullbackCompIsoOfCommSq ⟨resLE_comp_ι q hq⟩).inv.app ((pullback p).obj M) ≫
      (pullback (q.resLE V V' hq)).map
        ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι p hp⟩).inv.app M ≫
          (pullback (p.resLE U V hp)).map φ ≫
          (pullbackCompIsoOfCommSq ⟨resLE_comp_ι p hp⟩).hom.app N) ≫
      (pullbackCompIsoOfCommSq ⟨resLE_comp_ι q hq⟩).hom.app ((pullback p).obj N) =
    (pullback (ι V')).map ((pullbackCompIsoOfCommSq sq.flip).hom.app M) ≫
      (pullbackCompIsoOfCommSq ⟨resLE_comp_ι s hs⟩).inv.app ((pullback r).obj M) ≫
      (pullback (s.resLE U' V' hs)).map
        ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι r hr⟩).inv.app M ≫
          (pullback (r.resLE U U' hr)).map φ ≫
          (pullbackCompIsoOfCommSq ⟨resLE_comp_ι r hr⟩).hom.app N) ≫
      (pullbackCompIsoOfCommSq ⟨resLE_comp_ι s hs⟩).hom.app ((pullback r).obj N) ≫
      (pullback (ι V')).map ((pullbackCompIsoOfCommSq sq.flip).inv.app N) := by
  have hfront : s.resLE U' V' hs ≫ r.resLE U U' hr = q.resLE V V' hq ≫ p.resLE U V hp := by
    rw [← cancel_mono (ι U)]; simp [Category.assoc, resLE_comp_ι, sq.w]
  let sqU := CommSq.mk (resLE_comp_ι r hr)
  let sqV := CommSq.mk (resLE_comp_ι q hq)
  let sqH := CommSq.mk (resLE_comp_ι p hp)
  let sqS := CommSq.mk (resLE_comp_ι s hs)
  let sqA := CommSq.mk hfront
  have hside (K : X.Modules) :=
    pullbackCompIsoOfCommSq_cube_comm sqU.flip sqV.flip sq sqH sqS sqA K
  simp only [← pullbackCompIsoOfCommSq_inv_app_eq_flip sqV,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqU] at hside
  have hside_inv (K : X.Modules) :
      (pullback (q.resLE V V' hq)).map
          ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι p hp⟩).hom.app K) ≫
        (pullbackCompIsoOfCommSq ⟨resLE_comp_ι q hq⟩).hom.app ((pullback p).obj K) =
      (pullbackCompIsoOfCommSq ⟨hfront⟩).inv.app ((pullback (ι U)).obj K) ≫
        (pullback (s.resLE U' V' hs)).map
          ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι r hr⟩).hom.app K) ≫
        (pullbackCompIsoOfCommSq ⟨resLE_comp_ι s hs⟩).hom.app ((pullback r).obj K) ≫
        (pullback (ι V')).map ((pullbackCompIsoOfCommSq sq).hom.app K) := by
    simpa only [IsIso.inv_comp, ← Functor.map_inv, NatIso.inv_hom_app,
      NatIso.inv_inv_app, Category.assoc] using
      IsIso.inv_eq_inv.mpr (hside K)
  have hnat (Z : (↑V' : Scheme).Modules) :=
    NatIso.naturality_2_assoc (pullbackCompIsoOfCommSq ⟨hfront⟩) φ (Z := Z)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hside M), hside_inv N, hnat,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip sq M,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sq.flip N]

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

/-- The comparison for the flipped square with identity sides is given by the unitors. -/
theorem pullbackCompIsoOfCommSq_id_hom_app {X Y : Scheme.{u}} (σ : X ⟶ Y)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 Y) (M : Y.Modules) :
    (pullbackCompIsoOfCommSq ⟨hcomm⟩).hom.app M =
      (pullbackId X).hom.app ((pullback σ).obj M) ≫
        (pullback σ).map ((pullbackId Y).inv.app M) := by
  let C : CommSq σ (𝟙 X) (𝟙 Y) σ := ⟨hcomm.symm⟩
  have hsq : (⟨hcomm⟩ : CommSq (𝟙 X) σ σ (𝟙 Y)) = C.flip := Subsingleton.elim _ _
  rw [hsq, ← pullbackCompIsoOfCommSq_inv_app_eq_flip C M]
  exact pullbackCompIsoOfCommSq_id_inv_app σ hcomm M

/-- Transport around a commutative square followed by a retraction of its lower edge
equals the direct pullback comparison. -/
lemma pullbackCompIsoOfCommSq_retraction_inv_app {A B C D : Scheme.{u}}
    {τ : A ⟶ B} {U : B ⟶ C} {V : A ⟶ D} {s : D ⟶ C} {r : C ⟶ D}
    (hτ : τ ≫ U = V ≫ s) (h : s ≫ r = 𝟙 D) (M : D.Modules) :
    (pullback V).map ((pullbackCompIsoId h).inv.app M) ≫
      (pullbackCompIsoOfCommSq ⟨hτ⟩).inv.app
        ((pullback r).obj M) ≫
      (pullback τ).map ((pullbackComp U r).hom.app M) =
      (pullbackCongr
        (by rw [← Category.assoc, hτ, Category.assoc, h, Category.comp_id])).inv.app M ≫
      (pullbackComp τ (U ≫ r)).inv.app M := by
  have hw : τ ≫ U ≫ r = V := by
    rw [← Category.assoc, hτ, Category.assoc, h, Category.comp_id]
  let lhs := (pullback V).mapIso
      ((pullbackCompIsoId h).symm.app M) ≪≫
    (pullbackCompIsoOfCommSq ⟨hτ⟩).symm.app
      ((pullback r).obj M) ≪≫
    (pullback τ).mapIso ((pullbackComp U r).app M)
  let rhs := (pullbackCongr hw).symm.app M ≪≫
    (pullbackComp τ (U ≫ r)).symm.app M
  suffices hinv : rhs.inv = lhs.inv from
    congrArg Iso.inv (Iso.ext hinv.symm : lhs.symm = rhs.symm)
  simp only [lhs, rhs, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv,
    pullbackCompIsoId_hom_app, pullbackCompIsoOfCommSq_hom_app,
    Functor.map_comp, Category.assoc]
  rw [← pullbackComp_id_hom V M]
  apply (cancel_epi ((pullback τ).map
    ((pullbackComp U r).hom.app M))).mp
  have h1 := pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
    τ U r M
  rw [reassoc_of% h1, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  congr 1
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Iso.inv_hom_id_app_assoc,
    pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

/-- The two comparison isomorphisms associated to an isomorphism satisfy the triangle law. -/
lemma pullback_map_pullbackCompIsoId_inv_app {X Y : Scheme.{u}} (e : X ≅ Y) (M : Y.Modules) :
    (pullback e.hom).map ((pullbackCompIsoId e.inv_hom_id).inv.app M) ≫
      (pullbackCompIsoId e.hom_inv_id).hom.app ((pullback e.hom).obj M) = 𝟙 _ := by
  apply (cancel_epi ((pullback e.hom).map ((pullbackCompIsoId e.inv_hom_id).hom.app M))).mp
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  apply (cancel_epi ((pullbackComp e.hom (e.inv ≫ e.hom)).inv.app M ≫
    (pullback e.hom).map ((pullbackComp e.inv e.hom).inv.app M))).mp
  rw [Category.assoc, pullbackComp_inv_app_comp_pullbackCompIsoId_hom_app,
    Category.assoc, ← Functor.map_comp, pullbackCompIsoId_hom_app, Iso.inv_hom_id_app_assoc,
    Functor.map_comp, pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pseudofunctor_left_unitality_app]
  simp [pullbackCongr]

end AlgebraicGeometry.Scheme.Modules
