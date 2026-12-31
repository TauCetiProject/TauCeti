/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# Changing the left leg of a site-level 2-fibre product

This is the counterpart for the left leg of
`TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv`. A strong transformation of
the left leg and an invertible triangle over the common target induce a comparison of 2-fibre
products (`TauCeti.Stack.twoFiberProduct.mapLeft`), which is a fibrewise equivalence if the
transformation is. For the identity transformation this says that replacing the left leg by an
isomorphic one gives an equivalent 2-fibre product.

This equivalence depends on the isomorphism of the left legs. For `z₁ z₂ : B ⟶ H`, a section `s₁` of
the first projection of `twoFiberProduct z₁ β` and a section `s₂` of that of `twoFiberProduct z₂ β`
have isomorphic composites to `G` only if `z₁` and `z₂` are isomorphic, and then the isomorphism can
be chosen so that the induced map carries `s₁` to `s₂`
(`TauCeti.Stack.twoFiberProduct.exists_nonempty_comp_mapLeft_iso`).
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F F' G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

section mapLeft

variable {α' : F' ⟶ H} {α : F ⟶ H} (β : G ⟶ H) (κ : F' ⟶ F) (e : α' ≅ κ ≫ α)

/-- The 2-cell over the common target obtained by pasting the triangle on the left with the
pullback comparison. -/
def mapLeftSquareIso : (fst α' β ≫ κ) ≫ α ≅ snd α' β ≫ β :=
  α_ _ _ _ ≪≫ whiskerLeftIso (fst α' β) e.symm ≪≫ iso α' β

-- The body is exposed because the statements of `mapLeft_app_obj_iso_hom` and of the component
-- lemmas below compare morphisms whose sources and targets agree only after unfolding `mapLeft`.
/-- Change the left factor of the 2-fibre product using an invertible triangle. -/
@[expose]
def mapLeft : twoFiberProduct α' β ⟶ twoFiberProduct α β :=
  lift α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e)

/-- The component of the comparison at `U` sends `(x, y, i)` to `(κ x, y, i')`, where `i'` is the
component of `mapLeftSquareIso` at `(x, y, i)`, and a morphism `(f, g)` to `(κ f, g)`. -/
@[simp]
lemma mapLeft_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((mapLeft β κ e).app U).toFunctor =
      liftApp α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e) U :=
  (rfl)

/-- On each fibre, the comparison 2-cell pastes the inverse of the component of the invertible
triangle with the original structure isomorphism. -/
@[simp]
lemma mapLeftSquareIso_hom_app (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α' β).obj U) :
    ((mapLeftSquareIso β κ e).hom.as.app U).toNatTrans.app x =
      (e.inv.as.app U).toNatTrans.app x.fst ≫ x.iso.hom := by
  -- The associator of `Cat` acts by an identity on objects, and the component of `iso α' β` at `x`
  -- is by definition the structure isomorphism of `x`.
  change 𝟙 _ ≫ (e.inv.as.app U).toNatTrans.app x.fst ≫ x.iso.hom = _
  exact Category.id_comp _

/-- The structure isomorphism of the image of `x` under the comparison is that of `x` composed
with the inverse of `e`. -/
lemma mapLeft_app_obj_iso_hom (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α' β).obj U) :
    (((mapLeft β κ e).app U).toFunctor.obj x).iso.hom =
      (e.inv.as.app U).toNatTrans.app x.fst ≫ x.iso.hom :=
  mapLeftSquareIso_hom_app β κ e U x

/-- The left projection of the comparison is the original left projection followed by the chosen
map of left-hand factors. -/
def mapLeftCompFst : mapLeft β κ e ≫ fst α β ≅ fst α' β ≫ κ :=
  liftCompFst α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e)

/-- The right projection is preserved by the comparison. -/
def mapLeftCompSnd : mapLeft β κ e ≫ snd α β ≅ snd α' β :=
  liftCompSnd α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e)

/-- The components of `mapLeftCompFst` are identities. -/
@[simp]
lemma mapLeftCompFst_hom_as_app_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj U) :
    ((mapLeftCompFst β κ e).hom.as.app U).toNatTrans.app x =
      𝟙 ((κ.app U).toFunctor.obj x.fst) :=
  (rfl)

/-- The components of the inverse of `mapLeftCompFst` are identities. -/
@[simp]
lemma mapLeftCompFst_inv_as_app_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj U) :
    ((mapLeftCompFst β κ e).inv.as.app U).toNatTrans.app x =
      𝟙 ((κ.app U).toFunctor.obj x.fst) :=
  (rfl)

/-- The components of `mapLeftCompSnd` are identities. -/
@[simp]
lemma mapLeftCompSnd_hom_as_app_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj U) :
    ((mapLeftCompSnd β κ e).hom.as.app U).toNatTrans.app x = 𝟙 x.snd :=
  (rfl)

/-- The components of the inverse of `mapLeftCompSnd` are identities. -/
@[simp]
lemma mapLeftCompSnd_inv_as_app_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj U) :
    ((mapLeftCompSnd β κ e).inv.as.app U).toNatTrans.app x = 𝟙 x.snd :=
  (rfl)

/-- The 2-cell `iso α β` restricted along `mapLeft` is the pasted 2-cell `mapLeftSquareIso`, up to
the identifications `mapLeftCompFst` and `mapLeftCompSnd` of the projections. -/
lemma whiskerLeft_mapLeft_iso_hom :
    mapLeft β κ e ◁ (iso α β).hom =
      (α_ _ _ _).inv ≫ (mapLeftCompFst β κ e).hom ▷ α ≫ (mapLeftSquareIso β κ e).hom ≫
        (mapLeftCompSnd β κ e).inv ▷ β ≫ (α_ _ _ _).hom :=
  whiskerLeft_lift_iso_hom α β _ _ _

/-- On each fibre, the comparison of left factors is the comparison of right factors conjugated by
the interchange of the factors. -/
private def swapMapRightSwapAppIso (U : LocallyDiscrete Cᵒᵖ) :
    ((swap α' β).app U).toFunctor ⋙
        liftApp β α (fst β α') (snd β α' ≫ κ) (mapRightSquareIso β κ e) U ⋙
          ((swap β α).app U).toFunctor ≅
      liftApp α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e) U :=
  -- The components of `swap` are functors `liftApp` too, so by definition both sides send `x` to an
  -- object with components `κ x.fst` and `x.snd`, and a morphism `f` to `(κ f.fst, f.snd)`.
  NatIso.ofComponents (fun x ↦ CategoricalPullback.mkIso (Iso.refl ((κ.app U).toFunctor.obj x.fst))
    (Iso.refl x.snd) (by
      let E := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e U)).app x.fst
      have hE : E.hom = (e.hom.as.app U).toNatTrans.app x.fst :=
        congrArg (fun m ↦ m.toNatTrans.app x.fst) (Pseudofunctor.StrongTrans.isoApp_hom e U)
      have hE' : E.inv = (e.inv.as.app U).toNatTrans.app x.fst :=
        congrArg (fun m ↦ m.toNatTrans.app x.fst) (Pseudofunctor.StrongTrans.isoApp_inv e U)
      let i := liftIso β α (fst β α') (snd β α' ≫ κ) (mapRightSquareIso β κ e) U
        (((swap α' β).app U).toFunctor.obj x)
      have hi : i = x.iso.symm ≪≫ E :=
        Iso.ext ((mapRightSquareIso_hom_app β κ e U _).trans
          (congrArg (x.iso.inv ≫ ·) hE.symm))
      have h : (liftIso α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e) U x).hom = i.inv :=
        (mapLeftSquareIso_hom_app β κ e U x).trans (by
          rw [hi, ← hE', Iso.trans_inv, Iso.symm_inv])
      -- The structure isomorphisms of the two objects are the left-hand side of `h` and `i.symm`.
      -- The objects of the identities are components of the objects in the types of the morphisms,
      -- so `rw` does not find these identities.
      exact ((congrArg (· ≫ _) ((α.app U).toFunctor.map_id _)).trans (Category.id_comp _)).trans
        (h.trans ((congrArg (i.inv ≫ ·) ((β.app U).toFunctor.map_id _)).trans
          (Category.comp_id _)).symm)))
    fun f ↦ by
      apply CategoricalPullback.hom_ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison is an equivalence on a fibre if the map of left-hand factors is. -/
instance isEquivalence_mapLeft_app (U : LocallyDiscrete Cᵒᵖ)
    [(κ.app U).toFunctor.IsEquivalence] : ((mapLeft β κ e).app U).toFunctor.IsEquivalence := by
  have h := isEquivalence_mapRight_app β κ e U
  rw [mapRight_app_toFunctor] at h
  rw [mapLeft_app_toFunctor]
  -- The fibres of the 2-fibre products are categorical pullbacks by definition only, so instance
  -- search does not find that the composite is an equivalence.
  exact (Functor.isEquivalence_iff_of_iso (swapMapRightSwapAppIso β κ e U)).1
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_swap_app α' β U)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h (isEquivalence_swap_app β α U)))

end mapLeft

section Section

variable {B : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} {β : G ⟶ H}

/-- For a section `s` of the first projection of `twoFiberProduct z β`, the restriction to `s` of
the structure isomorphism of the 2-fibre product identifies `z` with the composite of `s ≫ snd` and
`β`. -/
def sectionIso {z : B ⟶ H} (s : B ⟶ twoFiberProduct z β) (a : s ≫ fst z β ≅ 𝟙 B) :
    z ≅ (s ≫ snd z β) ≫ β :=
  (λ_ z).symm ≪≫ whiskerRightIso a.symm z ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso s (iso z β) ≪≫
    (α_ _ _ _).symm

lemma sectionIso_hom_as_app_toNatTrans_app {z : B ⟶ H} (s : B ⟶ twoFiberProduct z β)
    (a : s ≫ fst z β ≅ 𝟙 B) (X : LocallyDiscrete Cᵒᵖ) (k : B.obj X) :
    ((sectionIso s a).hom.as.app X).toNatTrans.app k =
      (z.app X).toFunctor.map ((a.inv.as.app X).toNatTrans.app k) ≫
        ((s.app X).toFunctor.obj k).iso.hom := by
  -- `change` evaluates the five composed 2-cells: the unitor and the associators have identity
  -- components, and those of the whiskerings are given by `a.inv` and `iso z β`.
  -- `Cat.Hom₂.comp_app` does not apply: after `leftUnitor_inv_as_app` the target of `(λ_ (z.app X)).inv` is `𝟙 _ ≫ z.app X`, which is
  -- `(𝟙 B ≫ z).app X` only by definition.
  change 𝟙 ((z.app X).toFunctor.obj k) ≫
    (z.app X).toFunctor.map ((a.inv.as.app X).toNatTrans.app k) ≫
      𝟙 ((z.app X).toFunctor.obj ((s.app X).toFunctor.obj k).fst) ≫
        ((s.app X).toFunctor.obj k).iso.hom ≫
          𝟙 ((β.app X).toFunctor.obj ((s.app X).toFunctor.obj k).snd) = _
  simp only [Category.id_comp, Category.comp_id]
  -- The middle identity is over an object that is the target of the first factor only by
  -- definition.
  exact congrArg (_ ≫ ·) (Category.id_comp _)

lemma sectionIso_inv_as_app_toNatTrans_app {z : B ⟶ H} (s : B ⟶ twoFiberProduct z β)
    (a : s ≫ fst z β ≅ 𝟙 B) (X : LocallyDiscrete Cᵒᵖ) (k : B.obj X) :
    ((sectionIso s a).inv.as.app X).toNatTrans.app k =
      ((s.app X).toFunctor.obj k).iso.inv ≫
        (z.app X).toFunctor.map ((a.hom.as.app X).toNatTrans.app k) := by
  -- As in `sectionIso_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply.
  change (((𝟙 ((β.app X).toFunctor.obj ((s.app X).toFunctor.obj k).snd) ≫
    ((s.app X).toFunctor.obj k).iso.inv) ≫
      𝟙 ((z.app X).toFunctor.obj ((s.app X).toFunctor.obj k).fst)) ≫
        (z.app X).toFunctor.map ((a.hom.as.app X).toNatTrans.app k)) ≫
          𝟙 ((z.app X).toFunctor.obj k) = _
  simp only [Category.id_comp, Category.comp_id]
  -- The last identity is over the image of `k` under `𝟙 B ≫ z`, which is that under `z` by
  -- definition.
  exact Category.comp_id _

/-- The computation behind `exists_nonempty_comp_mapLeft_iso`, in one fibre. -/
private lemma comp_eq_of_naturality {D : Type*} [Category* D] {a a' b b' c c' d : D}
    {E : a ⟶ b} {p : b ⟶ b'} {q : a ⟶ a'} {E' : a' ⟶ b'} (hE : E ≫ p = q ≫ E')
    {q₂ : a' ⟶ c} {φ₂ : c ⟶ c'} {m : c' ⟶ d} {φ : d ⟶ b}
    (hE' : E' = (q₂ ≫ φ₂) ≫ m ≫ φ ≫ p) {p' : b' ⟶ b} (hp : p ≫ p' = 𝟙 b)
    {φ₁ : b ⟶ d} (hφ : φ ≫ φ₁ = 𝟙 d) {m' : d ⟶ c'} (hm : m ≫ m' = 𝟙 c') :
    (q ≫ q₂) ≫ φ₂ = E ≫ φ₁ ≫ m' := by
  have h : E = q ≫ q₂ ≫ φ₂ ≫ m ≫ φ := by
    rw [← Category.comp_id E, ← hp, ← Category.assoc, hE, hE']
    simp [hp]
  rw [h]
  simp [reassoc_of% hφ, hm]

/-- The components of the inverse of the isomorphism `z₁ ≅ z₂` constructed from two sections in
`exists_nonempty_comp_mapLeft_iso`. -/
private lemma sectionIso_trans_symm_inv_as_app_toNatTrans_app {z₁ z₂ : B ⟶ H}
    (s₁ : B ⟶ twoFiberProduct z₁ β) (s₂ : B ⟶ twoFiberProduct z₂ β) (a₁ : s₁ ≫ fst z₁ β ≅ 𝟙 B)
    (a₂ : s₂ ≫ fst z₂ β ≅ 𝟙 B) (c : s₁ ≫ snd z₁ β ≅ s₂ ≫ snd z₂ β) (X : LocallyDiscrete Cᵒᵖ)
    (k : B.obj X) :
    ((sectionIso s₁ a₁ ≪≫ whiskerRightIso c β ≪≫
      (sectionIso s₂ a₂).symm).inv.as.app X).toNatTrans.app k =
        ((z₂.app X).toFunctor.map ((a₂.inv.as.app X).toNatTrans.app k) ≫
          ((s₂.app X).toFunctor.obj k).iso.hom) ≫
            (β.app X).toFunctor.map ((c.inv.as.app X).toNatTrans.app k) ≫
              ((s₁.app X).toFunctor.obj k).iso.inv ≫
                (z₁.app X).toFunctor.map ((a₁.hom.as.app X).toNatTrans.app k) := by
  -- As in `sectionIso_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply.
  change (((sectionIso s₂ a₂).hom.as.app X).toNatTrans.app k ≫
    (β.app X).toFunctor.map ((c.inv.as.app X).toNatTrans.app k)) ≫
      ((sectionIso s₁ a₁).inv.as.app X).toNatTrans.app k = _
  rw [sectionIso_hom_as_app_toNatTrans_app, sectionIso_inv_as_app_toNatTrans_app]
  exact Category.assoc _ _ _

/-- Let `s₁` and `s₂` be sections of the first projections of `twoFiberProduct z₁ β` and
`twoFiberProduct z₂ β`, with isomorphic composites to `G`. Then `z₁` and `z₂` are isomorphic, by an
isomorphism whose induced map of 2-fibre products sends `s₁` to `s₂`. -/
theorem exists_nonempty_comp_mapLeft_iso {z₁ z₂ : B ⟶ H} (s₁ : B ⟶ twoFiberProduct z₁ β)
    (s₂ : B ⟶ twoFiberProduct z₂ β) (a₁ : s₁ ≫ fst z₁ β ≅ 𝟙 B) (a₂ : s₂ ≫ fst z₂ β ≅ 𝟙 B)
    (c : s₁ ≫ snd z₁ β ≅ s₂ ≫ snd z₂ β) :
    ∃ ε : z₁ ≅ z₂, Nonempty (s₁ ≫ mapLeft β (𝟙 B) (ε ≪≫ (λ_ z₂).symm) ≅ s₂) := by
  let ε : z₁ ≅ z₂ := sectionIso s₁ a₁ ≪≫ whiskerRightIso c β ≪≫ (sectionIso s₂ a₂).symm
  let ε' : z₁ ≅ 𝟙 B ≫ z₂ := ε ≪≫ (λ_ z₂).symm
  let e₁ : (s₁ ≫ mapLeft β (𝟙 B) ε') ≫ fst z₂ β ≅ s₂ ≫ fst z₂ β :=
    (α_ _ _ _ ≪≫ whiskerLeftIso s₁ (mapLeftCompFst β (𝟙 B) ε' ≪≫ ρ_ _) ≪≫ a₁) ≪≫ a₂.symm
  let e₂ : (s₁ ≫ mapLeft β (𝟙 B) ε') ≫ snd z₂ β ≅ s₂ ≫ snd z₂ β :=
    (α_ _ _ _ ≪≫ whiskerLeftIso s₁ (mapLeftCompSnd β (𝟙 B) ε')) ≪≫ c
  refine ⟨ε, ⟨isoMk z₂ β e₁ e₂ ?_⟩⟩
  refine (Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff _ _ _).mpr fun X k ↦ ?_
  have h₁ : (e₁.hom.as.app X).toNatTrans.app k =
      (a₁.hom.as.app X).toNatTrans.app k ≫ (a₂.inv.as.app X).toNatTrans.app k := by
    -- As in `sectionIso_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply. The
    -- identities are the components of the associator and of the unitor.
    let x := ((s₁.app X).toFunctor.obj k).fst
    change (𝟙 x ≫ (((mapLeftCompFst β (𝟙 B) ε').hom.as.app X).toNatTrans.app
      ((s₁.app X).toFunctor.obj k) ≫ 𝟙 x) ≫ (a₁.hom.as.app X).toNatTrans.app k) ≫
        (a₂.inv.as.app X).toNatTrans.app k = _
    rw [mapLeftCompFst_hom_as_app_toNatTrans_app]
    -- The first component of `s₁ k` and its image under `𝟙 B` agree by definition.
    change (𝟙 x ≫ (𝟙 x ≫ 𝟙 x) ≫ _) ≫ _ = _
    simp only [Category.id_comp]
    exact congrArg (· ≫ _) (Category.id_comp _)
  have h₂ : (e₂.hom.as.app X).toNatTrans.app k = (c.hom.as.app X).toNatTrans.app k := by
    -- As for `h₁`.
    change (𝟙 ((s₁.app X).toFunctor.obj k).snd ≫
      ((mapLeftCompSnd β (𝟙 B) ε').hom.as.app X).toNatTrans.app ((s₁.app X).toFunctor.obj k)) ≫
        (c.hom.as.app X).toNatTrans.app k = _
    rw [mapLeftCompSnd_hom_as_app_toNatTrans_app]
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)
  have ha : (z₁.app X).toFunctor.map ((a₁.hom.as.app X).toNatTrans.app k) ≫
      (z₁.app X).toFunctor.map ((a₁.inv.as.app X).toNatTrans.app k) = 𝟙 _ := by
    rw [← Functor.map_comp, Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app,
      Functor.map_id]
  have hc : (β.app X).toFunctor.map ((c.inv.as.app X).toNatTrans.app k) ≫
      (β.app X).toFunctor.map ((c.hom.as.app X).toNatTrans.app k) = 𝟙 _ := by
    rw [← Functor.map_comp, Pseudofunctor.StrongTrans.inv_hom_id_as_app_toNatTrans_app,
      Functor.map_id]
  have key := comp_eq_of_naturality
    ((ε.inv.as.app X).toNatTrans.naturality ((a₁.hom.as.app X).toNatTrans.app k)).symm
    (sectionIso_trans_symm_inv_as_app_toNatTrans_app s₁ s₂ a₁ a₂ c X k) ha
    (Iso.inv_hom_id ((s₁.app X).toFunctor.obj k).iso) hc
  have hiso : (((mapLeft β (𝟙 B) ε').app X).toFunctor.obj ((s₁.app X).toFunctor.obj k)).iso.hom =
      (ε.inv.as.app X).toNatTrans.app _ ≫ ((s₁.app X).toFunctor.obj k).iso.hom :=
    -- The component of `ε'.inv` is that of `ε.inv` after an identity.
    (mapLeft_app_obj_iso_hom β (𝟙 B) ε' X _).trans (congrArg (· ≫ _) (Category.id_comp _))
  exact (congrArg (· ≫ _) ((congrArg (z₂.app X).toFunctor.map h₁).trans
    (Functor.map_comp _ _ _))).trans <| key.trans <| (Category.assoc _ _ _).symm.trans <|
      congrArg₂ (· ≫ ·) hiso.symm
        (congrArg (β.app X).toFunctor.map h₂.symm)

end Section

end TauCeti.Stack.twoFiberProduct
