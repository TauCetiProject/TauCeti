/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# Isomorphic left legs of a 2-fibre product

Let `β : G ⟶ H` be a strong transformation of category-valued pseudofunctors. An isomorphism
`ε : α ≅ α'` of strong transformations `F ⟶ H` induces a map
`twoFiberProduct α β ⟶ twoFiberProduct α' β` over `F` and `G`, whose components are equivalences:
it sends `(x, y, e)` to `(x, y, ε⁻¹ ≫ e)`.

This map depends on `ε`. For `z₁ z₂ : B ⟶ H`, a section `s₁` of the first projection of
`twoFiberProduct z₁ β` and a section `s₂` of that of `twoFiberProduct z₂ β` have isomorphic
composites to `G` only if `z₁` and `z₂` are isomorphic, and then `ε` can be chosen so that the
induced map carries `s₁` to `s₂`.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.mapLeftIso`: the map induced by an isomorphism of left legs.
* `TauCeti.Stack.twoFiberProduct.exists_nonempty_comp_mapLeftIso_iso`: moving one section to
  another.
-/

universe u' v' v u

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

public section

namespace TauCeti.Stack.twoFiberProduct

variable {C : Type u} [Category.{v} C]
  {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

section mapLeftIso

/-- The computation behind the fullness of `mapLeftIso`, in one fibre. -/
private lemma comp_eq_comp_of_naturality {D : Type*} [Category* D] {a a' b b' c c' : D}
    {m : a ⟶ a'} {i' : a' ⟶ b'} {y : b' ⟶ c'} {i : a ⟶ b} {x : b ⟶ c} {s : c ⟶ c'}
    (hw : m ≫ i' ≫ y = (i ≫ x) ≫ s) {m' : b ⟶ b'} (hn : m ≫ i' = i ≫ m') {j : b ⟶ a}
    (hj : j ≫ i = 𝟙 b) : m' ≫ y = x ≫ s := by
  have h : i ≫ m' ≫ y = i ≫ x ≫ s := by
    rw [← Category.assoc, ← hn, Category.assoc, hw, Category.assoc]
  simpa [reassoc_of% hj] using congrArg (j ≫ ·) h

variable {α α' : F ⟶ H} (ε : α ≅ α') (β : G ⟶ H)

/-- The map of 2-fibre products induced by an isomorphism `ε : α ≅ α'` of left legs. It is the
identity on both factors, and composes the structure isomorphism with the inverse of `ε`
(`mapLeftIso_app_obj_iso_hom`). -/
@[expose]
def mapLeftIso : twoFiberProduct α β ⟶ twoFiberProduct α' β :=
  lift α' β (fst α β) (snd α β) (whiskerLeftIso (fst α β) ε.symm ≪≫ iso α β)

/-- The map `mapLeftIso ε β` is compatible with the first projections. -/
def mapLeftIsoCompFst : mapLeftIso ε β ≫ fst α' β ≅ fst α β :=
  liftCompFst _ _ _ _ _

/-- The map `mapLeftIso ε β` is compatible with the second projections. -/
def mapLeftIsoCompSnd : mapLeftIso ε β ≫ snd α' β ≅ snd α β :=
  liftCompSnd _ _ _ _ _

/-- The structure isomorphism of the image of `x` under `mapLeftIso ε β` is that of `x` composed
with the inverse of `ε`. -/
lemma mapLeftIso_app_obj_iso_hom (X : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β).obj X) :
    (((mapLeftIso ε β).app X).toFunctor.obj x).iso.hom =
      (ε.inv.as.app X).toNatTrans.app x.fst ≫ x.iso.hom :=
  (rfl)

instance isEquivalence_mapLeftIso_app (X : LocallyDiscrete Cᵒᵖ) :
    ((mapLeftIso ε β).app X).toFunctor.IsEquivalence := by
  have h₁ (x : F.obj X) :
      (ε.hom.as.app X).toNatTrans.app x ≫ (ε.inv.as.app X).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun m ↦ (m.as.app X).toNatTrans.app x) ε.hom_inv_id
  have h₂ (x : F.obj X) :
      (ε.inv.as.app X).toNatTrans.app x ≫ (ε.hom.as.app X).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun m ↦ (m.as.app X).toNatTrans.app x) ε.inv_hom_id
  refine { faithful := ⟨fun h ↦ ?_⟩, full := ⟨fun {x y} g ↦ ?_⟩, essSurj := ⟨fun y ↦ ?_⟩ }
  · exact CategoricalPullback.hom_ext (congrArg (fun m ↦ m.fst) h) (congrArg (fun m ↦ m.snd) h)
  · -- A morphism between the images of `x` and `y` is compatible with the structure isomorphisms
    -- of `x` and `y`, because the components of `ε` are natural and invertible.
    refine ⟨⟨g.fst, g.snd, ?_⟩, rfl⟩
    have hw : (α'.app X).toFunctor.map g.fst ≫ (ε.inv.as.app X).toNatTrans.app y.fst ≫ y.iso.hom =
        ((ε.inv.as.app X).toNatTrans.app x.fst ≫ x.iso.hom) ≫ (β.app X).toFunctor.map g.snd := g.w
    have hn : (α'.app X).toFunctor.map g.fst ≫ (ε.inv.as.app X).toNatTrans.app y.fst =
        (ε.inv.as.app X).toNatTrans.app x.fst ≫ (α.app X).toFunctor.map g.fst :=
      (ε.inv.as.app X).toNatTrans.naturality g.fst
    exact comp_eq_comp_of_naturality hw hn (h₁ x.fst)
  · refine ⟨⟨y.fst, y.snd, ⟨(ε.hom.as.app X).toNatTrans.app y.fst ≫ y.iso.hom,
      y.iso.inv ≫ (ε.inv.as.app X).toNatTrans.app y.fst, ?_, ?_⟩⟩,
      ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
    · rw [Category.assoc, Iso.hom_inv_id_assoc, h₁]
    · rw [Category.assoc, reassoc_of% (h₂ y.fst), Iso.inv_hom_id]
    · -- The image of the chosen object has the structure isomorphism of `y`.
      change (α'.app X).toFunctor.map (𝟙 _) ≫ y.iso.hom =
        ((ε.inv.as.app X).toNatTrans.app y.fst ≫ (ε.hom.as.app X).toNatTrans.app y.fst ≫
          y.iso.hom) ≫ (β.app X).toFunctor.map (𝟙 _)
      rw [reassoc_of% (h₂ y.fst)]
      simp

end mapLeftIso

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
  -- The unitors and associators have identity components, and the components of whiskerings are
  -- those of the whiskered modifications, by definition.
  change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.id_comp]
  exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))

lemma sectionIso_inv_as_app_toNatTrans_app {z : B ⟶ H} (s : B ⟶ twoFiberProduct z β)
    (a : s ≫ fst z β ≅ 𝟙 B) (X : LocallyDiscrete Cᵒᵖ) (k : B.obj X) :
    ((sectionIso s a).inv.as.app X).toNatTrans.app k =
      ((s.app X).toFunctor.obj k).iso.inv ≫
        (z.app X).toFunctor.map ((a.hom.as.app X).toNatTrans.app k) := by
  -- As for `sectionIso_hom_as_app_toNatTrans_app`.
  change ((((𝟙 _ ≫ _) ≫ 𝟙 _) ≫ _) ≫ 𝟙 _) = _
  rw [Category.comp_id]
  exact congrArg (· ≫ _) ((Category.comp_id _).trans (Category.id_comp _))

/-- The computation behind `exists_nonempty_comp_mapLeftIso_iso`, in one fibre. -/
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

/-- Let `s₁` and `s₂` be sections of the first projections of `twoFiberProduct z₁ β` and
`twoFiberProduct z₂ β`, with isomorphic composites to `G`. Then `z₁` and `z₂` are isomorphic, by an
isomorphism whose induced map of 2-fibre products sends `s₁` to `s₂`. -/
theorem exists_nonempty_comp_mapLeftIso_iso {z₁ z₂ : B ⟶ H} (s₁ : B ⟶ twoFiberProduct z₁ β)
    (s₂ : B ⟶ twoFiberProduct z₂ β) (a₁ : s₁ ≫ fst z₁ β ≅ 𝟙 B) (a₂ : s₂ ≫ fst z₂ β ≅ 𝟙 B)
    (c : s₁ ≫ snd z₁ β ≅ s₂ ≫ snd z₂ β) :
    ∃ ε : z₁ ≅ z₂, Nonempty (s₁ ≫ mapLeftIso ε β ≅ s₂) := by
  let ε : z₁ ≅ z₂ := sectionIso s₁ a₁ ≪≫ whiskerRightIso c β ≪≫ (sectionIso s₂ a₂).symm
  let e₁ : (s₁ ≫ mapLeftIso ε β) ≫ fst z₂ β ≅ s₂ ≫ fst z₂ β :=
    (α_ _ _ _ ≪≫ whiskerLeftIso s₁ (mapLeftIsoCompFst ε β) ≪≫ a₁) ≪≫ a₂.symm
  let e₂ : (s₁ ≫ mapLeftIso ε β) ≫ snd z₂ β ≅ s₂ ≫ snd z₂ β :=
    (α_ _ _ _ ≪≫ whiskerLeftIso s₁ (mapLeftIsoCompSnd ε β)) ≪≫ c
  refine ⟨ε, ⟨isoMk z₂ β e₁ e₂ ?_⟩⟩
  refine (Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff _ _ _).mpr fun X k ↦ ?_
  have h₁ : (e₁.hom.as.app X).toNatTrans.app k =
      (a₁.hom.as.app X).toNatTrans.app k ≫ (a₂.inv.as.app X).toNatTrans.app k := by
    -- The associator and `mapLeftIsoCompFst` have identity components.
    change (𝟙 _ ≫ 𝟙 _ ≫ _) ≫ _ = _
    exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.id_comp _))
  have h₂ : (e₂.hom.as.app X).toNatTrans.app k = (c.hom.as.app X).toNatTrans.app k := by
    -- The associator and `mapLeftIsoCompSnd` have identity components.
    change (𝟙 _ ≫ 𝟙 _) ≫ _ = _
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)
  have hε : (ε.inv.as.app X).toNatTrans.app k =
      ((z₂.app X).toFunctor.map ((a₂.inv.as.app X).toNatTrans.app k) ≫
        ((s₂.app X).toFunctor.obj k).iso.hom) ≫
          (β.app X).toFunctor.map ((c.inv.as.app X).toNatTrans.app k) ≫
            ((s₁.app X).toFunctor.obj k).iso.inv ≫
              (z₁.app X).toFunctor.map ((a₁.hom.as.app X).toNatTrans.app k) := by
    -- The component of a composite is the composite of the components.
    exact (congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (sectionIso_hom_as_app_toNatTrans_app s₂ a₂ X k))
      (sectionIso_inv_as_app_toNatTrans_app s₁ a₁ X k)).trans (Category.assoc _ _ _)
  have ha : (z₁.app X).toFunctor.map ((a₁.hom.as.app X).toNatTrans.app k) ≫
      (z₁.app X).toFunctor.map ((a₁.inv.as.app X).toNatTrans.app k) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (z₁.app X).toFunctor.map (congrArg (fun m ↦ (m.as.app X).toNatTrans.app k)
      a₁.hom_inv_id)).trans (Functor.map_id _ _)
  have hc : (β.app X).toFunctor.map ((c.inv.as.app X).toNatTrans.app k) ≫
      (β.app X).toFunctor.map ((c.hom.as.app X).toNatTrans.app k) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (β.app X).toFunctor.map (congrArg (fun m ↦ (m.as.app X).toNatTrans.app k)
      c.inv_hom_id)).trans (Functor.map_id _ _)
  have key := comp_eq_of_naturality
    ((ε.inv.as.app X).toNatTrans.naturality ((a₁.hom.as.app X).toNatTrans.app k)).symm hε ha
    (Iso.inv_hom_id ((s₁.app X).toFunctor.obj k).iso) hc
  -- The structure isomorphism of the image of `s₁ k` is given by `mapLeftIso_app_obj_iso_hom`.
  exact (congrArg (· ≫ _) ((congrArg (z₂.app X).toFunctor.map h₁).trans
    (Functor.map_comp _ _ _))).trans <| key.trans <| (Category.assoc _ _ _).symm.trans
      (congrArg (_ ≫ (β.app X).toFunctor.map ·) h₂.symm)

end Section

end TauCeti.Stack.twoFiberProduct

end
