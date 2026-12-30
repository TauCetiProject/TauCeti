/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# Changing the left leg of a 2-fibre product

Let `β : G ⟶ H` be a strong transformation of category-valued pseudofunctors. A strong
transformation `κ : F' ⟶ F` and an invertible triangle `e : α' ≅ κ ≫ α` over `H` induce a map
`twoFiberProduct α' β ⟶ twoFiberProduct α β` over `κ` and `G`: it sends `(x, y, i)` to
`(κ x, y, e⁻¹ ≫ i)`. Its components are equivalences if those of `κ` are.

In particular, for `κ` the identity, an isomorphism `ε : α' ≅ α` of left legs induces an equivalence
of 2-fibre products, which depends on `ε`. For `z₁ z₂ : B ⟶ H`, a section `s₁` of the first
projection of `twoFiberProduct z₁ β` and a section `s₂` of that of `twoFiberProduct z₂ β` have
isomorphic composites to `G` only if `z₁` and `z₂` are isomorphic, and then `ε` can be chosen so
that the induced map carries `s₁` to `s₂`.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.mapLeft`: the map induced by a map of left factors and an
  invertible triangle.
* `TauCeti.Stack.twoFiberProduct.exists_nonempty_comp_mapLeft_iso`: moving one section to
  another.
-/

universe u' v' v u

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

public section

namespace TauCeti.Stack.twoFiberProduct

variable {C : Type u} [Category.{v} C]
  {F F' G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

section mapLeft

/-- The computation behind `mapLeft_app_obj_iso_hom`, in one fibre. -/
private lemma eq_comp_of_comp_eq_id {D : Type*} [Category* D] {a b c : D} {l : a ⟶ b} {i : b ⟶ c}
    {p : c ⟶ a} (hl : l ≫ i ≫ p = 𝟙 a) {q : a ⟶ c} (hp : p ≫ q = 𝟙 c) {j : c ⟶ b}
    (hi : i ≫ j = 𝟙 b) : l = q ≫ j := by
  have h : l ≫ i = q := by
    simpa [hp] using congrArg (· ≫ q) hl
  rw [← h, Category.assoc, hi, Category.comp_id]

variable {α' : F' ⟶ H} {α : F ⟶ H} (β : G ⟶ H) (κ : F' ⟶ F) (e : α' ≅ κ ≫ α)

-- The body is exposed because the statements of `mapLeft_app_obj_iso_hom` and of the component
-- lemmas below compare morphisms whose sources and targets agree only after unfolding `mapLeft`.
/-- Change the left factor of the 2-fibre product using an invertible triangle. The map is `κ` on
the left factor and the identity on the right one, and composes the structure isomorphism with the
inverse of `e` (`mapLeft_app_obj_iso_hom`). It is `mapRight` for the 2-fibre products with
interchanged factors. -/
@[expose]
def mapLeft : twoFiberProduct α' β ⟶ twoFiberProduct α β :=
  swap α' β ≫ mapRight β κ e ≫ swap β α

/-- The first projection of the comparison is the original first projection followed by the chosen
map of left-hand factors. -/
def mapLeftCompFst : mapLeft β κ e ≫ fst α β ≅ fst α' β ≫ κ :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompFst β α) ≪≫
    mapRightCompSnd β κ e) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (swapCompSnd α' β) κ

/-- The second projection is preserved by the comparison. -/
def mapLeftCompSnd : mapLeft β κ e ≫ snd α β ≅ snd α' β :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompSnd β α) ≪≫
    mapRightCompFst β κ e) ≪≫ swapCompFst α' β

/-- The structure isomorphism of the image of `x` under the comparison is that of `x` composed
with the inverse of `e`. -/
lemma mapLeft_app_obj_iso_hom (X : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α' β).obj X) :
    (((mapLeft β κ e).app X).toFunctor.obj x).iso.hom =
      (e.inv.as.app X).toNatTrans.app x.fst ≫ x.iso.hom := by
  -- The comparison 2-cell `μ` of `mapRight` at the image of `x` under the first `swap`.
  let μ := mapRightSquareIso β κ e
  let y := ((swap α' β).app X).toFunctor.obj x
  -- By definition, the structure isomorphism of `y` is the inverse of that of `x`.
  have hμ : (μ.hom.as.app X).toNatTrans.app y =
      x.iso.inv ≫ (e.hom.as.app X).toNatTrans.app x.fst :=
    mapRightSquareIso_hom_app β κ e X y
  -- The second `swap` inverts the structure isomorphism of the image of `y`, by definition.
  exact (mapRight_app_obj_iso_inv β κ e X y).trans <|
    eq_comp_of_comp_eq_id
      (hμ ▸ Pseudofunctor.StrongTrans.inv_hom_id_as_app_toNatTrans_app μ X y)
      (Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app e X x.fst) x.iso.inv_hom_id

/-- The components of `mapLeftCompFst` are identities. -/
@[simp]
lemma mapLeftCompFst_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj X) :
    ((mapLeftCompFst β κ e).hom.as.app X).toNatTrans.app x =
      𝟙 ((κ.app X).toFunctor.obj x.fst) := by
  -- `change` evaluates the composite: the associators and the comparisons of `swap` have identity
  -- components, and the last factor is the image of one of them under `κ`. The component lemmas do
  -- not reach this form. After `Pseudofunctor.StrongTrans.homCategory_comp_as_app` and
  -- `associator_hom_as_app` the factors are 2-cells such as `(α_ (η.app X) _ _).hom`, whose targets
  -- are the 1-morphisms `η.app X ≫ _` only by definition of the composite `η ≫ _`. So the composite
  -- is not type-correct at the transparency of `simp` and `rw`, and `Cat.Hom₂.comp_app` does not
  -- apply to it.
  let z := (κ.app X).toFunctor.obj x.fst
  change 𝟙 z ≫ (𝟙 z ≫ 𝟙 z ≫
    ((mapRightCompSnd β κ e).hom.as.app X).toNatTrans.app
      (((swap α' β).app X).toFunctor.obj x)) ≫ 𝟙 z ≫ (κ.app X).toFunctor.map (𝟙 x.fst) = 𝟙 z
  rw [mapRightCompSnd_hom_as_app_toNatTrans_app, Functor.map_id]
  -- The remaining identity is over the image under `κ` of the second component of the image of `x`
  -- under `swap`, which is `x.fst` by definition.
  change 𝟙 z ≫ (𝟙 z ≫ 𝟙 z ≫ 𝟙 z) ≫ 𝟙 z ≫ 𝟙 z = 𝟙 z
  simp only [Category.comp_id]

/-- The components of the inverse of `mapLeftCompFst` are identities. -/
@[simp]
lemma mapLeftCompFst_inv_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj X) :
    ((mapLeftCompFst β κ e).inv.as.app X).toNatTrans.app x =
      𝟙 ((κ.app X).toFunctor.obj x.fst) := by
  have h := Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app (mapLeftCompFst β κ e) X x
  rw [mapLeftCompFst_hom_as_app_toNatTrans_app] at h
  exact (Category.id_comp _).symm.trans h

/-- The components of `mapLeftCompSnd` are identities. -/
@[simp]
lemma mapLeftCompSnd_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj X) :
    ((mapLeftCompSnd β κ e).hom.as.app X).toNatTrans.app x = 𝟙 x.snd := by
  -- As in `mapLeftCompFst_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply.
  change 𝟙 x.snd ≫ (𝟙 x.snd ≫ 𝟙 x.snd ≫
    ((mapRightCompFst β κ e).hom.as.app X).toNatTrans.app
      (((swap α' β).app X).toFunctor.obj x)) ≫ 𝟙 x.snd = 𝟙 x.snd
  rw [mapRightCompFst_hom_as_app_toNatTrans_app]
  -- The first component of the image of `x` under `swap` is `x.snd` by definition.
  change 𝟙 x.snd ≫ (𝟙 x.snd ≫ 𝟙 x.snd ≫ 𝟙 x.snd) ≫ 𝟙 x.snd = 𝟙 x.snd
  simp only [Category.comp_id]

/-- The components of the inverse of `mapLeftCompSnd` are identities. -/
@[simp]
lemma mapLeftCompSnd_inv_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α' β).obj X) :
    ((mapLeftCompSnd β κ e).inv.as.app X).toNatTrans.app x = 𝟙 x.snd := by
  have h := Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app (mapLeftCompSnd β κ e) X x
  rw [mapLeftCompSnd_hom_as_app_toNatTrans_app] at h
  exact (Category.id_comp _).symm.trans h

instance isEquivalence_mapLeft_app (X : LocallyDiscrete Cᵒᵖ)
    [(κ.app X).toFunctor.IsEquivalence] : ((mapLeft β κ e).app X).toFunctor.IsEquivalence := by
  rw [mapLeft]
  infer_instance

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
  -- components, and those of the whiskerings are given by `a.inv` and `iso z β`. As in
  -- `mapLeftCompFst_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply: after
  -- `leftUnitor_inv_as_app` the target of `(λ_ (z.app X)).inv` is `𝟙 _ ≫ z.app X`, which is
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
    -- As in `mapLeftCompFst_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply. The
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

end
