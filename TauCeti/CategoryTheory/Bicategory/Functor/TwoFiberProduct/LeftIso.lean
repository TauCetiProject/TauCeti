/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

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

* `TauCeti.Stack.twoFiberProduct.mapLeft`: the map induced by an isomorphism of left legs.
* `TauCeti.Stack.twoFiberProduct.exists_nonempty_comp_mapLeft_iso`: moving one section to
  another.
-/

universe u' v' v u

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

public section

namespace TauCeti.Stack.twoFiberProduct

variable {C : Type u} [Category.{v} C]
  {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

section mapLeft

/-- The computation behind `mapLeft_app_obj_iso_hom`, in one fibre. -/
private lemma eq_comp_of_comp_eq_id {D : Type*} [Category* D] {a b c : D} {l : a ⟶ b} {i : b ⟶ c}
    {p : c ⟶ a} (hl : l ≫ i ≫ p = 𝟙 a) {q : a ⟶ c} (hp : p ≫ q = 𝟙 c) {j : c ⟶ b}
    (hi : i ≫ j = 𝟙 b) : l = q ≫ j := by
  have h : l ≫ i = q := by
    simpa [hp] using congrArg (· ≫ q) hl
  rw [← h, Category.assoc, hi, Category.comp_id]

variable {α α' : F ⟶ H} (ε : α ≅ α') (β : G ⟶ H)

-- The body is exposed because the statements of `mapLeft_app_obj_iso_hom` and of the component
-- lemmas below compare morphisms whose sources and targets agree only after unfolding `mapLeft`.
/-- The map of 2-fibre products induced by an isomorphism `ε : α ≅ α'` of left legs. It is the
identity on both factors, and composes the structure isomorphism with the inverse of `ε`
(`mapLeft_app_obj_iso_hom`). It is `mapRight` for the 2-fibre products with interchanged factors. -/
@[expose]
def mapLeft : twoFiberProduct α β ⟶ twoFiberProduct α' β :=
  swap α β ≫ mapRight β (𝟙 F) (ε ≪≫ (λ_ α').symm) ≫ swap β α'

/-- The map `mapLeft ε β` is compatible with the first projections. -/
def mapLeftCompFst : mapLeft ε β ≫ fst α' β ≅ fst α β :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompFst β α') ≪≫
    mapRightCompSnd β (𝟙 F) _ ≪≫ ρ_ _) ≪≫ swapCompSnd α β

/-- The map `mapLeft ε β` is compatible with the second projections. -/
def mapLeftCompSnd : mapLeft ε β ≫ snd α' β ≅ snd α β :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompSnd β α') ≪≫
    mapRightCompFst β (𝟙 F) _) ≪≫ swapCompFst α β

/-- The structure isomorphism of the image of `x` under `mapLeft ε β` is that of `x` composed
with the inverse of `ε`. -/
lemma mapLeft_app_obj_iso_hom (X : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β).obj X) :
    (((mapLeft ε β).app X).toFunctor.obj x).iso.hom =
      (ε.inv.as.app X).toNatTrans.app x.fst ≫ x.iso.hom := by
  -- The comparison 2-cell `μ` of `mapRight` at the image of `x` under the first `swap`.
  let μ := mapRightSquareIso β (𝟙 F) (ε ≪≫ (λ_ α').symm)
  let y := ((swap α β).app X).toFunctor.obj x
  -- By definition, the structure isomorphism of `y` is the inverse of that of `x`, the components
  -- of a composite 2-cell are the composites of the components, and those of `λ_ α'` are
  -- identities.
  have hμ : (μ.hom.as.app X).toNatTrans.app y =
      x.iso.inv ≫ (ε.hom.as.app X).toNatTrans.app x.fst :=
    (mapRightSquareIso_hom_app β (𝟙 F) (ε ≪≫ (λ_ α').symm) X y).trans
      (congrArg (x.iso.inv ≫ ·) (Category.comp_id ((ε.hom.as.app X).toNatTrans.app x.fst)))
  -- The second `swap` inverts the structure isomorphism of the image of `y`, by definition.
  exact (mapRight_app_obj_iso_inv β (𝟙 F) (ε ≪≫ (λ_ α').symm) X y).trans <|
    eq_comp_of_comp_eq_id
      (hμ ▸ Pseudofunctor.StrongTrans.inv_hom_id_as_app_toNatTrans_app μ X y)
      (Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app ε X x.fst) x.iso.inv_hom_id

/-- The components of `mapLeftCompFst` are identities. -/
@[simp]
lemma mapLeftCompFst_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α β).obj X) :
    ((mapLeftCompFst ε β).hom.as.app X).toNatTrans.app x = 𝟙 x.fst := by
  -- `change` evaluates the composite: the associators, the unitor and the comparisons of `swap`
  -- have identity components. The component lemmas do not reach this form. After
  -- `Pseudofunctor.StrongTrans.homCategory_comp_as_app` and `associator_hom_as_app` the factors
  -- are 2-cells such as `(α_ (η.app X) _ _).hom`, whose targets are the 1-morphisms `η.app X ≫ _`
  -- only by definition of the composite `η ≫ _`. So the composite is not type-correct at the
  -- transparency of `simp` and `rw`, and `Cat.Hom₂.comp_app` does not apply to it.
  change 𝟙 x.fst ≫ (𝟙 x.fst ≫ 𝟙 x.fst ≫
    ((mapRightCompSnd β (𝟙 F) (ε ≪≫ (λ_ α').symm)).hom.as.app X).toNatTrans.app
      (((swap α β).app X).toFunctor.obj x) ≫ 𝟙 x.fst) ≫ 𝟙 x.fst = 𝟙 x.fst
  rw [mapRightCompSnd_hom_as_app_toNatTrans_app]
  -- The remaining identity is over the image of `x.fst` under `𝟙 F`, which is `x.fst` by
  -- definition.
  change 𝟙 x.fst ≫ (𝟙 x.fst ≫ 𝟙 x.fst ≫ 𝟙 x.fst ≫ 𝟙 x.fst) ≫ 𝟙 x.fst = 𝟙 x.fst
  simp only [Category.comp_id]

/-- The components of the inverse of `mapLeftCompFst` are identities. -/
@[simp]
lemma mapLeftCompFst_inv_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α β).obj X) :
    ((mapLeftCompFst ε β).inv.as.app X).toNatTrans.app x = 𝟙 x.fst := by
  have h := Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app (mapLeftCompFst ε β) X x
  rw [mapLeftCompFst_hom_as_app_toNatTrans_app] at h
  exact (Category.id_comp _).symm.trans h

/-- The components of `mapLeftCompSnd` are identities. -/
@[simp]
lemma mapLeftCompSnd_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α β).obj X) :
    ((mapLeftCompSnd ε β).hom.as.app X).toNatTrans.app x = 𝟙 x.snd := by
  -- As in `mapLeftCompFst_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply.
  change 𝟙 x.snd ≫ (𝟙 x.snd ≫ 𝟙 x.snd ≫
    ((mapRightCompFst β (𝟙 F) (ε ≪≫ (λ_ α').symm)).hom.as.app X).toNatTrans.app
      (((swap α β).app X).toFunctor.obj x)) ≫ 𝟙 x.snd = 𝟙 x.snd
  rw [mapRightCompFst_hom_as_app_toNatTrans_app]
  -- The first component of the image of `x` under `swap` is `x.snd` by definition.
  change 𝟙 x.snd ≫ (𝟙 x.snd ≫ 𝟙 x.snd ≫ 𝟙 x.snd) ≫ 𝟙 x.snd = 𝟙 x.snd
  simp only [Category.comp_id]

/-- The components of the inverse of `mapLeftCompSnd` are identities. -/
@[simp]
lemma mapLeftCompSnd_inv_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α β).obj X) :
    ((mapLeftCompSnd ε β).inv.as.app X).toNatTrans.app x = 𝟙 x.snd := by
  have h := Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app (mapLeftCompSnd ε β) X x
  rw [mapLeftCompSnd_hom_as_app_toNatTrans_app] at h
  exact (Category.id_comp _).symm.trans h

instance isEquivalence_mapLeft_app (X : LocallyDiscrete Cᵒᵖ) :
    ((mapLeft ε β).app X).toFunctor.IsEquivalence := by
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
    ∃ ε : z₁ ≅ z₂, Nonempty (s₁ ≫ mapLeft ε β ≅ s₂) := by
  let ε : z₁ ≅ z₂ := sectionIso s₁ a₁ ≪≫ whiskerRightIso c β ≪≫ (sectionIso s₂ a₂).symm
  let e₁ : (s₁ ≫ mapLeft ε β) ≫ fst z₂ β ≅ s₂ ≫ fst z₂ β :=
    (α_ _ _ _ ≪≫ whiskerLeftIso s₁ (mapLeftCompFst ε β) ≪≫ a₁) ≪≫ a₂.symm
  let e₂ : (s₁ ≫ mapLeft ε β) ≫ snd z₂ β ≅ s₂ ≫ snd z₂ β :=
    (α_ _ _ _ ≪≫ whiskerLeftIso s₁ (mapLeftCompSnd ε β)) ≪≫ c
  refine ⟨ε, ⟨isoMk z₂ β e₁ e₂ ?_⟩⟩
  refine (Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff _ _ _).mpr fun X k ↦ ?_
  have h₁ : (e₁.hom.as.app X).toNatTrans.app k =
      (a₁.hom.as.app X).toNatTrans.app k ≫ (a₂.inv.as.app X).toNatTrans.app k := by
    -- As in `mapLeftCompFst_hom_as_app_toNatTrans_app`, `Cat.Hom₂.comp_app` does not apply. The
    -- first factor is the component of the associator.
    change (𝟙 ((s₁.app X).toFunctor.obj k).fst ≫
      ((mapLeftCompFst ε β).hom.as.app X).toNatTrans.app ((s₁.app X).toFunctor.obj k) ≫
        (a₁.hom.as.app X).toNatTrans.app k) ≫ (a₂.inv.as.app X).toNatTrans.app k = _
    rw [mapLeftCompFst_hom_as_app_toNatTrans_app]
    exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.id_comp _))
  have h₂ : (e₂.hom.as.app X).toNatTrans.app k = (c.hom.as.app X).toNatTrans.app k := by
    -- As for `h₁`.
    change (𝟙 ((s₁.app X).toFunctor.obj k).snd ≫
      ((mapLeftCompSnd ε β).hom.as.app X).toNatTrans.app ((s₁.app X).toFunctor.obj k)) ≫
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
  -- The structure isomorphism of the image of `s₁ k` is given by `mapLeft_app_obj_iso_hom`.
  exact (congrArg (· ≫ _) ((congrArg (z₂.app X).toFunctor.map h₁).trans
    (Functor.map_comp _ _ _))).trans <| key.trans <| (Category.assoc _ _ _).symm.trans <|
      congrArg₂ (· ≫ ·) (mapLeft_app_obj_iso_hom ε β X ((s₁.app X).toFunctor.obj k)).symm
        (congrArg (β.app X).toFunctor.map h₂.symm)

end Section

end TauCeti.Stack.twoFiberProduct

end
