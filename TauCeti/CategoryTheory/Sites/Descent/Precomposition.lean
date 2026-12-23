/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Sites.Over.Post

/-!
# Restricting a stack along a functor that is an equivalence on slices

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `P : D ⥤ C` a functor. The restriction
of `F` along `P` is the composite `P.op.toPseudofunctor.comp F`, whose fibre over `X` is the fibre
of `F` over `P.obj X`. This file shows that if `F` is a prestack, respectively a stack, for a
topology `J` on `C`, then its restriction along `P` is a prestack, respectively a stack, for a
topology `K` on `D`, provided that `P` preserves covers and that for each `S : D` the functor
`Over.post P : Over S ⥤ Over (P.obj S)` is an equivalence
(`CategoryTheory.Pseudofunctor.isPrestack_comp`, `CategoryTheory.Pseudofunctor.isStack_comp`).

The condition on slices holds for equivalences, for the forgetful functors `Over.forget U` of
slices, and for the functors `Over.map g : Over Y ⥤ Over X` given by a morphism `g : Y ⟶ X`. The
last case is the base change of a stack on a slice: if `F` is a stack for `J.over X`, then its
restriction along `Over.map g` is a stack for `J.over Y`
(`CategoryTheory.Pseudofunctor.isStack_overMap`).

The proof compares descent data. For a family `f i : X i ⟶ S` of morphisms of `D`, a descent datum
for `F` relative to the family `P.map (f i)` restricts to a descent datum for the restriction of
`F` relative to `f` (`CategoryTheory.Pseudofunctor.DescentData.precomp`). The restriction only
remembers the compatibility morphisms over the objects `P.map q : P.obj Z ⟶ P.obj S`. Since every
object of `Over (P.obj S)` is isomorphic to one of this form, uniquely in `Over S`, the other
compatibility morphisms are determined by these, and `precomp` is an equivalence.

The descent data, prestacks and stacks used here are Mathlib's `Pseudofunctor.DescentData`,
`Pseudofunctor.IsPrestack` and `Pseudofunctor.IsStack`, by Joël Riou and Christian Merten.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], for prestacks and stacks.
-/

public section

universe t v' v₂ v₁ u' u₂ u₁

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory LocallyDiscreteOpToCat

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (P : D ⥤ C)

namespace DescentData

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {ι : Type t} {S : D} {X : ι → D}
  (f : ∀ i, X i ⟶ S)

/-- The restriction along `P : D ⥤ C` of descent data for `F` relative to the family `P.map (f i)`,
as descent data for `P.op.toPseudofunctor.comp F` relative to `f`. It keeps the objects; over
`q : Y ⟶ S`, the morphisms of the image are those of the given descent datum over `P.map q`. -/
@[expose, simps]
def precomp : F.DescentData (fun i ↦ P.map (f i)) ⥤
    (P.op.toPseudofunctor.comp F).DescentData f where
  obj A :=
    { obj := A.obj
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        A.hom (P.map q) (P.map f₁) (P.map f₂) (by rw [← hf₁, P.map_comp])
          (by rw [← hf₂, P.map_comp])
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        (pullHom_toPseudofunctor_comp (F := F) _ _ _ _ _ _ _).trans (A.pullHom_hom _ _ _
          (by rw [← hq, P.map_comp]) _ _ (by rw [← hf₁, P.map_comp]) (by rw [← hf₂, P.map_comp])
          _ _ (by rw [← hgf₁, P.map_comp]) (by rw [← hgf₂, P.map_comp]))
      hom_self Y q i g hg := A.hom_self _ _ (by rw [← hg, P.map_comp])
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := A.hom_comp _ _ _ _
        (by rw [← hf₁, P.map_comp]) (by rw [← hf₂, P.map_comp]) (by rw [← hf₃, P.map_comp]) }
  map φ :=
    { hom := φ.hom
      comm _ q _ _ f₁ f₂ hf₁ hf₂ := φ.comm (P.map q) (P.map f₁) (P.map f₂)
        (by rw [← hf₁, P.map_comp]) (by rw [← hf₂, P.map_comp]) }

/-- Pulling back an object of `F` over `P.obj S` along the family `P.map (f i)` and restricting the
descent datum along `P` is pulling it back along `f` for the restriction of `F`. The isomorphism
has identity components. -/
@[expose]
def toDescentDataCompPrecompIso :
    F.toDescentData (fun i ↦ P.map (f i)) ⋙ precomp P F f ≅
      (P.op.toPseudofunctor.comp F).toDescentData f :=
  NatIso.ofComponents (fun M ↦ isoMk (fun _ ↦ Iso.refl _) (fun _ q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      -- The objects of the two descent data agree only after unfolding `precomp` and
      -- `Pseudofunctor.comp`, so `erw` is needed to see the identities `F.map (𝟙 _)`.
      erw [Iso.refl_hom, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      -- Both sides are the composites of the comparisons of `F`, respectively its restriction,
      -- which agree by `comp_mapComp'_eq_mapComp'`.
      have h₁ := comp_mapComp'_eq_mapComp' P.op.toPseudofunctor F (f i₁).op.toLoc f₁.op.toLoc
        q.op.toLoc (by rw [← hf₁]; rfl)
      have h₂ := comp_mapComp'_eq_mapComp' P.op.toPseudofunctor F (f i₂).op.toLoc f₂.op.toLoc
        q.op.toLoc (by rw [← hf₂]; rfl)
      exact congr($(h₁).inv.toNatTrans.app M ≫ $(h₂).hom.toNatTrans.app M)))
    (fun _ ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphism `toDescentDataCompPrecompIso` has identity components. -/
@[simp]
lemma toDescentDataCompPrecompIso_hom_app_hom (M : F.obj (.mk (op (P.obj S)))) (i : ι) :
    ((toDescentDataCompPrecompIso P F f).hom.app M).hom i =
      𝟙 ((F.map (P.map (f i)).op.toLoc).toFunctor.obj M) :=
  rfl

/-- The inverse of the isomorphism `toDescentDataCompPrecompIso` has identity components. -/
@[simp]
lemma toDescentDataCompPrecompIso_inv_app_hom (M : F.obj (.mk (op (P.obj S)))) (i : ι) :
    ((toDescentDataCompPrecompIso P F f).inv.app M).hom i =
      𝟙 ((F.map (P.map (f i)).op.toLoc).toFunctor.obj M) :=
  rfl

/-! ### Lifting morphisms along `P` -/

section Lift

variable {P} [(Over.post (X := S) P).IsEquivalence]

/-- Every morphism to `P.obj S` is, up to an isomorphism of its source, the image of a morphism
to `S`. -/
private lemma exists_iso_comp_eq_map {Y : C} (q : Y ⟶ P.obj S) :
    ∃ (Z : D) (z : Z ⟶ S) (e : P.obj Z ≅ Y), e.hom ≫ q = P.map z :=
  let e := (Over.post (X := S) P).objObjPreimageIso (Over.mk q)
  ⟨_, _, (Over.forget _).mapIso e, Over.w e.hom⟩

/-- A morphism `P.obj Z ⟶ P.obj Z'` over `P.obj S` is the image of a morphism `Z ⟶ Z'` over `S`. -/
private lemma exists_map_eq {Z Z' : D} (z : Z ⟶ S) (z' : Z' ⟶ S) (u : P.obj Z ⟶ P.obj Z')
    (hu : u ≫ P.map z' = P.map z) : ∃ v : Z ⟶ Z', v ≫ z' = z ∧ P.map v = u := by
  obtain ⟨w, hw⟩ := (Over.post (X := S) P).map_surjective
    (Over.homMk u hu : (Over.post P).obj (Over.mk z) ⟶ (Over.post P).obj (Over.mk z'))
  exact ⟨w.left, Over.w w, congrArg CommaMorphism.left hw⟩

/-- Two morphisms `Z ⟶ Z'` over `S` with the same image under `P` are equal. -/
private lemma eq_of_map_eq {Z Z' : D} (z' : Z' ⟶ S) {v w : Z ⟶ Z'} (h : v ≫ z' = w ≫ z')
    (h' : P.map v = P.map w) : v = w :=
  congrArg CommaMorphism.left ((Over.post (X := S) P).map_injective
    (a₁ := (Over.homMk v h : Over.mk (w ≫ z') ⟶ Over.mk z')) (a₂ := Over.homMk w rfl)
    (by ext; exact h'))

/-- Over `q : Y ⟶ P.obj S`, two morphisms `f₁ : Y ⟶ P.obj (X i₁)` and `f₂ : Y ⟶ P.obj (X i₂)`
over `P.obj S` are, up to an isomorphism of `Y`, the images of morphisms of `D` over `S`. -/
private lemma exists_lift {f : ∀ i, X i ⟶ S} {Y : C} (q : Y ⟶ P.obj S) :
    ∃ (Z : D) (z : Z ⟶ S) (g : Y ⟶ P.obj Z), g ≫ P.map z = q ∧
      ∀ ⦃i : ι⦄ (f₁ : Y ⟶ P.obj (X i)), f₁ ≫ P.map (f i) = q →
        ∃ v : Z ⟶ X i, v ≫ f i = z ∧ g ≫ P.map v = f₁ := by
  obtain ⟨Z, z, e, hz⟩ := exists_iso_comp_eq_map q
  refine ⟨Z, z, e.inv, by rw [← hz, e.inv_hom_id_assoc], fun i f₁ hf₁ ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := exists_map_eq z (f i) (e.hom ≫ f₁) (by rw [Category.assoc, hf₁, hz])
  exact ⟨v, hv, by rw [hv', e.inv_hom_id_assoc]⟩

end Lift

/-! ### Extending a descent datum from the image of `P` -/

section Extend

variable {P F f} (E : (P.op.toPseudofunctor.comp F).DescentData f)

/-- The objects of a descent datum for the restriction of `F`, as objects of the fibres of `F`. -/
private abbrev extendObj (i : ι) : F.obj (.mk (op (P.obj (X i)))) :=
  E.obj i

/-- The compatibility morphisms of a descent datum for the restriction of `F`, as morphisms in the
fibres of `F`. -/
private abbrev mapHom {Z : D} (z : Z ⟶ S) {i₁ i₂ : ι} (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂)
    (h₁ : v₁ ≫ f i₁ = z) (h₂ : v₂ ≫ f i₂ = z) :
    (F.map (P.map v₁).op.toLoc).toFunctor.obj (extendObj E i₁) ⟶
      (F.map (P.map v₂).op.toLoc).toFunctor.obj (extendObj E i₂) :=
  E.hom z v₁ v₂ h₁ h₂

private lemma pullHom_mapHom {Z Z' : D} (w : Z ⟶ Z') {z : Z ⟶ S} {z' : Z' ⟶ S} (hw : w ≫ z' = z)
    {i₁ i₂ : ι} (v₁' : Z' ⟶ X i₁) (v₂' : Z' ⟶ X i₂) (h₁' : v₁' ≫ f i₁ = z')
    (h₂' : v₂' ≫ f i₂ = z') (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂) (h₁ : w ≫ v₁' = v₁)
    (h₂ : w ≫ v₂' = v₂) :
    pullHom (mapHom E z' v₁' v₂' h₁' h₂') (P.map w) (P.map v₁) (P.map v₂)
        (by rw [← h₁, P.map_comp]) (by rw [← h₂, P.map_comp]) =
      mapHom E z v₁ v₂ (by rw [← h₁, Category.assoc, h₁', hw])
        (by rw [← h₂, Category.assoc, h₂', hw]) :=
  (pullHom_toPseudofunctor_comp (F := F) P (E.hom z' v₁' v₂' h₁' h₂') w v₁ v₂ h₁ h₂).symm.trans
    (E.pullHom_hom w z' z hw v₁' v₂' h₁' h₂' v₁ v₂ h₁ h₂)

variable [(Over.post (X := S) P).IsEquivalence]

/-- Over `q : Y ⟶ P.obj S`, the pullback along `g : Y ⟶ P.obj Z` of the compatibility morphism of
`E` over `Z` does not depend on the choice of `Z` and `g`. -/
private lemma exists_pullHom_mapHom_eq {Y : C} (q : Y ⟶ P.obj S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ P.obj (X i₁)) (f₂ : Y ⟶ P.obj (X i₂)) (hf₁ : f₁ ≫ P.map (f i₁) = q)
    (hf₂ : f₂ ≫ P.map (f i₂) = q) :
    ∃ h : (F.map f₁.op.toLoc).toFunctor.obj (extendObj E i₁) ⟶
        (F.map f₂.op.toLoc).toFunctor.obj (extendObj E i₂),
      ∀ ⦃Z : D⦄ (z : Z ⟶ S) (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂) (h₁ : v₁ ≫ f i₁ = z)
        (h₂ : v₂ ≫ f i₂ = z) (g : Y ⟶ P.obj Z) (hg₁ : g ≫ P.map v₁ = f₁)
        (hg₂ : g ≫ P.map v₂ = f₂), h = pullHom (mapHom E z v₁ v₂ h₁ h₂) g f₁ f₂ hg₁ hg₂ := by
  obtain ⟨Z₀, z₀, e, hz₀⟩ := exists_iso_comp_eq_map q
  obtain ⟨w₁, hw₁, hw₁'⟩ := exists_map_eq z₀ (f i₁) (e.hom ≫ f₁) (by rw [Category.assoc, hf₁, hz₀])
  obtain ⟨w₂, hw₂, hw₂'⟩ := exists_map_eq z₀ (f i₂) (e.hom ≫ f₂) (by rw [Category.assoc, hf₂, hz₀])
  refine ⟨pullHom (mapHom E z₀ w₁ w₂ hw₁ hw₂) e.inv f₁ f₂ (by rw [hw₁', e.inv_hom_id_assoc])
    (by rw [hw₂', e.inv_hom_id_assoc]), fun Z z v₁ v₂ h₁ h₂ g hg₁ hg₂ ↦ ?_⟩
  -- `e.hom ≫ g` is the image of a morphism `w : Z₀ ⟶ Z` over `S`.
  obtain ⟨w, hw, hw'⟩ := exists_map_eq z₀ z (e.hom ≫ g) (by
    rw [← h₁, P.map_comp, Category.assoc, reassoc_of% hg₁, hf₁, hz₀])
  obtain rfl : g = e.inv ≫ P.map w := by rw [hw', e.inv_hom_id_assoc]
  rw [← pullHom_mapHom E w hw v₁ v₂ h₁ h₂ w₁ w₂
    (eq_of_map_eq (f i₁) (by rw [Category.assoc, h₁, hw, hw₁]) (by
      rw [P.map_comp, hw₁', ← hg₁, Category.assoc, e.hom_inv_id_assoc]))
    (eq_of_map_eq (f i₂) (by rw [Category.assoc, h₂, hw, hw₂]) (by
      rw [P.map_comp, hw₂', ← hg₂, Category.assoc, e.hom_inv_id_assoc])), pullHom_pullHom]

/-- The compatibility morphisms of the extension of `E` to a descent datum for `F`. -/
private noncomputable def extendHom {Y : C} (q : Y ⟶ P.obj S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ P.obj (X i₁)) (f₂ : Y ⟶ P.obj (X i₂)) (hf₁ : f₁ ≫ P.map (f i₁) = q)
    (hf₂ : f₂ ≫ P.map (f i₂) = q) :
    (F.map f₁.op.toLoc).toFunctor.obj (extendObj E i₁) ⟶
      (F.map f₂.op.toLoc).toFunctor.obj (extendObj E i₂) :=
  (exists_pullHom_mapHom_eq E q f₁ f₂ hf₁ hf₂).choose

private lemma extendHom_eq {Y : C} (q : Y ⟶ P.obj S) {i₁ i₂ : ι} (f₁ : Y ⟶ P.obj (X i₁))
    (f₂ : Y ⟶ P.obj (X i₂)) (hf₁ : f₁ ≫ P.map (f i₁) = q) (hf₂ : f₂ ≫ P.map (f i₂) = q)
    {Z : D} (z : Z ⟶ S) (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂) (h₁ : v₁ ≫ f i₁ = z)
    (h₂ : v₂ ≫ f i₂ = z) (g : Y ⟶ P.obj Z) (hg₁ : g ≫ P.map v₁ = f₁) (hg₂ : g ≫ P.map v₂ = f₂) :
    extendHom E q f₁ f₂ hf₁ hf₂ = pullHom (mapHom E z v₁ v₂ h₁ h₂) g f₁ f₂ hg₁ hg₂ :=
  (exists_pullHom_mapHom_eq E q f₁ f₂ hf₁ hf₂).choose_spec z v₁ v₂ h₁ h₂ g hg₁ hg₂

private lemma extendHom_map {Z : D} (z : Z ⟶ S) {i₁ i₂ : ι} (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂)
    (h₁ : v₁ ≫ f i₁ = z) (h₂ : v₂ ≫ f i₂ = z) :
    extendHom E (P.map z) (P.map v₁) (P.map v₂) (by rw [← h₁, P.map_comp])
      (by rw [← h₂, P.map_comp]) = mapHom E z v₁ v₂ h₁ h₂ := by
  rw [extendHom_eq E _ _ _ _ _ z v₁ v₂ h₁ h₂ (𝟙 _) (Category.id_comp _) (Category.id_comp _),
    pullHom_id]

/-- The extension of a descent datum for the restriction of `F` along `P` to a descent datum
for `F`. -/
private noncomputable def extend : F.DescentData (fun i ↦ P.map (f i)) where
  obj := extendObj E
  hom _ q _ _ f₁ f₂ hf₁ hf₂ := extendHom E q f₁ f₂ hf₁ hf₂
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    obtain ⟨Z, z, u, -, hu⟩ := exists_lift (f := f) q
    obtain ⟨v₁, h₁, hv₁⟩ := hu f₁ hf₁
    obtain ⟨v₂, h₂, hv₂⟩ := hu f₂ hf₂
    rw [extendHom_eq E q f₁ f₂ hf₁ hf₂ z v₁ v₂ h₁ h₂ u hv₁ hv₂, pullHom_pullHom]
    exact (extendHom_eq E q' gf₁ gf₂ _ _ z v₁ v₂ h₁ h₂ (g ≫ u) (by rw [Category.assoc, hv₁, hgf₁])
      (by rw [Category.assoc, hv₂, hgf₂])).symm
  hom_self Y q i g hg := by
    obtain ⟨Z, z, u, -, hu⟩ := exists_lift (f := f) q
    obtain ⟨v, h, hv⟩ := hu g hg
    rw [extendHom_eq E q g g hg hg z v v h h u hv hv,
      show mapHom E z v v h h = 𝟙 _ from E.hom_self z v h, pullHom_id_self]
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    obtain ⟨Z, z, u, -, hu⟩ := exists_lift (f := f) q
    obtain ⟨v₁, h₁, hv₁⟩ := hu f₁ hf₁
    obtain ⟨v₂, h₂, hv₂⟩ := hu f₂ hf₂
    obtain ⟨v₃, h₃, hv₃⟩ := hu f₃ hf₃
    rw [extendHom_eq E q f₁ f₂ hf₁ hf₂ z v₁ v₂ h₁ h₂ u hv₁ hv₂,
      extendHom_eq E q f₂ f₃ hf₂ hf₃ z v₂ v₃ h₂ h₃ u hv₂ hv₃,
      extendHom_eq E q f₁ f₃ hf₁ hf₃ z v₁ v₃ h₁ h₃ u hv₁ hv₃, ← pullHom_comp]
    exact congrArg (pullHom · u f₁ f₃ hv₁ hv₃) (E.hom_comp z v₁ v₂ v₃ h₁ h₂ h₃)

/-- The extension of `E` restricts to `E`. -/
private noncomputable def precompExtendIso : (precomp P F f).obj (extend E) ≅ E :=
  isoMk (fun _ ↦ Iso.refl _) (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ by
    -- The objects of the two descent data agree only after unfolding `precomp` and `extend`.
    erw [Iso.refl_hom, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
    exact (extendHom_map E q f₁ f₂ hf₁ hf₂).symm)

end Extend

instance faithful_precomp : (precomp P F f).Faithful where
  map_injective h := hom_ext fun i ↦ congr(DescentData.Hom.hom $h i)

variable [(Over.post (X := S) P).IsEquivalence]

variable {P F f} in
/-- A family of morphisms between the objects of two descent data for `F` is compatible with the
gluing morphisms if it is so over the objects in the image of `P`. -/
private lemma comm_of_forall_map {A B : F.DescentData (fun i ↦ P.map (f i))}
    (ψ : ∀ i, A.obj i ⟶ B.obj i)
    (hψ : ∀ ⦃Z : D⦄ ⦃i₁ i₂ : ι⦄ (z : Z ⟶ S) (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂)
      (h₁ : P.map v₁ ≫ P.map (f i₁) = P.map z) (h₂ : P.map v₂ ≫ P.map (f i₂) = P.map z),
      v₁ ≫ f i₁ = z → v₂ ≫ f i₂ = z →
        (F.map (P.map v₁).op.toLoc).toFunctor.map (ψ i₁) ≫
            B.hom (P.map z) (P.map v₁) (P.map v₂) h₁ h₂ =
          A.hom (P.map z) (P.map v₁) (P.map v₂) h₁ h₂ ≫
            (F.map (P.map v₂).op.toLoc).toFunctor.map (ψ i₂))
    {Y : C} (q : Y ⟶ P.obj S) {i₁ i₂ : ι} (f₁ : Y ⟶ P.obj (X i₁)) (f₂ : Y ⟶ P.obj (X i₂))
    (hf₁ : f₁ ≫ P.map (f i₁) = q) (hf₂ : f₂ ≫ P.map (f i₂) = q) :
    (F.map f₁.op.toLoc).toFunctor.map (ψ i₁) ≫ B.hom q f₁ f₂ hf₁ hf₂ =
      A.hom q f₁ f₂ hf₁ hf₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (ψ i₂) := by
  obtain ⟨Z, z, u, hz, hu⟩ := exists_lift (f := f) q
  obtain ⟨v₁, h₁, hv₁⟩ := hu f₁ hf₁
  obtain ⟨v₂, h₂, hv₂⟩ := hu f₂ hf₂
  have h₁' : P.map v₁ ≫ P.map (f i₁) = P.map z := by rw [← h₁, P.map_comp]
  have h₂' : P.map v₂ ≫ P.map (f i₂) = P.map z := by rw [← h₂, P.map_comp]
  -- Pull back the compatibility over `P.map z` along `u`.
  rw [← pullHom_map _ (P.map v₁) u f₁ hv₁, ← pullHom_map _ (P.map v₂) u f₂ hv₂,
    ← A.pullHom_hom u (P.map z) q hz _ _ h₁' h₂' f₁ f₂ hv₁ hv₂,
    ← B.pullHom_hom u (P.map z) q hz _ _ h₁' h₂' f₁ f₂ hv₁ hv₂, ← pullHom_comp,
    hψ z v₁ v₂ h₁' h₂' h₁ h₂, pullHom_comp]

instance full_precomp : (precomp P F f).Full where
  map_surjective φ := ⟨{
    hom := φ.hom
    comm := fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ comm_of_forall_map φ.hom
      (fun _ _ _ z v₁ v₂ _ _ h₁ h₂ ↦ φ.comm z v₁ v₂ h₁ h₂) q f₁ f₂ hf₁ hf₂ }, rfl⟩

instance essSurj_precomp : (precomp P F f).EssSurj where
  mem_essImage E := ⟨extend E, ⟨precompExtendIso E⟩⟩

/-- **Descent data relative to the image of a family under `P`.** If `Over.post P` is an equivalence
from `Over S` to `Over (P.obj S)`, descent data for `F` relative to the family `P.map (f i)` are
equivalent to descent data for the restriction of `F` along `P` relative to `f`. -/
instance isEquivalence_precomp : (precomp P F f).IsEquivalence where

end DescentData

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {J : GrothendieckTopology C}
  {K : GrothendieckTopology D}

variable {P} in
/-- The image under a cover-preserving functor of a covering sieve generates a covering sieve. -/
private lemma ofArrows_map_arrows_mem (hP : CoverPreserving K J P) {S : D} {R : Sieve S}
    (hR : R ∈ K S) :
    Sieve.ofArrows _ (fun g : R.arrows.category ↦ P.map g.obj.hom) ∈ J (P.obj S) := by
  rw [← Sieve.functorPushforward_ofArrows, Sieve.ofArrows_category]
  exact hP.cover_preserve hR

variable {P} [∀ S : D, (Over.post (X := S) P).IsEquivalence]

/-- **Restriction of prestacks.** If `P : D ⥤ C` preserves covers and is an equivalence on slices,
the restriction along `P` of a prestack is a prestack. -/
theorem isPrestack_comp (hP : CoverPreserving K J P) [F.IsPrestack J] :
    (P.op.toPseudofunctor.comp F).IsPrestack K :=
  .of_isPrestackFor fun _ R hR ↦ by
    rw [isPrestackFor_iff]
    exact ⟨((F.fullyFaithfulToDescentData _ (ofArrows_map_arrows_mem hP hR)).comp
      (.ofFullyFaithful (DescentData.precomp P F _))).ofIso
        (DescentData.toDescentDataCompPrecompIso P F _)⟩

/-- **Restriction of stacks.** If `P : D ⥤ C` preserves covers and is an equivalence on slices, the
restriction along `P` of a stack is a stack. -/
theorem isStack_comp (hP : CoverPreserving K J P) [F.IsStack J] :
    (P.op.toPseudofunctor.comp F).IsStack K where
  toIsPrestack := isPrestack_comp F hP
  essSurj_of_sieve R hR :=
    have := F.isEquivalence_toDescentData _ (ofArrows_map_arrows_mem hP hR)
    have h := Functor.isEquivalence_trans (F.toDescentData _)
      (DescentData.precomp P F (fun g : R.arrows.category ↦ g.obj.hom))
    -- The fibres of `F` over `P.obj S` and of its restriction over `S` agree by definition only,
    -- so the instance is supplied by hand.
    @Functor.essSurj_of_iso _ _ _ _ _ _ h.essSurj (DescentData.toDescentDataCompPrecompIso P F _)

section Slice

variable {X Y : C} (g : Y ⟶ X) (G : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- **Base change of prestacks on slices.** For a morphism `g : Y ⟶ X`, the restriction along
`Over.map g` of a prestack on `Over X` is a prestack on `Over Y`. -/
instance isPrestack_overMap [G.IsPrestack (J.over X)] :
    ((Over.map g).op.toPseudofunctor.comp G).IsPrestack (J.over Y) :=
  isPrestack_comp G (J.over_map_coverPreserving g)

/-- **Base change of stacks on slices.** For a morphism `g : Y ⟶ X`, the restriction along
`Over.map g` of a stack on `Over X` is a stack on `Over Y`. -/
instance isStack_overMap [G.IsStack (J.over X)] :
    ((Over.map g).op.toPseudofunctor.comp G).IsStack (J.over Y) :=
  isStack_comp G (J.over_map_coverPreserving g)

end Slice

end CategoryTheory.Pseudofunctor
