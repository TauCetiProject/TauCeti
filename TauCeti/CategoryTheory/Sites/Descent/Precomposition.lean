/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.CoverPreserving
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Comma.Over.Post

/-!
# Restricting a stack along a functor that is flat on slices

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `P : D ⥤ C` a functor. The restriction
of `F` along `P` is the composite `P.op.toPseudofunctor.comp F`, whose fibre over `X` is the fibre
of `F` over `P.obj X`. Suppose that `P` preserves covers, for a topology `K` on `D` and a topology
`J` on `C`. This file shows the following.

* If `F` is a prestack for `J` and for each `S : D` the functor
  `Over.post P : Over S ⥤ Over (P.obj S)` is essentially surjective and full, then the restriction
  of `F` along `P` is a prestack for `K` (`CategoryTheory.Pseudofunctor.isPrestack_comp`).
* If `F` is a prestack, respectively a stack, for `J` and each of these functors is representably
  flat, then the restriction of `F` along `P` is a prestack, respectively a stack, for `K`
  (`CategoryTheory.Pseudofunctor.isPrestack_comp_of_flat_post`,
  `CategoryTheory.Pseudofunctor.isStack_comp`).

The functors `Over.post P` are representably flat when `D` has pullbacks and `P` preserves them
(`CategoryTheory.Over.representablyFlat_post`). For instance, a stack restricts to a stack along a
base change functor.

They are also representably flat when they are equivalences. This is the case when `P` is an
equivalence, by Mathlib's instances for `Over.post`, for the forgetful functors `Over.forget U` of
slices, and for the functors `Over.map g : Over Y ⥤ Over X` given by a morphism `g : Y ⟶ X`. The
last two cases are the instances `CategoryTheory.Over.isEquivalence_post_forget` and
`CategoryTheory.Over.isEquivalence_post_map` of `TauCeti.CategoryTheory.Comma.Over.IteratedSlice`,
and the results for these two functors are `isPrestack_over`, `isStack_over`, `isPrestack_overMap`
and `isStack_overMap` in `TauCeti.CategoryTheory.Sites.Descent.Over`. The last one is the base
change of a stack on a slice: if `F` is a stack for `J.over X`, then its restriction along
`Over.map g` is a stack for `J.over Y`.

The proof compares descent data. For a family `f i : X i ⟶ S` of morphisms of `D`, a descent datum
for `F` relative to the family `P.map (f i)` restricts to a descent datum for the restriction of
`F` relative to `f` (`CategoryTheory.Pseudofunctor.DescentData.precomp`). The restriction only
remembers the compatibility morphisms over the objects `P.map q : P.obj Z ⟶ P.obj S`. If
`Over.post P` is representably flat on the slice over `S`, or essentially surjective and full, the
other compatibility morphisms are pullbacks of these, and `precomp` is fully faithful. If
`Over.post P` is representably flat, these pullbacks do not depend on choices, because any two
of them become equal after a common refinement in `D`, and `precomp` is an equivalence.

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
        q.op.toLoc (by rw [← hf₁, op_comp, Quiver.Hom.comp_toLoc])
      have h₂ := comp_mapComp'_eq_mapComp' P.op.toPseudofunctor F (f i₂).op.toLoc f₂.op.toLoc
        q.op.toLoc (by rw [← hf₂, op_comp, Quiver.Hom.comp_toLoc])
      exact congr($(h₁).inv.toNatTrans.app M ≫ $(h₂).hom.toNatTrans.app M)))
    (fun _ ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphism `toDescentDataCompPrecompIso` has identity components. -/
@[simp]
lemma toDescentDataCompPrecompIso_hom_app_hom (M : F.obj (.mk (op (P.obj S)))) (i : ι) :
    ((toDescentDataCompPrecompIso P F f).hom.app M).hom i =
      𝟙 ((F.map (P.map (f i)).op.toLoc).toFunctor.obj M) :=
  (rfl)

/-- The inverse of the isomorphism `toDescentDataCompPrecompIso` has identity components. -/
@[simp]
lemma toDescentDataCompPrecompIso_inv_app_hom (M : F.obj (.mk (op (P.obj S)))) (i : ι) :
    ((toDescentDataCompPrecompIso P F f).inv.app M).hom i =
      𝟙 ((F.map (P.map (f i)).op.toLoc).toFunctor.obj M) :=
  (rfl)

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

private lemma mapHom_self {Z : D} (z : Z ⟶ S) {i : ι} (v : Z ⟶ X i) (h : v ≫ f i = z) :
    mapHom E z v v h h = 𝟙 _ :=
  -- `mapHom E` is `E.hom`, read in the fibres of `F`, which are those of its restriction by
  -- definition.
  E.hom_self z v h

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

/-- Pulling back the compatibility morphism of `E` over `Z'` along `g = k ≫ P.map w` is pulling back
the one over `Z` along `k`. -/
private lemma pullHom_mapHom_eq {Y : C} {i₁ i₂ : ι} {f₁ : Y ⟶ P.obj (X i₁)}
    {f₂ : Y ⟶ P.obj (X i₂)} {Z Z' : D} (w : Z ⟶ Z') (k : Y ⟶ P.obj Z) {g : Y ⟶ P.obj Z'}
    (hg : k ≫ P.map w = g) {z : Z ⟶ S} {z' : Z' ⟶ S} (hw : w ≫ z' = z) (v₁' : Z' ⟶ X i₁)
    (v₂' : Z' ⟶ X i₂) (h₁' : v₁' ≫ f i₁ = z') (h₂' : v₂' ≫ f i₂ = z') (hg₁ : g ≫ P.map v₁' = f₁)
    (hg₂ : g ≫ P.map v₂' = f₂) (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂) (h₁ : w ≫ v₁' = v₁)
    (h₂ : w ≫ v₂' = v₂) :
    pullHom (mapHom E z' v₁' v₂' h₁' h₂') g f₁ f₂ hg₁ hg₂ =
      pullHom (mapHom E z v₁ v₂ (by rw [← h₁, Category.assoc, h₁', hw])
        (by rw [← h₂, Category.assoc, h₂', hw])) k f₁ f₂
        (by rw [← h₁, P.map_comp, reassoc_of% hg, hg₁])
        (by rw [← h₂, P.map_comp, reassoc_of% hg, hg₂]) := by
  subst hg
  rw [← pullHom_mapHom E w hw v₁' v₂' h₁' h₂' v₁ v₂ h₁ h₂, pullHom_pullHom]

variable [RepresentablyFlat (Over.post (X := S) P)]

omit E in
variable (P f) in
/-- Three factorizations of `q : Y ⟶ P.obj S` through the images of members of the family `f` lift
to factorizations of a single morphism to `S`. -/
private lemma exists_lift {Y : C} {q : Y ⟶ P.obj S} {i₁ i₂ i₃ : ι} (f₁ : Y ⟶ P.obj (X i₁))
    (f₂ : Y ⟶ P.obj (X i₂)) (f₃ : Y ⟶ P.obj (X i₃)) (hf₁ : f₁ ≫ P.map (f i₁) = q)
    (hf₂ : f₂ ≫ P.map (f i₂) = q) (hf₃ : f₃ ≫ P.map (f i₃) = q) :
    ∃ (Z : D) (z : Z ⟶ S) (g : Y ⟶ P.obj Z) (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂) (v₃ : Z ⟶ X i₃),
      g ≫ P.map z = q ∧ (v₁ ≫ f i₁ = z ∧ g ≫ P.map v₁ = f₁) ∧
        (v₂ ≫ f i₂ = z ∧ g ≫ P.map v₂ = f₂) ∧ v₃ ≫ f i₃ = z ∧ g ≫ P.map v₃ = f₃ := by
  let a : Fin 3 → Σ i, Y ⟶ P.obj (X i) := ![⟨i₁, f₁⟩, ⟨i₂, f₂⟩, ⟨i₃, f₃⟩]
  obtain ⟨Z, z, g, hg, h⟩ := Over.exists_lift_factorizations_of_flat_post q
    (fun k ↦ f (a k).1) (fun k ↦ (a k).2) (by simp [Fin.forall_fin_succ, a, hf₁, hf₂, hf₃])
  obtain ⟨v₁, h₁⟩ := h 0
  obtain ⟨v₂, h₂⟩ := h 1
  obtain ⟨v₃, h₃⟩ := h 2
  exact ⟨Z, z, g, v₁, v₂, v₃, hg, h₁, h₂, h₃⟩

/-- The pullback along `g : Y ⟶ P.obj Z` of the compatibility morphism of `E` over `Z` only depends
on the morphisms `f₁` and `f₂` to the images of the members of the family. -/
private lemma pullHom_mapHom_congr {Y : C} {i₁ i₂ : ι} (f₁ : Y ⟶ P.obj (X i₁))
    (f₂ : Y ⟶ P.obj (X i₂)) {Z Z' : D} (z : Z ⟶ S) (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂)
    (h₁ : v₁ ≫ f i₁ = z) (h₂ : v₂ ≫ f i₂ = z) (g : Y ⟶ P.obj Z) (hg₁ : g ≫ P.map v₁ = f₁)
    (hg₂ : g ≫ P.map v₂ = f₂) (z' : Z' ⟶ S) (v₁' : Z' ⟶ X i₁) (v₂' : Z' ⟶ X i₂)
    (h₁' : v₁' ≫ f i₁ = z') (h₂' : v₂' ≫ f i₂ = z') (g' : Y ⟶ P.obj Z')
    (hg₁' : g' ≫ P.map v₁' = f₁) (hg₂' : g' ≫ P.map v₂' = f₂) :
    pullHom (mapHom E z v₁ v₂ h₁ h₂) g f₁ f₂ hg₁ hg₂ =
      pullHom (mapHom E z' v₁' v₂' h₁' h₂') g' f₁ f₂ hg₁' hg₂' := by
  -- Refine `Z` and `Z'` by a common `W`, over which the morphisms to `X i₁` and to `X i₂` agree.
  obtain ⟨W, w, k, -, h⟩ := Over.exists_lift_factorizations_of_flat_post (g ≫ P.map z)
    (κ := Bool) (Z' := fun b ↦ cond b Z Z') (fun b ↦ match b with | true => z | false => z')
    (fun b ↦ match b with | true => g | false => g') (by
      rintro (_ | _)
      · rw [← h₁, ← h₁', P.map_comp, P.map_comp, reassoc_of% hg₁, reassoc_of% hg₁']
      · rfl)
  obtain ⟨a, ha, rfl⟩ := h true
  obtain ⟨a', ha', rfl⟩ := h false
  dsimp only at a a' ha ha' hg₁ hg₂ hg₁' hg₂'
  obtain ⟨W₁, e₁, k₁, rfl, he₁⟩ := Over.exists_comp_eq_comp_of_flat_post (f i₁)
    (v := a ≫ v₁) (w := a' ≫ v₁') (by simp [h₁, h₁', ha, ha']) k (by
      simpa using hg₁.trans hg₁'.symm)
  obtain ⟨W₂, e₂, k₂, rfl, he₂⟩ := Over.exists_comp_eq_comp_of_flat_post (f i₂)
    (v := e₁ ≫ a ≫ v₂) (w := e₁ ≫ a' ≫ v₂') (by simp [h₂, h₂', ha, ha']) k₁ (by
      simpa using hg₂.trans hg₂'.symm)
  rw [pullHom_mapHom_eq E (z := e₂ ≫ e₁ ≫ w) (e₂ ≫ e₁ ≫ a) k₂ (by simp) (by simp [ha]) v₁ v₂ h₁ h₂
      _ _ _ _ rfl rfl,
    pullHom_mapHom_eq E (z := e₂ ≫ e₁ ≫ w) (e₂ ≫ e₁ ≫ a') k₂ (by simp) (by simp [ha']) v₁' v₂' h₁'
      h₂' _ _ ((e₂ ≫ e₁ ≫ a) ≫ v₁) ((e₂ ≫ e₁ ≫ a) ≫ v₂) (by simp [he₁]) (by simp [he₂])]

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
  obtain ⟨Z₀, z₀, g₀, w₁, w₂, -, -, ⟨h₁, hg₁⟩, ⟨h₂, hg₂⟩, -⟩ :=
    exists_lift P f f₁ f₂ f₂ hf₁ hf₂ hf₂
  exact ⟨pullHom (mapHom E z₀ w₁ w₂ h₁ h₂) g₀ f₁ f₂ hg₁ hg₂, fun _ z v₁ v₂ h₁' h₂' g hg₁' hg₂' ↦
    pullHom_mapHom_congr E f₁ f₂ z₀ w₁ w₂ h₁ h₂ g₀ hg₁ hg₂ z v₁ v₂ h₁' h₂' g hg₁' hg₂'⟩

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
    obtain ⟨Z, z, u, v₁, v₂, -, -, ⟨h₁, hv₁⟩, ⟨h₂, hv₂⟩, -⟩ :=
      exists_lift P f f₁ f₂ f₂ hf₁ hf₂ hf₂
    rw [extendHom_eq E q f₁ f₂ hf₁ hf₂ z v₁ v₂ h₁ h₂ u hv₁ hv₂, pullHom_pullHom]
    exact (extendHom_eq E q' gf₁ gf₂ _ _ z v₁ v₂ h₁ h₂ (g ≫ u) (by rw [Category.assoc, hv₁, hgf₁])
      (by rw [Category.assoc, hv₂, hgf₂])).symm
  hom_self Y q i g hg := by
    obtain ⟨Z, z, u, v, -, -, -, ⟨h, hv⟩, -⟩ := exists_lift P f g g g hg hg hg
    rw [extendHom_eq E q g g hg hg z v v h h u hv hv,
      mapHom_self, pullHom_id_self]
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    obtain ⟨Z, z, u, v₁, v₂, v₃, -, ⟨h₁, hv₁⟩, ⟨h₂, hv₂⟩, h₃, hv₃⟩ :=
      exists_lift P f f₁ f₂ f₃ hf₁ hf₂ hf₃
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

section Full

variable {P F f} in
/-- A family of morphisms between the objects of two descent data for `F` is compatible with the
gluing morphisms over `f₁` and `f₂` if these lift along `P` to morphisms over `S`, and the family is
compatible with the gluing morphisms over the objects in the image of `P`. -/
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
    (hf₁ : f₁ ≫ P.map (f i₁) = q) (hf₂ : f₂ ≫ P.map (f i₂) = q)
    (hlift : ∃ (Z : D) (z : Z ⟶ S) (u : Y ⟶ P.obj Z) (v₁ : Z ⟶ X i₁) (v₂ : Z ⟶ X i₂),
      u ≫ P.map z = q ∧ (v₁ ≫ f i₁ = z ∧ u ≫ P.map v₁ = f₁) ∧
        v₂ ≫ f i₂ = z ∧ u ≫ P.map v₂ = f₂) :
    (F.map f₁.op.toLoc).toFunctor.map (ψ i₁) ≫ B.hom q f₁ f₂ hf₁ hf₂ =
      A.hom q f₁ f₂ hf₁ hf₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (ψ i₂) := by
  obtain ⟨Z, z, u, v₁, v₂, hz, ⟨h₁, hv₁⟩, h₂, hv₂⟩ := hlift
  have h₁' : P.map v₁ ≫ P.map (f i₁) = P.map z := by rw [← h₁, P.map_comp]
  have h₂' : P.map v₂ ≫ P.map (f i₂) = P.map z := by rw [← h₂, P.map_comp]
  -- Pull back the compatibility over `P.map z` along `u`.
  rw [← pullHom_map _ (P.map v₁) u f₁ hv₁, ← pullHom_map _ (P.map v₂) u f₂ hv₂,
    ← A.pullHom_hom u (P.map z) q hz _ _ h₁' h₂' f₁ f₂ hv₁ hv₂,
    ← B.pullHom_hom u (P.map z) q hz _ _ h₁' h₂' f₁ f₂ hv₁ hv₂, ← pullHom_comp,
    hψ z v₁ v₂ h₁' h₂' h₁ h₂, pullHom_comp]

instance full_precomp [(Over.post (X := S) P).EssSurj] [(Over.post (X := S) P).Full] :
    (precomp P F f).Full where
  map_surjective φ := ⟨{
    hom := φ.hom
    comm := fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ comm_of_forall_map φ.hom
      (fun _ _ _ z v₁ v₂ _ _ h₁ h₂ ↦ φ.comm z v₁ v₂ h₁ h₂) q f₁ f₂ hf₁ hf₂ <| by
        obtain ⟨Z, z, u, hz, hu⟩ := Over.exists_lift_factorizations q
        obtain ⟨v₁, hv₁⟩ := hu f₁ hf₁
        obtain ⟨v₂, hv₂⟩ := hu f₂ hf₂
        exact ⟨Z, z, u, v₁, v₂, hz, hv₁, hv₂⟩ }, rfl⟩

instance full_precomp_of_flat_post [RepresentablyFlat (Over.post (X := S) P)] :
    (precomp P F f).Full where
  map_surjective φ := ⟨{
    hom := φ.hom
    comm := fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ comm_of_forall_map φ.hom
      (fun _ _ _ z v₁ v₂ _ _ h₁ h₂ ↦ φ.comm z v₁ v₂ h₁ h₂) q f₁ f₂ hf₁ hf₂ <| by
        obtain ⟨Z, z, u, v₁, v₂, -, hz, hv₁, hv₂, -⟩ := exists_lift P f f₁ f₂ f₂ hf₁ hf₂ hf₂
        exact ⟨Z, z, u, v₁, v₂, hz, hv₁, hv₂⟩ }, rfl⟩

end Full

variable [RepresentablyFlat (Over.post (X := S) P)]

instance essSurj_precomp : (precomp P F f).EssSurj where
  mem_essImage E := ⟨extend E, ⟨precompExtendIso E⟩⟩

/-- **Descent data relative to the image of a family under `P`.** If `Over.post P` is representably
flat on the slice over `S`, for instance if it is an equivalence, or if `D` has pullbacks and `P`
preserves them, descent data for `F` relative to the family `P.map (f i)` are equivalent to descent
data for the restriction of `F` along `P` relative to `f`. -/
instance isEquivalence_precomp : (precomp P F f).IsEquivalence where

end DescentData

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {J : GrothendieckTopology C}
  {K : GrothendieckTopology D}

variable {P}

variable {F} in
/-- The restriction along `P` of a prestack is a prestack if `P` preserves covers and restricting
descent data along `P` is full. -/
private theorem isPrestack_comp_of_full
    (h : ∀ {ι : Type (max u₂ v₂)} {S : D} {X : ι → D} (f : ∀ i, X i ⟶ S),
      (DescentData.precomp P F f).Full) (hP : CoverPreserving K J P) [F.IsPrestack J] :
    (P.op.toPseudofunctor.comp F).IsPrestack K :=
  .of_isPrestackFor fun _ R hR ↦ by
    rw [isPrestackFor_iff]
    have hR' := hP.ofArrows_map_mem (by rwa [R.ofArrows_category])
    have := h fun g : R.arrows.category ↦ g.obj.hom
    exact ⟨((F.fullyFaithfulToDescentData _ hR').comp
      (.ofFullyFaithful (DescentData.precomp P F _))).ofIso
        (DescentData.toDescentDataCompPrecompIso P F _)⟩

/-- **Restriction of prestacks.** If `P : D ⥤ C` preserves covers and is essentially surjective and
full on slices, the restriction along `P` of a prestack is a prestack. -/
theorem isPrestack_comp [∀ S : D, (Over.post (X := S) P).EssSurj]
    [∀ S : D, (Over.post (X := S) P).Full] (hP : CoverPreserving K J P) [F.IsPrestack J] :
    (P.op.toPseudofunctor.comp F).IsPrestack K :=
  isPrestack_comp_of_full (fun _ ↦ inferInstance) hP

/-- **Restriction of prestacks.** If `P : D ⥤ C` preserves covers and is representably flat on
slices, for instance if `D` has pullbacks and `P` preserves them, the restriction along `P` of a
prestack is a prestack. -/
theorem isPrestack_comp_of_flat_post [∀ S : D, RepresentablyFlat (Over.post (X := S) P)]
    (hP : CoverPreserving K J P) [F.IsPrestack J] :
    (P.op.toPseudofunctor.comp F).IsPrestack K :=
  isPrestack_comp_of_full (fun _ ↦ inferInstance) hP

/-- **Restriction of stacks.** If `P : D ⥤ C` preserves covers and is representably flat on slices,
the restriction along `P` of a stack is a stack. The flatness holds if `P` is an equivalence on
slices, and if `D` has pullbacks and `P` preserves them. -/
theorem isStack_comp [∀ S : D, RepresentablyFlat (Over.post (X := S) P)]
    (hP : CoverPreserving K J P) [F.IsStack J] :
    (P.op.toPseudofunctor.comp F).IsStack K where
  toIsPrestack := isPrestack_comp_of_flat_post F hP
  essSurj_of_sieve R hR :=
    have := F.isEquivalence_toDescentData _ (hP.ofArrows_map_mem (by rwa [R.ofArrows_category]))
    have h := Functor.isEquivalence_trans (F.toDescentData _)
      (DescentData.precomp P F (fun g : R.arrows.category ↦ g.obj.hom))
    -- The fibres of `F` over `P.obj S` and of its restriction over `S` agree by definition only,
    -- so the instance is supplied by hand.
    @Functor.essSurj_of_iso _ _ _ _ _ _ h.essSurj (DescentData.toDescentDataCompPrecompIso P F _)

end CategoryTheory.Pseudofunctor
