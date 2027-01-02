/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products

import TauCeti.CategoryTheory.Functor.OfSequence

/-!
# Limits, filtered colimits and biproducts in concrete categories

The `j`-th coordinate of the image of an element under the map `IsLimit.map c hd α` between limit
cones in a concrete category is the image under `α j` of its `j`-th coordinate
(`CategoryTheory.Limits.IsLimit.map_π_apply`).

Every element of the point of a colimit cocone of a filtered diagram in a concrete category comes
from some stage (Mathlib's `CategoryTheory.Limits.Concrete.isColimit_exists_rep`). Finitely many
elements then come from a common stage, obtained by bounding their stages in the filtered
category.

When the forgetful functor preserves the colimit of the sequence `A →φ A →φ ⋯` of a single
endomorphism, two elements of a stage become equal in that colimit exactly when some iterate of `φ`
identifies them, because the transitions of the sequence are the iterates of `φ`.

When the forgetful functor reflects isomorphisms, as for modules, the biproduct `biprod.map f g`
of two morphisms is bijective exactly when both morphisms are.

## Main results

* `CategoryTheory.Limits.IsLimit.map_π_apply`: the elementwise form of
  `CategoryTheory.Limits.IsLimit.map_π`.
* `CategoryTheory.Limits.Concrete.bijective_fan_projections`: a limiting fan identifies its
  elements with families of elements when the forgetful functor preserves the product.
* `CategoryTheory.Limits.Concrete.isColimit_exists_rep_fin`: finitely many elements of the point
  of a colimit cocone of a filtered diagram come from a common stage.
* `CategoryTheory.Limits.Concrete.isColimit_exists_of_rep_eq_fin`: finitely many pairs of elements
  at a stage that become equal in a filtered colimit already become equal at a later stage.
* `CategoryTheory.Limits.Concrete.isColimit_ofSequence_rep_eq_iff_exists_iterate`: when the
  forgetful functor preserves the colimit of the sequence `A →φ A →φ ⋯` of an endomorphism, two
  elements of a stage become equal in that colimit exactly when some iterate of `φ` identifies them.
* `CategoryTheory.Limits.Concrete.biprod_map_bijective_iff`: `biprod.map f g` is bijective if and
  only if `f` and `g` are.
-/

public section

open CategoryTheory

universe u

namespace CategoryTheory.Limits.IsLimit

/-- The `j`-th coordinate of the image of an element `x` under the map `hd.map c α` between limit
cones in a concrete category is the image under `α j` of the `j`-th coordinate of `x`. -/
@[simp]
theorem map_π_apply {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] {J : Type*} [Category J] {F G : J ⥤ C} (c : Cone F) {d : Cone G}
    (hd : IsLimit d) (α : F ⟶ G) (j : J) (x : ToType c.pt) :
    -- The source of `d.π.app j` is given as `d.pt`, as `elementwise` does, so that the left-hand
    -- side is in simp normal form; `simp` still rewrites the usual `d.π.app j (hd.map c α x)`.
    ConcreteCategory.hom (X := d.pt) (d.π.app j) (hd.map c α x) = α.app j (c.π.app j x) := by
  rw [← ConcreteCategory.comp_apply, IsLimit.map_π, ConcreteCategory.comp_apply]

end CategoryTheory.Limits.IsLimit

namespace CategoryTheory.Limits.Concrete

/-- When the forgetful functor preserves the product, the projections of a limiting fan identify
its elements with families of elements of its factors. -/
theorem bijective_fan_projections {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] {ι : Type*} {X : ι → C}
    [PreservesLimit (Discrete.functor X) (forget C)] {c : Fan X} (hc : IsLimit c) :
    Function.Bijective (fun x : ToType c.pt ↦ fun i ↦ c.proj i x) := by
  constructor
  · intro x y hxy
    exact Concrete.isLimit_ext _ hc x y (fun i ↦ congrFun hxy i.as)
  · intro y
    let h := (Fan.isLimitMapConeEquiv (forget C) X c) (isLimitOfPreserves (forget C) hc)
    let q : Fan (fun i ↦ (forget C).obj (X i)) := Fan.mk PUnit.{u + 1} fun i ↦ ↾fun _ ↦ y i
    exact ⟨h.lift q PUnit.unit, funext fun i ↦
      congrArg (fun f ↦ f PUnit.unit) (h.fac q (Discrete.mk i))⟩

/-- Finitely many elements of the point of a colimit cocone of a filtered diagram in a concrete
category come from a common stage. -/
theorem isColimit_exists_rep_fin {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] {J : Type*} [Category J] [IsFiltered J] (F : J ⥤ C)
    [PreservesColimit F (forget C)] {c : Cocone F} (hc : IsColimit c) {ι : Type*} [Finite ι]
    (x : ι → ToType c.pt) :
    ∃ (k : J) (y : ι → ToType (F.obj k)), ∀ i, c.ι.app k (y i) = x i := by
  classical
  cases nonempty_fintype ι
  choose j y hy using fun i => isColimit_exists_rep F hc (x i)
  let O : Finset J := Finset.univ.image j
  have hO (i : ι) : j i ∈ O := Finset.mem_image_of_mem j (Finset.mem_univ i)
  refine ⟨IsFiltered.sup O ∅, fun i => F.map (IsFiltered.toSup O ∅ (hO i)) (y i), fun i => ?_⟩
  rw [← hy i, ← c.w (IsFiltered.toSup O ∅ (hO i)), ConcreteCategory.comp_apply]

/-- Finitely many pairs of elements at a stage `j` of a filtered diagram in a concrete category
that become equal in the colimit already become equal simultaneously at some later stage `i`. -/
theorem isColimit_exists_of_rep_eq_fin {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] {J : Type*} [Category J] [IsFiltered J] (F : J ⥤ C)
    [PreservesColimit F (forget C)] {c : Cocone F} (hc : IsColimit c) {j : J}
    {ι : Type*} [Finite ι] {x y : ι → ToType (F.obj j)}
    (h : ∀ a, c.ι.app j (x a) = c.ι.app j (y a)) :
    ∃ (i : J) (u : j ⟶ i), ∀ a, F.map u (x a) = F.map u (y a) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, ∃ (i : J) (u : j ⟶ i), ∀ a ∈ s, F.map u (x a) = F.map u (y a) by
    obtain ⟨i, u, hu⟩ := this Finset.univ
    exact ⟨i, u, fun a ↦ hu a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨j, 𝟙 j, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i₁, u₁, hu₁⟩ := ih
    have ha : c.ι.app i₁ (F.map u₁ (x a)) = c.ι.app i₁ (F.map u₁ (y a)) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, c.w u₁, h a]
    obtain ⟨i₂, u₂, v₂, hu₂⟩ := isColimit_exists_of_rep_eq F hc (F.map u₁ (x a)) (F.map u₁ (y a)) ha
    let w := u₂ ≫ IsFiltered.coeqHom u₂ v₂
    refine ⟨IsFiltered.coeq u₂ v₂, u₁ ≫ w, fun b hb ↦ (Finset.mem_insert.1 hb).elim (fun hba ↦ ?_)
      fun hbs ↦ ?_⟩
    · subst hba
      have h1 := congrArg (F.map (IsFiltered.coeqHom u₂ v₂)) hu₂
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc] at h1
      rwa [← IsFiltered.coeq_condition u₂ v₂] at h1
    · simp [Functor.map_comp, hu₁ b hbs]

/-- In a concrete category whose forgetful functor preserves the colimit of the sequence
`A →φ A →φ ⋯` of a single endomorphism `φ`, two elements of the same stage have the same image in
that colimit if and only if some iterate of `φ` identifies them. -/
theorem isColimit_ofSequence_rep_eq_iff_exists_iterate {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] {A : C} (φ : A ⟶ A)
    [PreservesColimit (Functor.ofSequence fun _ : ℕ ↦ φ) (forget C)]
    {c : Cocone (Functor.ofSequence fun _ : ℕ ↦ φ)} (hc : IsColimit c) (k : ℕ) (x y : ToType A) :
    c.ι.app k x = c.ι.app k y ↔
      ∃ m, (⇑(ConcreteCategory.hom φ))^[m] x = (⇑(ConcreteCategory.hom φ))^[m] y := by
  refine (isColimit_rep_eq_iff_exists _ hc x y).trans
    ⟨fun ⟨l, f, g, h⟩ ↦ ⟨l - k, ?_⟩, fun ⟨m, h⟩ ↦ ⟨k + m, homOfLE (Nat.le_add_right k m),
      homOfLE (Nat.le_add_right k m), ?_⟩⟩
  · -- the transitions `f` and `g` from `k` to `l` agree, and are the `(l - k)`-th iterate of `φ`
    rwa [Subsingleton.elim g f, ← homOfLE_leOfHom f,
      Functor.ofSequence_map_homOfLE_apply_eq_iterate,
      Functor.ofSequence_map_homOfLE_apply_eq_iterate] at h
  · rwa [Functor.ofSequence_map_homOfLE_apply_eq_iterate,
      Functor.ofSequence_map_homOfLE_apply_eq_iterate, Nat.add_sub_cancel_left]

/-- When the forgetful functor reflects isomorphisms, the biproduct `biprod.map f g` of two
morphisms is bijective if and only if both morphisms are. -/
theorem biprod_map_bijective_iff {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    Function.Bijective (biprod.map f g) ↔ Function.Bijective f ∧ Function.Bijective g := by
  simp only [← ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun _ ↦ ⟨isIso_left_of_isIso_biprod_map f g, isIso_right_of_isIso_biprod_map f g⟩,
    fun ⟨_, _⟩ ↦ (biprod.mapIso (asIso f) (asIso g)).isIso_hom⟩

end CategoryTheory.Limits.Concrete
