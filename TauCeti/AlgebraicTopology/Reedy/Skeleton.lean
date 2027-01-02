/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.Factorisation
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Reedy skeleta and boundaries

The hom bifunctor is filtered by the least degree through which each morphism factors.
Restricting the strict filtration to an endpoint gives the boundary of the corresponding
representable. See Riehl, *Inductive presentations of generalized Reedy categories*,
Definitions 4.6 and 4.9 and Lemma 4.11.
-/

public section

open CategoryTheory MorphismProperty

namespace TauCeti.ReedyData

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (R : ReedyData W₁ W₂ α) {X Y Z : C}

lemma homDegree_le_source (f : X ⟶ Y) : R.homDegree f ≤ R.deg X := by
  rw [R.homDegree_eq (R.mapFactorizationData f)]
  exact R.le₁ _ (R.mapFactorizationData f).hi

lemma homDegree_le_target (f : X ⟶ Y) : R.homDegree f ≤ R.deg Y := by
  rw [R.homDegree_eq (R.mapFactorizationData f)]
  exact R.le₂ _ (R.mapFactorizationData f).hp

/-- Precomposition cannot increase the degree of a morphism. -/
lemma homDegree_precomp (f : X ⟶ Y) (g : Y ⟶ Z) :
    R.homDegree (f ≫ g) ≤ R.homDegree g := by
  let p := R.mapFactorizationData g
  rw [R.homDegree_eq p]
  simpa using R.homDegree_comp_le (f ≫ p.i) p.p

/-- Postcomposition cannot increase the degree of a morphism. -/
lemma homDegree_postcomp (f : X ⟶ Y) (g : Y ⟶ Z) :
    R.homDegree (f ≫ g) ≤ R.homDegree f := by
  let p := R.mapFactorizationData f
  rw [R.homDegree_eq p]
  simpa using R.homDegree_comp_le p.i (p.p ≫ g)

/-- The part of the hom bifunctor supported on a lower set of degrees. -/
@[expose] def filtration (s : Set α) (hs : IsLowerSet s) : Subfunctor (Functor.hom C) where
  obj _ := {f | R.homDegree f ∈ s}
  map h f hf := hs ((R.homDegree_precomp h.1.unop (f ≫ h.2)).trans
    (R.homDegree_postcomp f h.2)) hf

/-- The subfunctor of maps factoring through an object of degree at most `n`. -/
@[expose] def skeleton (n : α) : Subfunctor (Functor.hom C) :=
  R.filtration (Set.Iic n) (IsLowerSet.Iic n)

/-- The subfunctor of maps factoring through an object of degree strictly below `n`. -/
@[expose] def skeletonLT (n : α) : Subfunctor (Functor.hom C) :=
  R.filtration (Set.Iio n) (IsLowerSet.Iio n)

@[simp]
lemma mem_skeleton (n : α) (f : X ⟶ Y) :
    f ∈ (R.skeleton n).obj (.op X, Y) ↔ R.homDegree f ≤ n := Iff.rfl

@[simp]
lemma mem_skeletonLT (n : α) (f : X ⟶ Y) :
    f ∈ (R.skeletonLT n).obj (.op X, Y) ↔ R.homDegree f < n := Iff.rfl

lemma monotone_skeleton : Monotone R.skeleton :=
  fun _ _ h _ _ hf ↦ le_trans hf h

/-- The strict skeleton is the union of the earlier closed stages, also at limit degrees. -/
lemma skeletonLT_eq_iSup (n : α) :
    R.skeletonLT n = ⨆ m < n, R.skeleton m := by
  ext ⟨X, Y⟩ f
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop]
  exact ⟨fun h ↦ ⟨R.homDegree f, h, le_rfl⟩, fun ⟨_, h, hf⟩ ↦ lt_of_le_of_lt hf h⟩

/-- The boundary of the contravariant representable at `Y`. -/
@[expose] def boundary (Y : C) : Subfunctor (yoneda.obj Y) where
  obj X := (R.skeletonLT (R.deg Y)).obj (X, Y)
  map h f hf := lt_of_le_of_lt (R.homDegree_precomp h.unop f) hf

/-- The boundary of the covariant representable at `X`. -/
@[expose] def coboundary (X : C) : Subfunctor (coyoneda.obj (.op X)) where
  obj Y := (R.skeletonLT (R.deg X)).obj (.op X, Y)
  map h f hf := lt_of_le_of_lt (R.homDegree_postcomp f h) hf

/-- The complement of the boundary consists of the decreasing maps. -/
lemma notMem_boundary_iff (f : X ⟶ Y) :
    f ∉ (R.boundary Y).obj (.op X) ↔ W₁ f := by
  change ¬ R.homDegree f < R.deg Y ↔ _
  rw [not_lt, (R.homDegree_le_target f).ge_iff_eq]
  have h := R.homDegree_comp_eq_iff f (𝟙 Y)
  simpa [W₂.id_mem] using h

/-- The complement of the covariant boundary consists of the increasing maps. -/
lemma notMem_coboundary_iff (f : X ⟶ Y) :
    f ∉ (R.coboundary X).obj Y ↔ W₂ f := by
  change ¬ R.homDegree f < R.deg X ↔ _
  rw [not_lt, (R.homDegree_le_source f).ge_iff_eq]
  have h := R.homDegree_comp_eq_iff (𝟙 X) f
  simpa [W₁.id_mem] using h

/-- The groupoid of objects of a fixed degree. -/
def degreeStratum (n : α) : ObjectProperty (Core C) := fun X ↦ R.deg X.of = n

/-- The inclusion of the degree groupoid in the indexing category. -/
abbrev stratumInclusion (n : α) := (R.degreeStratum n).ι ⋙ Core.inclusion C

/-- The boundary inclusion natural in both the source and the degree-`n` target. -/
abbrev boundaryInclusion (n : α) :=
  Functor.whiskerLeft ((𝟭 Cᵒᵖ).prod (R.stratumInclusion n)) (R.skeletonLT n).ι

/-- The covariant boundary inclusion natural in the degree-`n` source and the target. -/
abbrev coboundaryInclusion (n : α) :=
  Functor.whiskerLeft ((R.stratumInclusion n).op.prod (𝟭 C)) (R.skeletonLT n).ι

end TauCeti.ReedyData
