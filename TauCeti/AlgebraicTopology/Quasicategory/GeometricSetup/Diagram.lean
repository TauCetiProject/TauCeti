/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Pointwise
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise

/-!
# Geometric setups on functor quasicategories

A natural transformation is admissible if its components are. Pullbacks along these
transformations are computed objectwise. Evaluation, restriction, constant diagrams
and postcomposition by a morphism of geometric setups are morphisms of setups.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {C D S T : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)}

/-- Natural transformations all of whose components belong to the given class. -/
noncomputable abbrev diagramEdges (S : SSet.{u}) (E : Set (C _⦋1⦌)) :=
  pointwiseEdges (fun s : S _⦋0⦌ ↦ evalAt s C) (fun _ ↦ E)

variable [Quasicategory C]

/-- A square of diagrams that is objectwise Cartesian is Cartesian. -/
lemma isPullbackSquare_of_forall_evalAt {s : Δ[1] ⊗ Δ[1] ⟶ (ihom S).obj C}
    (h : ∀ x : S _⦋0⦌, IsPullbackSquare (s ≫ evalAt x C)) : IsPullbackSquare s := by
  rw [isPullbackSquare_iff]
  apply slice.isLimit_of_forall_evalAt
  exact fun x ↦ (isPullbackSquare_comp_iff_isLimit _ _).mp (h x)

/-- Morphisms into the diagram setup can be constructed componentwise. -/
lemma isGeometricSetupHom_of_forall_evalAt {f : D ⟶ (ihom S).obj C}
    (h : ∀ x : S _⦋0⦌, IsGeometricSetupHom F E (f ≫ evalAt x C)) :
    IsGeometricSetupHom F (diagramEdges S E) f where
  mapsTo _ he := mem_pointwiseEdges.mpr fun x ↦ (h x).mapsTo he
  isPullbackSquare hs he := isPullbackSquare_of_forall_evalAt fun x ↦ by
    rw [Category.assoc]
    exact (h x).isPullbackSquare hs he

/-- The constant diagram functor preserves admissibility and pullbacks. -/
lemma isGeometricSetupHom_constMaps (S : SSet.{u}) (E : Set (C _⦋1⦌)) :
    IsGeometricSetupHom E (diagramEdges S E) (constMaps S C) :=
  isGeometricSetupHom_of_forall_evalAt fun x ↦ by rw [constMaps_evalAt]; exact .id E

namespace IsGeometricSetup

variable (hE : IsGeometricSetup C E)

include hE

omit [Quasicategory C] in
private lemma exists_isLimit_evalAt (q : (Λ[2, 2] : SSet.{u}) ⟶ (ihom S).obj C)
    (hq : yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ diagramEdges S E) (x : S _⦋0⦌) :
    ∃ c, slice.IsLimit (q ≫ evalAt x C) c := by
  obtain ⟨s, hs, h⟩ := hE.exists_isPullbackSquare (q ≫ evalAt x C) (by
    rw [← Category.assoc, yonedaEquiv_comp]
    exact mem_pointwiseEdges.mp hq x)
  exact ⟨_, (isPullbackSquare_iff_isLimit hs).mp h⟩

/-- Evaluation preserves pullbacks along admissible transformations. -/
lemma evalAt (x : S _⦋0⦌) : IsGeometricSetupHom (diagramEdges S E) E (SSet.evalAt x C) := by
  apply isGeometricSetupHom_of_pointwise
  intro s hs he
  rw [isPullbackSquare_comp_iff_isLimit]
  rw [isPullbackSquare_iff] at hs
  have hq := hE.exists_isLimit_evalAt (square.cospan s) (by
    rw [square.ι_zero_comp_cospan, ← square.edgeFst_edge]
    exact he)
  exact (slice.isLimit_iff_forall_evalAt hq _).mp hs x

/-- The geometric setup on a functor quasicategory. -/
theorem diagram (S : SSet.{u}) :
    IsGeometricSetup ((ihom S).obj C) (diagramEdges S E) := by
  refine isGeometricSetup_pointwise (fun _ ↦ hE) ?_ (fun x ↦ hE.evalAt x)
  intro q hq
  obtain ⟨c, hc⟩ := slice.exists_isLimit_of_forall_evalAt (hE.exists_isLimit_evalAt q hq)
  exact exists_isPullbackSquare_of_isLimit hc

/-- A family of cospans with admissible right legs admits a coherent family
of pullback squares. -/
theorem exists_pullback_family (q : (Λ[2, 2] : SSet.{u}) ⟶ (ihom S).obj C)
    (hq : yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ diagramEdges S E) :
    ∃ s, square.cospan s = q ∧ ∀ x : S _⦋0⦌, IsPullbackSquare (s ≫ SSet.evalAt x C) := by
  obtain ⟨s, hs, h⟩ := (hE.diagram S).exists_isPullbackSquare q hq
  refine ⟨s, hs, fun x ↦ (hE.evalAt x).isPullbackSquare h ?_⟩
  rwa [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hs]

/-- Restriction along an arbitrary map of shapes is a morphism of setups. -/
lemma pre_app (f : T ⟶ S) :
    IsGeometricSetupHom (diagramEdges S E) (diagramEdges T E) ((pre f).app C) :=
  isGeometricSetupHom_of_forall_evalAt fun x ↦ by rw [pre_app_comp_evalAt]; exact hE.evalAt _

/-- Postcomposition by a morphism of geometric setups is a morphism of setups. -/
lemma ihom_map [Quasicategory D] (S : SSet.{u}) {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    IsGeometricSetupHom (diagramEdges S E) (diagramEdges S F) ((ihom S).map f) :=
  isGeometricSetupHom_of_forall_evalAt fun x ↦ by
    rw [ihom_map_evalAt]
    exact (hE.evalAt x).comp hf

end IsGeometricSetup

end SSet
