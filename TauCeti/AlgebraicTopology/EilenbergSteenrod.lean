/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jakob Scharmberg, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.AlgebraicTopology.EilenbergSteenrod
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Maps, exactness and vanishing for homology pretheories

Mathlib supplies the exactness, additivity and dimension axioms for homology
pretheories. This file proves naturality of the ambient-to-relative map, its
compatibility with morphisms of pretheories, and consequences of the pair-sequence axiom.
For any adjacent degrees, `TopPair.HomologyPretheory.exact_pair_sequence` gives the five-term
exact sequence centred on the relative homology of a pair `(X, A)`. Homotopy invariance passes to
the absolute functors `H i` and yields isomorphisms from homotopy equivalences of spaces and
pairs. In a preadditive category,
relative homology vanishes if the inclusion `A ⟶ X` is an isomorphism, for instance on a
diagonal pair `(A, A)`, and absolute homology vanishes on every empty space.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I.
* J. Scharmberg, [mathlib4#38369](https://github.com/leanprover-community/mathlib4/pull/38369),
  the homology-pretheory interfaces now provided by Mathlib.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace TopPair.HomologyPretheory

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  (HP : HomologyPretheory.{u} C c)

/-- The map `Hᵢ(X) ⟶ Hᵢ(X, A)` is natural in the pair `(X, A)`. -/
@[reassoc]
lemma hFstToHₚ_naturality {X Y : TopPair.{u}} (f : X ⟶ Y) (i : ι) :
    HP.hFstToHₚ i X ≫ (HP.Hₚ i).map f = (HP.H i).map (Hom.fst f) ≫ HP.hFstToHₚ i Y := by
  have h : X.j ≫ f = incl.map (Hom.fst f) ≫ Y.j :=
    MorphismProperty.Arrow.Hom.ext (TopCat.isInitialPEmpty.hom_ext _ _) (by cat_disch)
  simp [← CategoryTheory.Functor.map_comp, h]

/-- A morphism of homology pretheories commutes with the maps `Hᵢ(X) ⟶ Hᵢ(X, A)`. -/
@[reassoc]
lemma Hom.hFstToHₚ_comm {HP' : HomologyPretheory.{u} C c} (f : HP ⟶ HP') (i : ι)
    (X : TopPair.{u}) :
    HP.hFstToHₚ i X ≫ (f.homₚ i).app X = (f.hom i).app X.fst ≫ HP'.hFstToHₚ i X := by
  simp [Hom.iso_comm_app_assoc]

open ComposableArrows in
/-- For a pretheory with exact pair sequences and adjacent degrees `i` and `j`, the sequence
`Hᵢ(A) ⟶ Hᵢ(X) ⟶ Hᵢ(X, A) ⟶ Hⱼ(A) ⟶ Hⱼ(X)` is exact. -/
lemma exact_pair_sequence [HP.HasPairSequence] (P : TopPair.{u}) (i j : ι) (hij : c.Rel i j) :
    (mk₄ ((HP.H i).map P.map) (HP.hFstToHₚ i P) ((HP.δ i j).app P) ((HP.H j).map P.map)).Exact :=
  exact_of_δ₀ (HP.exact_fst P i)
    (exact_of_δ₀ (HP.exact_pair P i j hij) (HP.exact_snd P i j hij))

/-- When `i` has no successor in the complex shape, the map `Hᵢ(X) ⟶ Hᵢ(X, A)` of a pretheory
with the long exact sequence of pairs is an epimorphism. -/
lemma epi_hFstToHₚ_of_not_rel [HP.HasPairSequence] (i : ι) (hi : ∀ j, ¬ c.Rel i j)
    (X : TopPair.{u}) : Epi (HP.hFstToHₚ i X) :=
  have := HasPairSequence.epi_map_of_not_rel (HP := HP) X i hi
  epi_comp _ _

/-- A homotopy-invariant homology pretheory sends homotopic maps of spaces to equal morphisms on
absolute homology. -/
lemma H_map_eq_of_homotopy [HP.IsHomotopyInvariant] {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (F : TopCat.Homotopy f g) (i : ι) :
    (HP.H i).map f = (HP.H i).map g := by
  have hF : TopPair.Homotopy (TopPair.incl.map f) (TopPair.incl.map g) :=
    { fst := F
      snd := TopCat.Homotopy.refl (𝟙 _)
      w := by
        ext ⟨x, _⟩
        exact x.elim }
  have h := HP.map_eq_of_homotopy hF i
  rw [← cancel_mono ((HP.iso i).hom.app Y), (HP.iso i).hom.naturality f,
    (HP.iso i).hom.naturality g]
  exact congrArg ((HP.iso i).hom.app X ≫ ·) h

/-- A homotopy-invariant homology pretheory sends homotopy equivalences of pairs to isomorphisms on
relative homology. -/
lemma isIso_Hₚ_map_of_homotopyInverse [HP.IsHomotopyInvariant] {X Y : TopPair.{u}} (f : X ⟶ Y)
    (g : Y ⟶ X) (hfg : TopPair.Homotopic (f ≫ g) (𝟙 X))
    (hgf : TopPair.Homotopic (g ≫ f) (𝟙 Y)) (i : ι) :
    IsIso ((HP.Hₚ i).map f) := by
  obtain ⟨F⟩ := hfg
  obtain ⟨G⟩ := hgf
  refine ⟨(HP.Hₚ i).map g, ?_, ?_⟩
  · rw [← (HP.Hₚ i).map_comp, HP.map_eq_of_homotopy F i, (HP.Hₚ i).map_id]
  · rw [← (HP.Hₚ i).map_comp, HP.map_eq_of_homotopy G i, (HP.Hₚ i).map_id]

/-- A homotopy-invariant homology pretheory sends a `ContinuousMap.HomotopyEquiv` to an
isomorphism on absolute homology. -/
lemma isIso_H_map_of_homotopyEquiv [HP.IsHomotopyInvariant] {X Y : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    IsIso ((HP.H i).map (TopCat.ofHom e.toFun)) := by
  have h1 : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) :=
    e.left_inv.some
  have h2 : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) :=
    e.right_inv.some
  refine ⟨(HP.H i).map (TopCat.ofHom e.invFun), ?_, ?_⟩
  · rw [← (HP.H i).map_comp, HP.H_map_eq_of_homotopy h1 i, (HP.H i).map_id]
  · rw [← (HP.H i).map_comp, HP.H_map_eq_of_homotopy h2 i, (HP.H i).map_id]

end

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  (HP : HomologyPretheory.{u} C c)

/-- In a homology pretheory with the long exact sequence of pairs, the relative homology of a
pair `(X, A)` whose inclusion `A ⟶ X` is an isomorphism vanishes. -/
lemma isZero_Hₚ_of_isIso_map [HP.HasPairSequence] (i : ι) (X : TopPair.{u}) [IsIso X.map] :
    IsZero ((HP.Hₚ i).obj X) := by
  -- The map `Hᵢ(X) ⟶ Hᵢ(X, A)` vanishes, since it follows the isomorphism `Hᵢ(A) ⟶ Hᵢ(X)`.
  have h₀ : HP.hFstToHₚ i X = 0 := by
    rw [← cancel_epi ((HP.H i).map X.map), comp_zero]
    exact (HP.exact_fst X i).toIsComplex.zero 0
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    -- The boundary `Hᵢ(X, A) ⟶ Hⱼ(A)` vanishes, since it precedes the isomorphism
    -- `Hⱼ(A) ⟶ Hⱼ(X)`; with `h₀`, exactness at `Hᵢ(X, A)` makes that object zero.
    have hδ : (HP.δ i j).app X = 0 :=
      (cancel_mono ((HP.H j).map X.map)).mp
        (((HP.exact_snd X i j hij).toIsComplex.zero 0).trans zero_comp.symm)
    exact ((HP.exact_pair X i j hij).exact 0).isZero_X₂ h₀ hδ
  · -- Otherwise `Hᵢ(X) ⟶ Hᵢ(X, A)` is an epimorphism.
    push Not at hi
    have := HP.epi_hFstToHₚ_of_not_rel i hi X
    exact IsZero.of_epi_eq_zero _ h₀

/-- In a homology pretheory with the long exact sequence of pairs, the absolute homology of an
empty space vanishes. -/
lemma isZero_H_of_isEmpty [HP.HasPairSequence] (i : ι) (X : TopCat.{u}) [IsEmpty X] :
    IsZero ((HP.H i).obj X) := by
  have : IsIso (ofTopCat X).map := by
    rw [TopCat.isInitialPEmpty.hom_ext (ofTopCat X).map
      (TopCat.isoOfHomeo (Homeomorph.empty (X := PEmpty.{u + 1}) (Y := X))).hom]
    infer_instance
  exact (HP.isZero_Hₚ_of_isIso_map i (ofTopCat X)).of_iso ((HP.iso i).app X)

end Preadditive

end TopPair.HomologyPretheory
