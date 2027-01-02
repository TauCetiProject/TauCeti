/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace

/-!
# Spaces of mates

Given horizontal adjunctions and arbitrary vertical functors, the two spaces of
transformations across the square have a common model obtained by moving both
adjoints to the target. In particular the space of transformations between two
left adjoints has the homotopy type of the space of transformations between the
corresponding right adjoints in the reverse order.
-/

public section

open CategoryTheory SSet SSet.QCat Simplicial MonoidalClosed

universe u

namespace SSet.QCat

/-- The space of natural transformations between two functors of quasicategories. -/
noncomputable abbrev transformationSpace {A B : QCat.{u}} (F G : A ⟶ B) : SSet.{u} :=
  rightMappingSpace ((ihom A.obj).obj B.obj) ((ihomObj₀Equiv A.obj B.obj).symm F.hom)
    ((ihomObj₀Equiv A.obj B.obj).symm G.hom)

end SSet.QCat

namespace CategoryTheory.Bicategory.Adjunction

variable {A B C D : QCat.{u}} {F : A ⟶ B} {G : B ⟶ A} {L : C ⟶ D} {R : D ⟶ C}

/-- The adjunction comparison of mapping spaces with an arbitrary representative
of the unit. -/
lemma exists_mappingSpace_comparison (adj : Bicategory.Adjunction F G)
    (x : A.obj _⦋0⦌) (y : B.obj _⦋0⦌) :
    ∃ f : (rightMappingSpace B.obj (F.hom.app _ x) y : SSet) ⟶
      (rightMappingSpace A.obj x (G.hom.app _ y) : SSet),
      IsWeakHomotopyEquivalence f := by
  obtain ⟨_, h⟩ := adj.exists_homotopy_unit
  obtain ⟨η, -, hη⟩ := h x
  exact ⟨_, adj.isWeakHomotopyEquivalence_map_comp_precomp x y η hη⟩

private lemma post_app {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    ((ihom X).map q).app _ ((ihomObj₀Equiv _ _).symm p) =
      (ihomObj₀Equiv _ _).symm (p ≫ q) := by
  rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]

/-- Transposition along an adjoint pair on the output of a functor. -/
lemma exists_postcomposition_comparison (adj : Bicategory.Adjunction L R)
    (H : A ⟶ C) (K : A ⟶ D) :
    ∃ f : transformationSpace (H ≫ L) K ⟶ transformationSpace H (K ≫ R),
      IsWeakHomotopyEquivalence f := by
  have h := (adj.postcompose A.obj).exists_mappingSpace_comparison
    ((ihomObj₀Equiv _ _).symm H.hom) ((ihomObj₀Equiv _ _).symm K.hom)
  erw [post_app H.hom L.hom, post_app K.hom R.hom] at h
  exact h

/-- Transposition along an adjoint pair on the input of a functor. -/
lemma exists_precomposition_comparison (adj : Bicategory.Adjunction F G)
    (H : A ⟶ C) (K : B ⟶ C) :
    ∃ f : transformationSpace (G ≫ H) K ⟶ transformationSpace H (F ≫ K),
      IsWeakHomotopyEquivalence f := by
  have h := (adj.precompose C).exists_mappingSpace_comparison
    ((ihomObj₀Equiv _ _).symm H.hom) ((ihomObj₀Equiv _ _).symm K.hom)
  erw [pre_app_app_ihomObj₀Equiv_symm G.hom H.hom,
    pre_app_app_ihomObj₀Equiv_symm F.hom K.hom] at h
  exact h

/-- The spaces of mates across a square with two adjoint pairs are weakly equivalent. -/
theorem exists_mates_comparison (adj : Bicategory.Adjunction F G)
    (adj' : Bicategory.Adjunction L R) (H : A ⟶ C) (K : B ⟶ D) :
    ∃ f : transformationSpace (H ≫ L) (F ≫ K) ⟶ transformationSpace (G ≫ H) (K ≫ R),
      IsWeakHomotopyEquivalence f := by
  obtain ⟨f, hf⟩ := adj'.exists_postcomposition_comparison H (F ≫ K)
  have h : ∃ g : transformationSpace (G ≫ H) (K ≫ R) ⟶ transformationSpace H ((F ≫ K) ≫ R),
      IsWeakHomotopyEquivalence g := adj.exists_precomposition_comparison H (K ≫ R)
  obtain ⟨g, hg⟩ := h
  obtain ⟨i, ⟨U⟩, ⟨V⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse g).1 hg
  have := IsWeakHomotopyEquivalence.of_homotopy i V U
  exact ⟨f ≫ i, inferInstance⟩

/-- Passing to the right adjoints reverses the direction of transformation spaces. -/
theorem exists_adjoint_transformationSpace_comparison
    {F' : A ⟶ B} {G' : B ⟶ A} (adj : Bicategory.Adjunction F G)
    (adj' : Bicategory.Adjunction F' G') :
    ∃ f : transformationSpace F F' ⟶ transformationSpace G' G,
      IsWeakHomotopyEquivalence f :=
  adj'.exists_mates_comparison adj (𝟙 A) (𝟙 B)

end CategoryTheory.Bicategory.Adjunction
