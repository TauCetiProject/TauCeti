/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Composition and evaluation of homotopy classes of natural transformations

Composition in the homotopy category of a functor quasicategory can be expressed by a
simplicial cylinder with parameter the two-simplex. Evaluation at a vertex sends an
identity composite of transformations to an identity composite of component edges in the
homotopy category.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet.Homotopy

open CartesianMonoidalCategory

variable {A B : SSet.{u}} {f g : A ⟶ B}

/-- Composition of natural transformations in the homotopy category of a functor
quasicategory is witnessed by a two-simplex of the transformations. -/
lemma homMk_comp_eq_iff [B.Quasicategory] {k : A ⟶ B}
    (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f k).symm N) ↔
      ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
        A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = N.h := by
  rw [HomotopyCategory.homMk_comp_homMk_eq_iff]
  constructor
  · rintro ⟨t⟩
    refine ⟨ihomObjEquiv A B t.simplex, ?_, ?_, ?_⟩
    · -- The face operator is the simplicial map of the corresponding coface.
      erw [← ihomObjEquiv_map A (SimplexCategory.δ 2), t.d₂]
      simp [ihomObjEquiv_apply]
    · -- The face operator is the simplicial map of the corresponding coface.
      erw [← ihomObjEquiv_map A (SimplexCategory.δ 0), t.d₀]
      simp [ihomObjEquiv_apply]
    · -- The face operator is the simplicial map of the corresponding coface.
      erw [← ihomObjEquiv_map A (SimplexCategory.δ 1), t.d₁]
      simp [ihomObjEquiv_apply]
  · rintro ⟨T, h₂, h₀, h₁⟩
    refine ⟨Edge.CompStruct.mk ((ihomObjEquiv A B).symm T) ?_ ?_ ?_⟩
    · apply (ihomObjEquiv A B).injective
      -- The face operator is the simplicial map of the corresponding coface.
      erw [ihomObjEquiv_map A (SimplexCategory.δ 2), Equiv.apply_symm_apply, h₂]
      simp [ihomObjEquiv_apply]
    · apply (ihomObjEquiv A B).injective
      -- The face operator is the simplicial map of the corresponding coface.
      erw [ihomObjEquiv_map A (SimplexCategory.δ 0), Equiv.apply_symm_apply, h₀]
      simp [ihomObjEquiv_apply]
    · apply (ihomObjEquiv A B).injective
      -- The face operator is the simplicial map of the corresponding coface.
      erw [ihomObjEquiv_map A (SimplexCategory.δ 1), Equiv.apply_symm_apply, h₁]
      simp [ihomObjEquiv_apply]

/-- Composition to the identity in the homotopy category of a functor quasicategory
is witnessed by a two-simplex whose long side is constant. -/
lemma homMk_comp_eq_id_iff [B.Quasicategory] (H : Homotopy f g) (J : Homotopy g f) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g f).symm J) = 𝟙 _ ↔
    ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = fst A Δ[1] ≫ f := by
  simpa only [Equiv.symm_apply_apply, HomotopyCategory.homMk_id, ihomEdgeEquiv_id_h] using
    homMk_comp_eq_iff H J (ihomEdgeEquiv f f (Edge.id _))

private lemma homMk_comp_eq_id_ofEq {V : SSet.{u}} {a b a' b' : V _⦋0⦌}
    (e : Edge a b) (d : Edge b a) (ha : a = a') (hb : b = b')
    (h : HomotopyCategory.homMk e ≫ HomotopyCategory.homMk d = 𝟙 _) :
    HomotopyCategory.homMk (e.ofEq ha hb) ≫ HomotopyCategory.homMk (d.ofEq hb ha) = 𝟙 _ := by
  subst a'
  subst b'
  exact h

/-- An identity composition of homotopies in the homotopy category of the functor
quasicategory induces the identity composition of their components at each vertex. -/
lemma component_homMk_comp_eq_id (H : Homotopy f g) (J : Homotopy g f)
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g f).symm J) = 𝟙 _) (x : A _⦋0⦌) :
    HomotopyCategory.homMk (H.component x) ≫ HomotopyCategory.homMk (J.component x) = 𝟙 _ := by
  have hm := congrArg (mapHomotopyCategory (evalAt x B)).map h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at hm
  rw [component_def, component_def]
  exact homMk_comp_eq_id_ofEq _ _ (evalAt_app_ihomObj₀Equiv_symm x f)
    (evalAt_app_ihomObj₀Equiv_symm x g) hm

end SSet.Homotopy
