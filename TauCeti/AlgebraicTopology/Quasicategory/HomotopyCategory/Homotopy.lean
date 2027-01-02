/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# Composition and evaluation of homotopy classes of natural transformations

Composition in the homotopy category of a functor quasicategory can be expressed by a
simplicial cylinder with parameter the two-simplex. Evaluation at a vertex sends a
composite of transformations to the composite of their component edges in the homotopy
category; in particular it sends an identity composite to an identity composite.

At the level of transformations, two composable ones `H` and `J` are the initial and final
sides of a square, that is, of a homotopy from the cylinder of `H` to the cylinder of `J`
(`SSet.Homotopy.exists_square_of_composable`).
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
  have hh {a b : A ⟶ B} (M : Homotopy a b) :
      ihomObjEquiv A B ((ihomEdgeEquiv a b).symm M).edge = M.h := by
    rw [ihomEdgeEquiv_symm_apply_edge, ← ihomObjEquiv_symm_apply, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨t⟩
    refine ⟨ihomObjEquiv A B t.simplex, ?_, ?_, ?_⟩
    · rw [← ihomObjEquiv_δ, t.d₂, hh]
    · rw [← ihomObjEquiv_δ, t.d₀, hh]
    · rw [← ihomObjEquiv_δ, t.d₁, hh]
  · rintro ⟨T, h₂, h₀, h₁⟩
    refine ⟨Edge.CompStruct.mk ((ihomObjEquiv A B).symm T) ?_ ?_ ?_⟩ <;>
      apply (ihomObjEquiv A B).injective
    · rw [ihomObjEquiv_δ, Equiv.apply_symm_apply, h₂, hh]
    · rw [ihomObjEquiv_δ, Equiv.apply_symm_apply, h₀, hh]
    · rw [ihomObjEquiv_δ, Equiv.apply_symm_apply, h₁, hh]

/-- Composition to the identity in the homotopy category of a functor quasicategory
is witnessed by a two-simplex whose long side is constant. -/
lemma homMk_comp_eq_id_iff [B.Quasicategory] (H : Homotopy f g) (J : Homotopy g f) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g f).symm J) = 𝟙 _ ↔
    ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = fst A Δ[1] ≫ f := by
  simpa only [Equiv.symm_apply_apply, HomotopyCategory.homMk_id, ihomEdgeEquiv_id_h] using
    homMk_comp_eq_iff H J (ihomEdgeEquiv f f (Edge.id _))

/-- Evaluation at a vertex respects composition: if the classes of two homotopies compose to the
class of a third in the homotopy category of the functor simplicial set, then so do the classes of
their components at each vertex. -/
lemma homMk_component_comp_homMk_component_eq {k : A ⟶ B}
    (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k)
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f k).symm N)) (x : A _⦋0⦌) :
    HomotopyCategory.homMk (H.component x) ≫ HomotopyCategory.homMk (J.component x) =
      HomotopyCategory.homMk (N.component x) := by
  have hm := congrArg (mapHomotopyCategory (evalAt x B)).map h
  rw [CategoryTheory.Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hm
  rw [component_eq_ofEq_map_evalAt, component_eq_ofEq_map_evalAt, component_eq_ofEq_map_evalAt]
  exact (Edge.homMk_ofEq_comp_homMk_ofEq_eq_iff _ _ _ _ _ _).2 hm

/-- An identity composition of homotopies in the homotopy category of the functor
quasicategory induces the identity composition of their components at each vertex. -/
lemma homMk_component_comp_homMk_component_eq_id (H : Homotopy f g) (J : Homotopy g f)
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g f).symm J) = 𝟙 _) (x : A _⦋0⦌) :
    HomotopyCategory.homMk (H.component x) ≫ HomotopyCategory.homMk (J.component x) = 𝟙 _ := by
  simpa only [component_ihomEdgeEquiv_id, HomotopyCategory.homMk_id] using
    homMk_component_comp_homMk_component_eq H J (ihomEdgeEquiv f f (Edge.id _))
      (by rw [h, Equiv.symm_apply_apply, HomotopyCategory.homMk_id]) x

/-- Two composable natural transformations give a square with the first transformation
on its two initial sides and the second on its two final sides. -/
lemma exists_square_of_composable {C P : SSet.{u}} [Quasicategory C]
    {a b c : P ⟶ C} (H : Homotopy a b) (J : Homotopy b c) :
    ∃ T : Homotopy H.h J.h,
      (ι₀ : P ⟶ _) ▷ Δ[1] ≫ T.h = H.h ∧ (ι₁ : P ⟶ _) ▷ Δ[1] ≫ T.h = J.h := by
  let s := Edge.compStruct ((ihomEdgeEquiv _ _).symm H) ((ihomEdgeEquiv _ _).symm J)
  obtain ⟨τ, -, -, h₀, k₁, k₀, h₁⟩ := s.exists_square s
  rw [square.edgeFst_edge, ihomEdgeEquiv_symm_apply_edge] at h₀ h₁
  rw [square.edgeSnd_edge, ihomEdgeEquiv_symm_apply_edge] at k₀ k₁
  let S : Homotopy (MonoidalClosed.curry H.h) (MonoidalClosed.curry J.h) := Homotopy.mk' τ
    (yonedaEquiv.injective h₀) (yonedaEquiv.injective h₁)
  refine ⟨Homotopy.mk' S.uncurry.h (by rw [Homotopy.h₀, uncurry_curry])
    (by rw [Homotopy.h₁, uncurry_curry]), ?_, ?_⟩
  · have e : (ι₀ : P ⟶ _) ▷ Δ[1] ≫ (α_ P Δ[1] Δ[1]).hom =
        P ◁ lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) := by
      ext : 1 <;> [skip; ext : 1] <;> simp [ι₀, comp_const]
    rw [Homotopy.mk'_h, Homotopy.uncurry_h, Homotopy.mk'_h, ← Category.assoc, e,
      ← uncurry_natural_left, yonedaEquiv.injective k₀, uncurry_curry]
  · have e : (ι₁ : P ⟶ _) ▷ Δ[1] ≫ (α_ P Δ[1] Δ[1]).hom =
        P ◁ lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) := by
      ext : 1 <;> [skip; ext : 1] <;> simp [ι₁, comp_const]
    rw [Homotopy.mk'_h, Homotopy.uncurry_h, Homotopy.mk'_h, ← Category.assoc, e,
      ← uncurry_natural_left, yonedaEquiv.injective k₁, uncurry_curry]

end SSet.Homotopy
