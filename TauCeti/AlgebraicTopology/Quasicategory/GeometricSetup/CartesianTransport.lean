/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Cube
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Transport along Cartesian transformations

A Cartesian natural transformation pulls admissible edges back to admissible
edges. This applies in particular to a pointwise equivalence, including the
transformation obtained by changing an auxiliary parameter in a family that
sends all parameter edges to equivalences.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.Homotopy

variable {C A B K : SSet.{u}} {F G : A ⟶ C} {E : Set (C _⦋1⦌)}

/-- Membership in a geometric setup pulls back along a Cartesian transformation. -/
lemma IsCartesian.mem {H : Homotopy F G} (h : H.IsCartesian)
    (hE : IsGeometricSetup C E) (e : Δ[1] ⟶ A) (he : yonedaEquiv (e ≫ G) ∈ E) :
    yonedaEquiv (e ≫ F) ∈ E := by
  have ht : (square.edgeFst (e ▷ Δ[1] ≫ H.h) 1).edge ∈ E := by
    rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_one_eq_comp_ι₁,
      Category.id_comp, ι₁_comp_assoc, H.h₁]
    exact he
  have hu := hE.mem_of_isPullbackSquare (h e) ht
  rwa [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀,
    Category.id_comp, ι₀_comp_assoc, H.h₀] at hu

variable [Quasicategory C]

/-- Every pointwise equivalence is Cartesian. -/
theorem isCartesian_of_isEquivalence (H : Homotopy F G)
    (h : ∀ x : A _⦋0⦌, (Edge.mk' (H.h.app _ (verticalEdge x))).IsEquivalence) :
    H.IsCartesian := by
  intro e
  have he (j : Fin 2) :
      (square.edgeFst ((β_ _ _).hom ≫ e ▷ Δ[1] ≫ H.h) j).IsEquivalence := by
    rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeFst_flip_edge, square.edgeSnd_edge,
      ← Category.assoc, lift_whiskerRight, const_comp]
    rw [yonedaEquiv_comp, yonedaEquiv_lift_const_id]
    exact h _
  rw [← square.isPullbackSquare_flip_iff]
  exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (he 1)).2 (he 0)

/-- Varying the second coordinate of a pointwise invertible family gives a Cartesian
transformation, even when the parameter depends on the first coordinate. -/
theorem exists_isCartesian_lift {s : B ⊗ K ⟶ C}
    (hs : ∀ (b : B _⦋0⦌) (k : K _⦋1⦌), (Edge.mk' (s.app _ ((const b).app _ k, k))).IsEquivalence)
    (f : A ⟶ B) {u v : A ⟶ K} (H : Homotopy u v) :
    ∃ T : Homotopy (lift f u ≫ s) (lift f v ≫ s), T.IsCartesian := by
  let T : Homotopy (lift f u ≫ s) (lift f v ≫ s) :=
    .mk' (lift (fst _ _ ≫ f) H.h ≫ s)
      (by rw [comp_lift_assoc, H.h₀, ι₀_fst_assoc])
      (by rw [comp_lift_assoc, H.h₁, ι₁_fst_assoc])
  refine ⟨T, T.isCartesian_of_isEquivalence fun a ↦ ?_⟩
  change (Edge.mk' (s.app _ (f.app _ ((verticalEdge a).1),
    H.h.app _ (verticalEdge a)))).IsEquivalence
  rw [verticalEdge_fst, σ_naturality_apply]
  have hc (x : B _⦋0⦌) (k : K _⦋1⦌) : B.σ 0 x = (const x).app _ k := by
    rw [σ_zero_eq_yonedaEquiv_const]
    rfl
  rw [hc _ (H.h.app _ (verticalEdge a))]
  exact hs _ _

end SSet.Homotopy
