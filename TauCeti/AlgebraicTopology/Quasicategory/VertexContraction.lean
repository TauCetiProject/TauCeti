/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized

/-!
# Initial and terminal vertices from contractions

A contraction of a quasicategory to a vertex that fixes the vertex exhibits
it as terminal. A contraction in the reverse direction exhibits it as initial.
Applying these criteria to the cone models shows that the identity is terminal
in the slice and initial in the coslice.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.12, initial and final objects.
* J. Lurie, *Kerodon*, Proposition 4.7.3.20, the identity in the slice.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  Simplicial Opposite

universe u

namespace SSet

variable {E S : SSet.{u}}

/-- The edge over the first vertex of the simplex boundary is degenerate. -/
lemma boundary.edgeZero_eq_yonedaEquiv_const (n : ℕ) :
    boundary.edgeZero.{u} n = yonedaEquiv (const (boundary.vertex n 0)) := by
  apply Subtype.ext
  rw [boundary.edgeZero_val]
  -- The inclusion of the boundary acts by projection from the subtype.
  change _ = ∂Δ[n + 1].ι.app _ (yonedaEquiv (const (boundary.vertex n 0)))
  rw [← yonedaEquiv_comp, const_comp]
  -- Projecting the chosen vertex lets us use its value in the standard simplex.
  change _ = yonedaEquiv (const (boundary.vertex n 0).val)
  rw [boundary.vertex_val]
  exact stdSimplex.ext _ _ fun _ ↦ rfl

/-- A contraction from a vertex to the identity that fixes the vertex exhibits
it as initial in a quasicategory. -/
theorem isInitialVertex_of_contraction [S.Quasicategory] (s : S _⦋0⦌)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = const s) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hs : lift (const s) (𝟙 Δ[1]) ≫ H = const s) :
    S.IsInitialVertex s := by
  rw [isInitialVertex_iff]
  intro n a ha
  obtain ⟨L, _, hL⟩ := Quasicategory.exists_ext_cylinder_boundary
    (const (X := Δ[n + 1]) s) (a ▷ Δ[1] ≫ H)
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const]) (by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id s)
      -- The specified cylinder edge is vertical over the first boundary vertex.
      have hv : (boundary.edgeZero n, stdSimplex.edge 1 0 1 (Fin.zero_le _)) =
          verticalEdge (boundary.vertex.{u} n 0) := by
        apply Prod.ext
        · exact (boundary.edgeZero_eq_yonedaEquiv_const n).trans
            ((σ_zero_eq_yonedaEquiv_const _).symm.trans (verticalEdge_fst _).symm)
        · exact (verticalEdge_snd _).symm
      rw [Edge.mk'_edge, Edge.id_edge, σ_zero_eq_yonedaEquiv_const, hv, NatTrans.comp_app_apply,
        whiskerRight_app_verticalEdge, ha, ← yonedaEquiv_lift_const_id,
        ← yonedaEquiv_comp, hs])
  exact ⟨ι₁ ≫ L, by rw [← ι₁_comp_assoc, hL, ι₁_comp_assoc, h₁, Category.comp_id]⟩

/-- Taking opposites sends a constant map to the corresponding constant map. -/
lemma opFunctor_map_const (s : S _⦋0⦌) :
    opFunctor.map (const s : E ⟶ S) = (const (S.opObjEquiv.symm s) : E.op ⟶ S.op) := by
  -- Reversal fixes the unique simplex operator to the zero-simplex.
  ext n x
  rfl

/-- Reversing the interval carries the vertical cylinder at a vertex to its opposite. -/
lemma lift_const_id_comp_opIso_inv (s : S _⦋0⦌) :
    lift (const (S.opObjEquiv.symm s)) (𝟙 Δ[1]) ≫ S.op ◁ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (lift (const s) (𝟙 Δ[1])) := by
  -- Opposite and the cylinder product are computed pointwise on simplices.
  ext n x <;> rfl

/-- Dually, a contraction to a vertex that fixes the vertex exhibits it as terminal. -/
theorem isTerminalVertex_of_contraction [S.Quasicategory] (s : S _⦋0⦌)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = 𝟙 _) (h₁ : ι₁ ≫ H = const s)
    (hs : lift (const s) (𝟙 Δ[1]) ≫ H = const s) :
    S.IsTerminalVertex s := by
  rw [← isInitialVertex_op_iff]
  let contraction := SSet.Homotopy.mk' H h₀ h₁
  refine isInitialVertex_of_contraction _ contraction.op.h ?_ ?_ ?_
  · rw [contraction.op.h₀, opFunctor_map_const]
  · rw [contraction.op.h₁, opFunctor.map_id]
  · -- The cylinder of an opposite is pointwise the opposite of the cylinder.
    rw [Homotopy.op_h]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ opFunctor.map H) (lift_const_id_comp_opIso_inv s)).trans ?_
    rw [Category.assoc, ← Functor.map_comp, hs, opFunctor_map_const, comp_const]

/-- The identity of a vertex is terminal in its slice. -/
theorem isTerminalVertex_sliceModelVertex [S.Quasicategory] (s : S _⦋0⦌) :
    (sliceModel S s : SSet).IsTerminalVertex (sliceModelVertex s) := by
  have := quasicategory_of_innerFibration (sliceModelπ S s)
  exact isTerminalVertex_of_contraction _ (sliceModelContraction s)
    (ι₀_sliceModelContraction s) (ι₁_sliceModelContraction s)
    (lift_const_sliceModelVertex_sliceModelContraction s _)

/-- The identity of a vertex is initial in its coslice. -/
theorem isInitialVertex_cosliceModelVertex [S.Quasicategory] (s : S _⦋0⦌) :
    (cosliceModel S s : SSet).IsInitialVertex (cosliceModelVertex s) := by
  have := quasicategory_of_innerFibration (cosliceModelπ S s)
  exact isInitialVertex_of_contraction _ (cosliceModelContraction s)
    (ι₀_cosliceModelContraction s) (ι₁_cosliceModelContraction s)
    (lift_const_cosliceModelVertex_cosliceModelContraction s _)

end SSet
