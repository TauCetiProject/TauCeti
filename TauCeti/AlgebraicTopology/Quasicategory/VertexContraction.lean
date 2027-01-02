/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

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

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {S : SSet.{u}}

/-- A contraction from a vertex to the identity exhibits the vertex as initial
provided its component at that vertex is an equivalence. -/
theorem isInitialVertex_of_contraction_of_isEquivalence [S.Quasicategory] (s : S _⦋0⦌)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = const s) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hs : ((Homotopy.mk' H h₀ h₁).component s).IsEquivalence) :
    S.IsInitialVertex s := by
  rw [isInitialVertex_iff]
  intro n a ha
  obtain ⟨L, _, hL⟩ := Quasicategory.exists_ext_cylinder_boundary
    (const (X := Δ[n + 1]) s) (a ▷ Δ[1] ≫ H)
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const]) (by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 hs
      -- The specified cylinder edge is vertical over the first boundary vertex.
      have hv : (boundary.edgeZero n, stdSimplex.edge 1 0 1 (Fin.zero_le _)) =
          verticalEdge (boundary.vertex.{u} n 0) := by
        apply Prod.ext
        · exact (boundary.edgeZero_eq_yonedaEquiv_const n).trans
            ((σ_zero_eq_yonedaEquiv_const _).symm.trans (verticalEdge_fst _).symm)
        · exact (verticalEdge_snd _).symm
      rw [Homotopy.component_edge, Edge.mk'_edge, hv, NatTrans.comp_app_apply,
        whiskerRight_app_verticalEdge, ha, ← yonedaEquiv_lift_const_id,
        ← yonedaEquiv_comp]
      rfl)
  exact ⟨ι₁ ≫ L, by rw [← ι₁_comp_assoc, hL, ι₁_comp_assoc, h₁, Category.comp_id]⟩

/-- A contraction from a vertex to the identity that fixes the vertex exhibits
it as initial in a quasicategory. -/
theorem isInitialVertex_of_contraction [S.Quasicategory] (s : S _⦋0⦌)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = const s) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hs : lift (const s) (𝟙 Δ[1]) ≫ H = const s) :
    S.IsInitialVertex s := by
  apply isInitialVertex_of_contraction_of_isEquivalence s H h₀ h₁
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id s)
  rw [Homotopy.component_edge, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  exact congrArg yonedaEquiv hs.symm

/-- The apex of a cone over the identity diagram is initial when each of its
endomorphisms is an equivalence. -/
theorem isInitialVertex_of_cone_of_isEquivalence [S.Quasicategory]
    (v : join Δ[0] S ⟶ S) (hv : join.inr _ _ ≫ v = 𝟙 S)
    (s : S _⦋0⦌) (hs : yonedaEquiv (join.inl _ _ ≫ v) = s)
    (h : ∀ e : Edge s s, e.IsEquivalence) : S.IsInitialVertex s := by
  have h₀ : ι₀ ≫ join.cylinderToCone S ≫ v = const s := by
    rw [join.ι₀_cylinderToCone_assoc, (Equiv.eq_symm_apply _).2 hs,
      yonedaEquiv_symm_zero, comp_const]
  have h₁ : ι₁ ≫ join.cylinderToCone S ≫ v = 𝟙 S := by
    rw [join.ι₁_cylinderToCone_assoc, hv]
  apply isInitialVertex_of_contraction_of_isEquivalence s _ h₀ h₁
  exact (Edge.isEquivalence_ofEq_iff (by simp [SimplexCategory.const_eq_id]) rfl).1
    (h _)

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
  · rw [Homotopy.op_h]
    refine (lift_const_id_comp_opIso_inv_assoc s (opFunctor.map H)).trans ?_
    -- Products are pointwise, so the intermediate object `S.op ⊗ Δ[1].op` is
    -- definitionally `opFunctor.obj (S ⊗ Δ[1])`. Use the latter for functoriality.
    change ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (lift (const s) (𝟙 Δ[1]))) ≫
      opFunctor.map H = _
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
