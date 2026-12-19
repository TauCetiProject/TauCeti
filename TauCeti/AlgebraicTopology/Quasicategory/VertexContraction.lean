/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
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

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {S : SSet.{u}}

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

namespace coslice

variable {C : SSet.{u}}

/-- The degenerate edge at a vertex `y` of `C`, viewed as a vertex of the coslice `C_{y/}`. -/
noncomputable def idVertex (y : C _⦋0⦌) : (coslice (const y : Δ[0] ⟶ C)) _⦋0⦌ :=
  objEquiv.symm ⟨const y, comp_const _ _⟩

@[simp↓]
lemma π_idVertex (y : C _⦋0⦌) : (π (const y : Δ[0] ⟶ C)).app _ (idVertex y) = y := by
  rw [π_app, idVertex, Equiv.apply_symm_apply, comp_const, yonedaEquiv_const]

/-- Postcomposition takes the identity edge to the identity of the image vertex. -/
@[simp]
lemma map_idVertex {D : SSet.{u}} (F : C ⟶ D) (y : C _⦋0⦌)
    (h : 𝟙 Δ[0] ≫ const y ≫ F = const (F.app _ y)) :
    (map (𝟙 Δ[0]) F h).app _ (idVertex y) = idVertex (F.app _ y) := by
  apply objEquiv.injective
  ext1
  rw [objEquiv_map_app_coe, idVertex, idVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    join.map_id, Category.id_comp, const_comp]

/-- The identity edge is initial in the coslice under its source (HTT 1.2.12.5). -/
lemma isInitialVertex_idVertex [C.Quasicategory] (y : C _⦋0⦌) :
    (coslice (const y : Δ[0] ⟶ C)).IsInitialVertex (idVertex y) := by
  have h : 𝟙 Δ[0] ≫ const y ≫ 𝟙 C = yonedaEquiv.symm y := by
    rw [Category.comp_id, Category.id_comp, yonedaEquiv_symm_zero]
  let e := asIso (coslice.map (𝟙 Δ[0]) (𝟙 C) h) ≪≫ cosliceModelIso y
  have he : e.hom.app _ (idVertex y) = cosliceModelVertex y := by
    apply Subtype.ext
    dsimp only [e, Iso.trans_hom, asIso_hom, NatTrans.comp_app, types_comp_apply]
    rw [cosliceModelIso_hom_app_val, objEquiv_map_app_coe, idVertex,
      Equiv.apply_symm_apply, Category.comp_id, comp_const, comp_const,
      ← σ_zero_eq_yonedaEquiv_const, cosliceModelVertex_val]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map f.op y)
      (Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const _ _ 0))
  rw [← isInitialVertex_iff_of_iso e, he]
  exact isInitialVertex_cosliceModelVertex y

end coslice

end SSet
