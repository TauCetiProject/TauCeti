/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Vertex slices are weakly contractible

The slice and coslice of any simplicial set at a vertex are weakly contractible
(`SSet.slice.isWeaklyContractible_const`, `SSet.coslice.isWeaklyContractible_const`).
The coslice contracts to the degenerate edge at its base vertex: collapsing the first two
vertices of the iterated cone gives a cone on the coslice whose restriction is the identity.
The slice result follows by opposition. No horn-filling assumption is needed.

## References

* J. Lurie, *Higher Topos Theory*, Section 1.2.9.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

variable {C : SSet.{u}}

namespace coslice

/-- The coslice of a simplicial set under a vertex is weakly contractible. -/
instance isWeaklyContractible_const (x : C _⦋0⦌) :
    IsWeaklyContractible (coslice (const x : Δ[0] ⟶ C)) := by
  let S := coslice (const x : Δ[0] ⟶ C)
  let ε := (homEquiv (𝟙 S)).val
  let d := stdSimplex.isTerminalObj₀.{u}.from (join Δ[0] Δ[0])
  have hd : join.inl Δ[0] Δ[0] ≫ d = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Collapse the first two vertices of `Δ[0] ⋆ (Δ[0] ⋆ S)` to obtain a cone on `S`.
  let T : join Δ[0] S ⟶ S := homEquiv.symm
    ⟨(join.associator Δ[0] Δ[0] S).inv ≫ join.map d (𝟙 S) ≫ ε, by
      rw [join.inl_associator_inv_assoc, join.inl_map_assoc, ← Category.assoc, hd,
        Category.id_comp]
      exact (homEquiv (𝟙 S)).property⟩
  have hT : join.inr Δ[0] S ≫ T = 𝟙 S := by
    apply hom_ext
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
    have ha : join.map (𝟙 Δ[0]) (join.inr Δ[0] S) ≫ (join.associator Δ[0] Δ[0] S).inv =
        join.map (join.inl Δ[0] Δ[0]) (𝟙 S) := by
      rw [Iso.comp_inv_eq, join.map_inl_id_associator_hom]
    rw [← Category.assoc, ha, ← join.map_comp_assoc, hd, Category.id_comp, join.map_id,
      Category.id_comp]
  let v := join.inl Δ[0] S ≫ T
  refine IsWeaklyContractible.of_homotopy (x := yonedaEquiv v)
    (Homotopy.mk' (join.cylinderToCone S ≫ T) ?_ ?_)
  · rw [join.ι₀_cylinderToCone_assoc]
    have hv : v = const (yonedaEquiv v) := by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact (congrArg (stdSimplex.isTerminalObj₀.from S ≫ ·) hv).trans (comp_const _ _)
  · rw [join.ι₁_cylinderToCone_assoc, hT]

end coslice

namespace slice

/-- The slice of a simplicial set over a vertex is weakly contractible. -/
instance isWeaklyContractible_const (x : C _⦋0⦌) :
    IsWeaklyContractible (slice (const x : Δ[0] ⟶ C)) := by
  let p : Δ[0] ⟶ C := const x
  let q : Δ[0] ⟶ C.op := const (C.opObjEquiv.symm x)
  let e : coslice q ≅ (slice p).op := (coslice.opSliceIso q) ≪≫
    opFunctor.mapIso (asIso (slice.map (stdSimplex.opIso ⦋0⦌).inv
      (opFunctorCompOpFunctorIso.hom.app C) (by
        dsimp only [q]
        rw [← yonedaEquiv_symm_zero, ← Category.assoc,
          stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm, yonedaEquiv_symm_comp]
        simp [p])))
  exact (isWeaklyContractible_op_iff _).1 (IsWeaklyContractible.of_iso e)

end slice

end SSet
