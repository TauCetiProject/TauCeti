/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Op

/-!
# Cones are weakly contractible

The left cone `Δ[0] ⋆ S` and the right cone `S ⋆ Δ[0]` on a simplicial set `S` are weakly
contractible (`SSet.join.isWeaklyContractible_stdSimplex_zero_join`,
`SSet.join.isWeaklyContractible_join_stdSimplex_zero`). More generally, a simplicial set `S` is
weakly contractible as soon as its identity extends to the cone `Δ[0] ⋆ S`
(`SSet.IsWeaklyContractible.of_stdSimplex_zero_join_extension`), because the cylinder `S ⊗ Δ[1]`
maps to the cone: the extension gives a homotopy from a constant map to the identity. Dually, it is
enough that the identity extends to the cone `S ⋆ Δ[0]`
(`SSet.IsWeaklyContractible.of_join_stdSimplex_zero_extension`). No finiteness and no horn filling
condition on `S` is needed.

## References

* J. Lurie, *Higher Topos Theory*, Section 1.2.8.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {S : SSet.{u}}

/-- A simplicial set `S` whose identity extends to the cone `Δ[0] ⋆ S` is weakly contractible: the
extension contracts `S` to the image of the cone point. -/
theorem IsWeaklyContractible.of_stdSimplex_zero_join_extension (T : join Δ[0] S ⟶ S)
    (hT : join.inr Δ[0] S ≫ T = 𝟙 S) : IsWeaklyContractible S := by
  let v := join.inl Δ[0] S ≫ T
  refine .of_homotopy (x := yonedaEquiv v) (Homotopy.mk' (join.cylinderToCone S ≫ T) ?_ ?_)
  · rw [join.ι₀_cylinderToCone_assoc]
    have hv := eq_const_yonedaEquiv v
    exact (congrArg (stdSimplex.isTerminalObj₀.from S ≫ ·) hv).trans (comp_const _ _)
  · rw [join.ι₁_cylinderToCone_assoc, hT]

/-- A simplicial set `S` whose identity extends to the cone `S ⋆ Δ[0]` is weakly contractible. This
is the dual of `SSet.IsWeaklyContractible.of_stdSimplex_zero_join_extension`. -/
theorem IsWeaklyContractible.of_join_stdSimplex_zero_extension (T : join S Δ[0] ⟶ S)
    (hT : join.inl S Δ[0] ≫ T = 𝟙 S) : IsWeaklyContractible S := by
  refine (isWeaklyContractible_op_iff S).1 (.of_stdSimplex_zero_join_extension
    (join.map (stdSimplex.opIso ⦋0⦌).inv (𝟙 _) ≫ (join.opIso S Δ[0]).inv ≫ opFunctor.map T) ?_)
  have h : join.inr _ _ ≫ (join.opIso S Δ[0]).inv = opFunctor.map (join.inl S Δ[0]) := by
    rw [Iso.comp_inv_eq, join.opFunctor_map_inl_comp_opIso_hom]
  rw [join.inr_map_assoc, Category.id_comp, reassoc_of% h, ← Functor.map_comp, hT]
  exact opFunctor.map_id S

namespace join

variable (S)

/-- The left cone `Δ[0] ⋆ S` is weakly contractible. -/
instance isWeaklyContractible_stdSimplex_zero_join :
    IsWeaklyContractible (join Δ[0] S) := by
  -- Collapse the first two vertices of `Δ[0] ⋆ (Δ[0] ⋆ S)`.
  refine .of_stdSimplex_zero_join_extension ((associator Δ[0] Δ[0] S).inv ≫
    map (stdSimplex.isTerminalObj₀.from _) (𝟙 S)) ?_
  rw [inr_associator_inv_assoc, ← map_comp, stdSimplex.isTerminalObj₀.hom_ext (inr _ _ ≫ _) (𝟙 _),
    Category.id_comp, map_id]

/-- The right cone `S ⋆ Δ[0]` is weakly contractible. -/
instance isWeaklyContractible_join_stdSimplex_zero :
    IsWeaklyContractible (join S Δ[0]) :=
  let e : join Δ[0] S.op ≅ join (Δ[0] : SSet.{u}).op S.op :=
    { hom := map (stdSimplex.opIso ⦋0⦌).inv (𝟙 _)
      inv := map (stdSimplex.opIso ⦋0⦌).hom (𝟙 _)
      hom_inv_id := by simp [← map_comp]
      inv_hom_id := by simp [← map_comp] }
  (isWeaklyContractible_op_iff _).1 (.of_iso (e ≪≫ (opIso S Δ[0]).symm))

end join

end SSet
