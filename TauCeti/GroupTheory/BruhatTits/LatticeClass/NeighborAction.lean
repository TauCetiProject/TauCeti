/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree

/-!
# Linear automorphisms on the neighbors of a lattice class

Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`.
For a full lattice `L` in a `K`-vector space, the neighbors of its class correspond to
proper nonzero subspaces of `κ ⊗[O] L`. This lets us test whether an automorphism
preserving `L` fixes a neighbor by checking a subspace of the reduction.

## Main results

* `TauCeti.LatticeClass.coe_neighborSubspaceEquiv_smul`: if `g` takes `L` to `L'` and `y` to `y'`,
  its reduction carries the subspace of `y` onto that of `y'`.
* `TauCeti.LatticeClass.smul_eq_iff_map_neighborSubspaceEquiv_eq`: if `g` takes `L` to `L'`, the
  equality of the transported subspace with that of `y'` characterizes `g • y = y'` on classes.
* `TauCeti.LatticeClass.smul_eq_self_iff_map_neighborSubspaceEquiv_eq`: if `g` preserves `L`,
  it fixes a neighbor exactly when the corresponding subspace is invariant.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §§1.9 and 2.11, pp. 268 and 283.
* `TauCeti.LatticeClass.graph_adj_smul_iff` and `TauCeti.LatticeClass.neighborSubspaceEquiv`
  give the action on classes and the correspondence with subspaces.
* OpenAI Codex assisted with the formalization.
-/

public section

open scoped Pointwise
open IsLocalRing (ResidueField)

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O] {L L' : fullLattices O K V}

/-- If `g` sends the full lattice `L` to `L'` and the neighbor `y` to `y'`, then the
subspace of `y'` is the image of the subspace of `y` under the reduction of the restriction
of `g` to `L`. -/
theorem coe_neighborSubspaceEquiv_smul (g : V ≃ₗ[K] V) (h : g • L = L')
    (y : (graph O K V).neighborSet (mk L)) (y' : (graph O K V).neighborSet (mk L'))
    (hy : g • y.val = y'.val) :
    (neighborSubspaceEquiv L' y').val = (neighborSubspaceEquiv L y).val.map
      (((g.restrictScalars O).ofSubmodules L L'
        (fullLattices.map_restrictScalars_eq_of_smul_eq g h)).baseChange O
          (ResidueField O) _ _).toLinearMap := by
  rw [coe_neighborSubspaceEquiv_apply, coe_neighborSubspaceEquiv_apply]
  refine Submodule.iccOrderIsoResidueSubmodule_map (g.restrictScalars O)
    (fullLattices.map_restrictScalars_eq_of_smul_eq g h) _ _ ?_
  rw [LinearEquiv.restrictScalars_toLinearMap]
  exact coe_neighborEquiv_smul g h y y' hy

/-- If `g` sends the full lattice `L` to `L'`, it sends the neighbor `y` to `y'` exactly when
the reduction of its restriction to `L` maps the subspace of `y` onto that of `y'`. -/
theorem smul_eq_iff_map_neighborSubspaceEquiv_eq (g : V ≃ₗ[K] V) (h : g • L = L')
    (y : (graph O K V).neighborSet (mk L)) (y' : (graph O K V).neighborSet (mk L')) :
    g • y.val = y'.val ↔ (neighborSubspaceEquiv L y).val.map
      (((g.restrictScalars O).ofSubmodules L L'
        (fullLattices.map_restrictScalars_eq_of_smul_eq g h)).baseChange O
          (ResidueField O) _ _).toLinearMap = (neighborSubspaceEquiv L' y').val := by
  let z : (graph O K V).neighborSet (mk L') := ⟨g • y.val, by
    have hg : g • mk L = mk L' := (smul_mk g L).trans (congrArg mk h)
    simpa only [SimpleGraph.mem_neighborSet, hg] using (graph_adj_smul_iff g).2 y.property⟩
  rw [← coe_neighborSubspaceEquiv_smul g h y z rfl]
  exact ⟨fun hy => congrArg (fun w => (neighborSubspaceEquiv L' w).val) (Subtype.ext hy),
    fun hy => congrArg Subtype.val ((neighborSubspaceEquiv L').injective (Subtype.ext hy))⟩

/-- If `g` preserves the full lattice `L`, it fixes the neighbor `y` exactly when the
reduction of its restriction to `L` maps the subspace of `y` onto itself. -/
theorem smul_eq_self_iff_map_neighborSubspaceEquiv_eq (g : V ≃ₗ[K] V) (h : g • L = L)
    (y : (graph O K V).neighborSet (mk L)) :
    g • y.val = y.val ↔ (neighborSubspaceEquiv L y).val.map
      (((g.restrictScalars O).ofSubmodules L L
        (fullLattices.map_restrictScalars_eq_of_smul_eq g h)).baseChange O
          (ResidueField O) _ _).toLinearMap = (neighborSubspaceEquiv L y).val :=
  smul_eq_iff_map_neighborSubspaceEquiv_eq g h y y

end TauCeti.LatticeClass
