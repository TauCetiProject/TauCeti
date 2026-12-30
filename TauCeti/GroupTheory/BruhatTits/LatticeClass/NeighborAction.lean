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

* `TauCeti.LatticeClass.coe_neighborEquiv_smul`: if a linear automorphism `g` sends
  `L` to `L'`, the representative of the translated neighbor is the image of the
  original representative under `g`.
* `TauCeti.LatticeClass.neighborSubspaceEquiv_smul`: under the same hypothesis the
  corresponding subspace is the image under the reduction of `g : L ≃ L'`.
* `TauCeti.LatticeClass.smul_eq_self_iff_neighborSubspaceEquiv`: if `g` preserves
  `L`, it fixes a neighbor exactly when the corresponding subspace is invariant.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §§1.9 and 2.11, pp. 268 and 283.
* `TauCeti.LatticeClass.graph_adj_smul_iff` and `TauCeti.LatticeClass.neighborSubspaceEquiv`
  give the action on classes and the correspondence with subspaces.
* OpenAI Codex assisted with the formalization.
-/

public section

open scoped Pointwise TensorProduct
open IsLocalRing (maximalIdeal ResidueField)

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O] {L L' : fullLattices O K V}

/-- If `g` sends the full lattice `L` to `L'` and the neighbor `y` to `y'`, then the
representative of `y'` between `𝔪 L'` and `L'` is the image under `g` of the representative
of `y` between `𝔪 L` and `L`. -/
theorem coe_neighborEquiv_smul (g : V ≃ₗ[K] V) (h : g • L = L')
    (y : (graph O K V).neighborSet (mk L)) (y' : (graph O K V).neighborSet (mk L'))
    (hy : g • y.val = y'.val) :
    (neighborEquiv L' y' : Submodule O V) =
      (neighborEquiv L y : Submodule O V).map ((g : V →ₗ[K] V).restrictScalars O) := by
  let M : fullLattices O K V := ⟨neighborEquiv L y, mem_fullLattices.2
    (Submodule.IsFullLattice.of_maximalIdeal_smul_le K (neighborEquiv L y).property.1.le
      (neighborEquiv L y).property.2.le)⟩
  have h₁ : maximalIdeal O • (L' : Submodule O V) < (g • M : fullLattices O K V) := by
    rw [← h, fullLattices.val_linearEquiv_smul, fullLattices.val_linearEquiv_smul,
      Submodule.ideal_smul_pointwise_smul, Submodule.pointwise_smul_lt_pointwise_smul_iff]
    exact (neighborEquiv L y).property.1
  have h₂ : ((g • M : fullLattices O K V) : Submodule O V) < L' := by
    rw [← h, fullLattices.val_linearEquiv_smul, fullLattices.val_linearEquiv_smul,
      Submodule.pointwise_smul_lt_pointwise_smul_iff]
    exact (neighborEquiv L y).property.2
  have hy' : y' = ⟨mk (g • M), graph_adj_mk_of_lt h₁ h₂⟩ := by
    have hM : mk M = y.val := mk_neighborEquiv_apply L y
    apply Subtype.ext
    exact hy.symm.trans ((congrArg (g • ·) hM.symm).trans (smul_mk g M))
  rw [hy', coe_neighborEquiv_mk h₁ h₂, fullLattices.val_linearEquiv_smul_eq_map]

/-- If `g` sends the full lattice `L` to `L'` and the neighbor `y` to `y'`, then the
subspace of `y'` is the image of the subspace of `y` under the reduction of `g` restricted
to `L`. -/
theorem neighborSubspaceEquiv_smul (g : V ≃ₗ[K] V) (h : g • L = L')
    (y : (graph O K V).neighborSet (mk L)) (y' : (graph O K V).neighborSet (mk L'))
    (hy : g • y.val = y'.val) :
    (neighborSubspaceEquiv L' y').val = (neighborSubspaceEquiv L y).val.map
      (((g.restrictScalars O).ofSubmodules L L'
        ((fullLattices.val_linearEquiv_smul_eq_map g L).symm.trans
          (congrArg Subtype.val h))).baseChange O (ResidueField O) _ _).toLinearMap := by
  ext z
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective O (L' : Submodule O V) (ResidueField O)
    IsLocalRing.residue_surjective z
  rw [TensorProduct.mk_apply, Submodule.mem_map_equiv, LinearEquiv.baseChange_symm_tmul]
  rw [one_tmul_mem_neighborSubspaceEquiv_iff, one_tmul_mem_neighborSubspaceEquiv_iff,
    coe_neighborEquiv_smul g h y y' hy]
  have hmap : (L : Submodule O V).map (g.restrictScalars O).toLinearMap = L' :=
    (fullLattices.val_linearEquiv_smul_eq_map g L).symm.trans (congrArg Subtype.val h)
  calc
    _ ↔ (g.restrictScalars O).symm x ∈ (neighborEquiv L y : Submodule O V) :=
      Submodule.mem_map_equiv _ (e := g.restrictScalars O)
    _ ↔ _ := Iff.of_eq (congrArg (· ∈ (neighborEquiv L y : Submodule O V))
      (LinearEquiv.ofSubmodules_symm_apply (g.restrictScalars O) hmap x).symm)

/-- If `g` preserves the full lattice `L`, it fixes the neighbor `y` exactly when the
reduction of its restriction to `L` maps the subspace of `y` onto itself. -/
theorem smul_eq_self_iff_neighborSubspaceEquiv (g : V ≃ₗ[K] V) (h : g • L = L)
    (y : (graph O K V).neighborSet (mk L)) :
    g • y.val = y.val ↔ (neighborSubspaceEquiv L y).val.map
      (((g.restrictScalars O).ofSubmodules L L
        ((fullLattices.val_linearEquiv_smul_eq_map g L).symm.trans
          (congrArg Subtype.val h))).baseChange O (ResidueField O) _ _).toLinearMap =
      (neighborSubspaceEquiv L y).val := by
  let y' : (graph O K V).neighborSet (mk L) := ⟨g • y.val, by
    have hg : g • mk L = mk L := (smul_mk g L).trans (congrArg mk h)
    simpa only [SimpleGraph.mem_neighborSet, hg] using (graph_adj_smul_iff g).2 y.property⟩
  rw [← neighborSubspaceEquiv_smul g h y y' (by exact Eq.refl _)]
  exact ⟨fun hy => congrArg (fun z => (neighborSubspaceEquiv L z).val) (Subtype.ext hy),
    fun hy => congrArg Subtype.val ((neighborSubspaceEquiv L).injective (Subtype.ext hy))⟩

end TauCeti.LatticeClass
