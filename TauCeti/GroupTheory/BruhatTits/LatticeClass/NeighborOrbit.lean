/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.VertexType
import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Orbits of neighbors of a lattice class

Let `O` be a discrete valuation ring with fraction field `K`. For a full lattice `L` in a
`K`-vector space `V`, we classify the neighbors of its homothety class under the stabilizer
of `L` in the group of `K`-linear automorphisms of `V`.

## Main result

* `TauCeti.LatticeClass.type_eq_iff_exists_smul_eq_of_neighbor`: two neighbors of the class
  of `L` lie in the same orbit under this stabilizer exactly when their types relative to `L`
  coincide.

## References

* `TauCeti.LatticeClass.neighborEquiv` and `TauCeti.LatticeClass.type_mk` give the representatives
  of neighbors and their types.
* `Submodule.exists_basis_latticeElementaryDivisors` gives bases adapted to a pair of lattices.
* `Module.Basis.span_range_map_coe` and `Module.Basis.span_range_coe` identify the spans
  of the mapped and target bases.
* OpenAI Codex assisted with the formalization.
-/

public section

open scoped Pointwise
open IsLocalRing (maximalIdeal)
open Module Submodule

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- For a full lattice `M` with `𝔪 L < M ≤ L`, the elementary divisors of
`(L, M)` consist of as many ones as the value of the type of `[M]` relative to `L`,
with zeros in the remaining positions. -/
private theorem latticeElementaryDivisors_eq_of_lt_of_le (L M : fullLattices O K V)
    (h₁ : maximalIdeal O • L.val < M.val) (h₂ : M.val ≤ L.val) :
    L.val.latticeElementaryDivisors K M.val =
      Multiset.replicate (type L (mk M)).val 1 +
        Multiset.replicate (finrank K V - (type L (mk M)).val) 0 := by
  -- The only entries are zero and one. Their multiplicities determine the multiset.
  let D := L.val.latticeElementaryDivisors K M.val
  let k := D.count 1
  let d := (D.filter (· ≠ 1)).card
  have hD : L.val.latticeElementaryDivisors K M.val =
      Multiset.replicate k 1 + Multiset.replicate d 0 := by
    have hzero : D.filter (· ≠ 1) = Multiset.replicate d 0 := by
      apply Multiset.eq_replicate_card.mpr
      intro a ha
      obtain ⟨haD, ha₁⟩ := Multiset.mem_filter.mp ha
      have hlo := (forall_latticeElementaryDivisors_nonneg_iff K).mpr h₂ a haD
      have hhi := (forall_latticeElementaryDivisors_le_one_iff K).mpr h₁.le a haD
      omega
    rw [← hzero, ← Multiset.filter_eq' D 1, Multiset.filter_add_not]
  have hcard : k + d = finrank K V := by
    have hc := card_latticeElementaryDivisors (K := K) (L := L.val) (M := M.val)
    rw [hD, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hc
    exact hc
  have hk : k < finrank K V := by
    have hd : d ≠ 0 := by
      intro hd
      apply h₁.ne
      symm
      apply (latticeElementaryDivisors_eq_replicate_one_iff (K := K) (L := L.val) (M := M.val)).mp
      rw [hD, ← hcard, hd]
      simp only [Multiset.replicate_zero, add_zero]
    omega
  have htype : (type L (mk M)).val = k := by
    rw [type_mk, lengthIndex_eq_sum_latticeElementaryDivisors K, hD]
    simpa only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_one, mul_zero,
      add_zero, Int.cast_natCast] using ZMod.val_natCast_of_lt hk
  rw [hD, htype, ← hcard, Nat.add_sub_cancel_left]

/-- If two full lattices `M` and `N` have equal elementary divisors relative to `L`,
a linear automorphism fixing `L` sends `M` to `N`. -/
private theorem exists_smul_eq_of_latticeElementaryDivisors_eq (L M N : fullLattices O K V)
    (hD : L.val.latticeElementaryDivisors K M.val = L.val.latticeElementaryDivisors K N.val) :
    ∃ g : V ≃ₗ[K] V, g • L = L ∧ g • M = N := by
  -- Use the same ordered exponents in both adapted bases.
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨a, bₓ, cₓ, -, ha, hx⟩ :=
    L.val.exists_basis_latticeElementaryDivisors M.val ht (K := K)
  obtain ⟨bᵧ, cᵧ, hy⟩ :=
    exists_basis_of_latticeElementaryDivisors_eq ht (hD.symm.trans ha)
  have := IsLattice.free K L.val
  let e := bₓ.equiv bᵧ (Equiv.refl _)
  let g := LinearEquiv.extendOfIsFullLattice (K := K) e
  refine ⟨g, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [fullLattices.val_linearEquiv_smul_eq_map]
    exact LinearEquiv.extendOfIsFullLattice_map e
  · rw [fullLattices.val_linearEquiv_smul_eq_map,
      ← cₓ.span_range_map_coe (g.toLinearMap.restrictScalars O), ← cᵧ.span_range_coe]
    refine congrArg (fun w => span O (Set.range w)) (funext fun i => ?_)
    rw [LinearMap.restrictScalars_apply, hx, hy, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.map_smul, LinearEquiv.extendOfIsFullLattice_apply e (bₓ i),
      Basis.equiv_apply, Equiv.refl_apply]

/-- Two neighbors `x` and `y` of the class of a full lattice `L` have equal types relative
to `L` exactly when a linear automorphism preserving `L` sends `x` to `y`. -/
theorem type_eq_iff_exists_smul_eq_of_neighbor (L : fullLattices O K V)
    (x y : (graph O K V).neighborSet (mk L)) :
    type L x.val = type L y.val ↔ ∃ g : V ≃ₗ[K] V, g • L = L ∧ g • x.val = y.val := by
  refine ⟨fun h => ?_, fun ⟨g, hg, hxy⟩ => ?_⟩
  · let M (z : (graph O K V).neighborSet (mk L)) : fullLattices O K V :=
      ⟨(neighborEquiv L z).val, mem_fullLattices.mpr
        (IsFullLattice.of_maximalIdeal_smul_le K (neighborEquiv L z).property.1.le
          (neighborEquiv L z).property.2.le)⟩
    have hmk (z : (graph O K V).neighborSet (mk L)) : mk (M z) = z.val :=
      mk_neighborEquiv_apply L z
    have hdiv (z : (graph O K V).neighborSet (mk L)) :=
      latticeElementaryDivisors_eq_of_lt_of_le L (M z) (neighborEquiv L z).property.1
        (neighborEquiv L z).property.2.le
    have hD : L.val.latticeElementaryDivisors K (M x).val =
        L.val.latticeElementaryDivisors K (M y).val := by
      rw [hdiv x, hdiv y, hmk x, hmk y, h]
    obtain ⟨g, hg, hM⟩ := exists_smul_eq_of_latticeElementaryDivisors_eq L (M x) (M y) hD
    refine ⟨g, hg, ?_⟩
    rw [← hmk x, ← hmk y, smul_mk, hM]
  · rw [← hxy]
    symm
    rw [type_smul_eq_iff, ← type_smul_mk_self L g, smul_mk, hg, type_mk_self]

end TauCeti.LatticeClass
