/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.Lattice.ValuationRing

/-!
# Neighbours with complementary residue subspaces

Two segments of lattice classes with a common initial vertex can be described using the
same decomposition of the initial lattice when the two residue subspaces are complementary.

## Main result

* `TauCeti.LatticeClass.exists_compl_of_isCompl_neighborSubspace`: for a full lattice `L` over
  a discrete valuation ring and two neighbours of its class with complementary residue
  subspaces, there are disjoint submodules `A` and `B` with sum `L`. The two representatives
  are `A ⊔ 𝔪 L` and `B ⊔ 𝔪 L`, where `𝔪` is the maximal ideal.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), §§1.1–1.5, for the lattice chain model.
* `TauCeti.LatticeClass.neighborSubspaceEquiv` for the description of neighbours.
* `IsLocalRing.span_eq_top_of_tmul_eq_basis` and `Module.IsLocalRing.linearIndependent_of_flat`
  for lifting a basis of the reduction.
-/

public section

open scoped TensorProduct
open IsLocalRing (maximalIdeal ResidueField)
open Module Submodule

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- For two neighbours of the class of a full lattice `L` with complementary residue subspaces,
there are disjoint submodules summing to `L` and contained in the respective representatives. -/
private theorem exists_compl_le_of_neighbor (L : fullLattices O K V)
    (x y : (graph O K V).neighborSet (mk L))
    (h : IsCompl (neighborSubspaceEquiv L x).val (neighborSubspaceEquiv L y).val) :
    ∃ A B : Submodule O V, Disjoint A B ∧ A ⊔ B = L.val ∧
      A ≤ (neighborEquiv L x).val ∧ B ≤ (neighborEquiv L y).val := by
  let U := (neighborSubspaceEquiv L x).val
  let W := (neighborSubspaceEquiv L y).val
  let bU := Basis.ofVectorSpace (ResidueField O) U
  let bW := Basis.ofVectorSpace (ResidueField O) W
  let b := (bU.prod bW).map (prodEquivOfIsCompl U W h)
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective (R := O) (S := ResidueField O)
    (M := ↥(L : Submodule O V)) _root_.IsLocalRing.residue_surjective).comp_left b
  have hv' : TensorProduct.mk O (ResidueField O) (↥(L : Submodule O V)) 1 ∘ v = b := hv
  have := IsLattice.free_of_valuationRing K L.val
  have := IsLattice.finite K L.val
  have hli : LinearIndependent O v :=
    Module.IsLocalRing.linearIndependent_of_flat v (by
      rw [hv']
      exact b.linearIndependent)
  have hspan := _root_.IsLocalRing.span_eq_top_of_tmul_eq_basis v b (congrFun hv')
  have hc := hli.isCompl_span_image hspan Set.isCompl_range_inl_range_inr
  refine ⟨_, _, disjoint_map L.val.subtype_injective hc.disjoint, ?_, ?_, ?_⟩
  · rw [← Submodule.map_sup, hc.sup_eq_top, map_subtype_top]
  · rw [map_span, span_le]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    apply (one_tmul_mem_neighborSubspaceEquiv_iff L x _).mp
    have hvi : (1 : ResidueField O) ⊗ₜ[O] v (Sum.inl i) = b (Sum.inl i) := congrFun hv' _
    rw [hvi]
    simp only [b, Basis.map_apply, coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst,
      Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
    exact (bU i).property
  · rw [map_span, span_le]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    apply (one_tmul_mem_neighborSubspaceEquiv_iff L y _).mp
    have hvi : (1 : ResidueField O) ⊗ₜ[O] v (Sum.inr i) = b (Sum.inr i) := congrFun hv' _
    rw [hvi]
    simp only [b, Basis.map_apply, coe_prodEquivOfIsCompl', Basis.prod_apply_inr_fst,
      Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
    exact (bW i).property

/-- If two neighbours of the class of a full lattice `L` have complementary residue subspaces
and `L = A ⊔ B` with `A` and `B` contained in the respective representatives, the first
representative is the sum of `A` and the maximal ideal multiple of `L`. -/
private theorem neighborEquiv_eq_sup_of_le (L : fullLattices O K V)
    (x y : (graph O K V).neighborSet (mk L))
    (h : IsCompl (neighborSubspaceEquiv L x).val (neighborSubspaceEquiv L y).val)
    {A B : Submodule O V} (hs : A ⊔ B = L.val)
    (hA : A ≤ (neighborEquiv L x).val) (hB : B ≤ (neighborEquiv L y).val) :
    (neighborEquiv L x).val = A ⊔ maximalIdeal O • L.val := by
  let M : Set.Icc (maximalIdeal O • L.val) L.val :=
    ⟨(neighborEquiv L x).val, Set.Ioo_subset_Icc_self (neighborEquiv L x).property⟩
  let N : Set.Icc (maximalIdeal O • L.val) L.val :=
    ⟨(neighborEquiv L y).val, Set.Ioo_subset_Icc_self (neighborEquiv L y).property⟩
  have hmn : M.val ⊓ N.val = maximalIdeal O • L.val := by
    have e : M ⊓ N = ⟨maximalIdeal O • L.val, le_rfl, smul_le_right⟩ := by
      apply (iccOrderIsoResidueSubmodule L.val).injective
      rw [OrderIso.map_inf, iccOrderIsoResidueSubmodule_left,
        ← coe_neighborSubspaceEquiv_apply L x, ← coe_neighborSubspaceEquiv_apply L y]
      exact h.inf_eq_bot
    exact congrArg Subtype.val e
  apply le_antisymm
  · calc
      M.val = (A ⊔ B) ⊓ M.val := by rw [hs, inf_eq_right.mpr M.property.2]
      _ = A ⊔ B ⊓ M.val := sup_inf_assoc_of_le B hA
      _ ≤ A ⊔ maximalIdeal O • L.val := by
        refine sup_le_sup_left ((inf_le_inf hB le_rfl).trans ?_) A
        exact ((inf_comm N.val M.val).trans hmn).le
  · exact sup_le hA M.property.1

/-- For two neighbours of the class of a full lattice `L` with complementary subspaces of the
reduction of `L`, there are disjoint submodules `A` and `B` of the ambient vector space with
sum `L` such that the representatives of the neighbours are the sums of `A` and `B` respectively
with the maximal ideal multiple of `L`. -/
theorem exists_compl_of_isCompl_neighborSubspace (L : fullLattices O K V)
    (x y : (graph O K V).neighborSet (mk L))
    (h : IsCompl (neighborSubspaceEquiv L x).val (neighborSubspaceEquiv L y).val) :
    ∃ A B : Submodule O V, Disjoint A B ∧ A ⊔ B = L.val ∧
      (neighborEquiv L x).val = A ⊔ maximalIdeal O • L.val ∧
      (neighborEquiv L y).val = B ⊔ maximalIdeal O • L.val := by
  obtain ⟨A, B, hd, hs, hA, hB⟩ := exists_compl_le_of_neighbor L x y h
  exact ⟨A, B, hd, hs, neighborEquiv_eq_sup_of_le L x y h hs hA hB,
    neighborEquiv_eq_sup_of_le L y x h.symm ((sup_comm B A).trans hs) hB hA⟩

end TauCeti.LatticeClass
