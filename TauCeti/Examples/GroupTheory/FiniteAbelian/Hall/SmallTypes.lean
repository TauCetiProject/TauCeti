/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.Hall.Algebra
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Combinatorics.Enumerative.Partition.DivisorSum
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.GroupTheory.FiniteAbelian.Hall.Column
import TauCeti.GroupTheory.FiniteAbelian.TypeCount

/-!
# Hall numbers and Hall products of small types

The Hall coefficients `G^λ_{μν}(p)` of the partitions `λ` of `2` and `3` with `μ = (1)`, and some
with `λ` a partition of `4`, as functions of the prime `p`. In each case all subgroups of type `ν`
have the same cotype, so the coefficient is the number of subgroups of type `ν`, which
`TauCeti.FinAbPGroupClass.natCard_addSubgroup_addEquiv_toGroup` computes. They give the products

* `u_{(1)} u_{(1)} = u_{(2)} + (p + 1) u_{(1,1)}`,
* `u_{(1)} u_{(2)} = u_{(3)} + p u_{(2,1)}`,
* `u_{(1,1)} u_{(1)} = u_{(1)} u_{(1,1)} = u_{(2,1)} + (p² + p + 1) u_{(1,1,1)}`

in the Hall algebra. The remaining examples test the hypotheses of the general theorems. The Hall
numbers of the infinite group `ℤ` are not symmetric. Associativity fails at `p = 1`; for `p` prime,
`λ = (1, 1, 1)` and the other types equal to `(1)`, both of its sides count the complete flags of
`(ZMod p) ^ 3`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.5, for the first two
  products in the case of nilpotent `𝔽_q[t]`-modules.
-/

public section

namespace TauCeti.Examples.HallSmallTypes

open FinAbPGroupClass YoungDiagram Finset
open Finsupp (single)

/-! ### Classes of small size -/

/-- The only class of size `1` is `(1)`. -/
private theorem eq_columnClass_one {A : FinAbPGroupClass} (h : A.1 = 1) : A = columnClass 1 := by
  obtain ⟨n, μ⟩ := A
  subst h
  simp [columnClass_def, eq_iff_true_of_subsingleton]

/-- The classes of size `2` are `(2)` and `(1, 1)`. -/
private theorem eq_of_fst_eq_two {A : FinAbPGroupClass} (h : A.1 = 2) :
    A = ⟨2, .indiscrete 2⟩ ∨ A = columnClass 2 := by
  obtain ⟨n, μ⟩ := A
  subst h
  have hμ := mem_univ μ
  rw [Nat.Partition.univ_two, mem_insert, mem_singleton] at hμ
  exact hμ.imp (congrArg _) fun h ↦ by rw [h, columnClass_def]

/-- The classes of size `3` are `(3)`, `(2, 1)` and `(1, 1, 1)`. -/
theorem eq_of_fst_eq_three {A : FinAbPGroupClass} (h : A.1 = 3) :
    A = ⟨3, .indiscrete 3⟩ ∨ A = ⟨3, Nat.Partition.singletonSecondRow 1⟩ ∨ A = columnClass 3 := by
  obtain ⟨n, μ⟩ := A
  subst h
  refine μ.sort_parts_three.imp (fun h ↦ sigmaPartition_ext ?_)
    (Or.imp (fun h ↦ sigmaPartition_ext ?_) fun h ↦ sigmaPartition_ext ?_)
  all_goals
    rw [← Multiset.sort_eq μ.parts (· ≥ ·), h]
    simp [← Multiset.cons_coe]

/-! ### Subgroups of index `p` -/

/-- Every subgroup of index `p` has cotype `(1)`, so `G^λ_{(1)ν}(p)` counts all subgroups of
type `ν` when `|λ| = 1 + |ν|`. -/
private theorem hallCoeff_columnClass_one {p : ℕ} (hp : p.Prime) {lam nu : FinAbPGroupClass}
    (h : lam.1 = 1 + nu.1) :
    hallCoeff p lam (columnClass 1) nu =
      Nat.card {H : AddSubgroup (lam.toGroup p) // Nonempty (H ≃+ nu.toGroup p)} :=
  hallCoeff_eq_natCard_addSubgroup_of_forall_eq hp fun κ hκ ↦ eq_columnClass_one <| by
    have := fst_eq_add_of_hallCoeff_ne_zero hp.one_lt hκ
    omega

/-- `G^{(2)}_{(1)(1)}(p) = 1`. -/
theorem hallCoeff_two_one_one {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨2, .indiscrete 2⟩ (columnClass 1) (columnClass 1) = 1 := by
  rw [hallCoeff_columnClass_one hp (by simp), columnClass_def 1,
    natCard_addSubgroup_addEquiv_toGroup_ones hp]
  simp

/-- `G^{(1,1)}_{(1)(1)}(p) = p + 1`: the lines of `(ZMod p) ^ 2`. -/
theorem hallCoeff_oneOne_one_one {p : ℕ} (hp : p.Prime) :
    hallCoeff p (columnClass 2) (columnClass 1) (columnClass 1) = p + 1 := by
  rw [hallCoeff_columnClass_one hp (by simp), columnClass_def 1,
    natCard_addSubgroup_addEquiv_toGroup_ones hp]
  simp [gaussianBinomial_succ_succ, add_comm]

/-- `G^{(1,1)}_{(1)(1)}(p)` is `3`, `4` and `6` at `p = 2, 3, 5`. -/
example : hallCoeff 2 (columnClass 2) (columnClass 1) (columnClass 1) = 3 ∧
    hallCoeff 3 (columnClass 2) (columnClass 1) (columnClass 1) = 4 ∧
    hallCoeff 5 (columnClass 2) (columnClass 1) (columnClass 1) = 6 :=
  ⟨hallCoeff_oneOne_one_one Nat.prime_two, hallCoeff_oneOne_one_one Nat.prime_three,
    hallCoeff_oneOne_one_one Nat.prime_five⟩

/-- `G^{(3)}_{(1)(2)}(p) = 1`. -/
theorem hallCoeff_three_one_two {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨3, .indiscrete 3⟩ (columnClass 1) ⟨2, .indiscrete 2⟩ = 1 := by
  rw [hallCoeff_columnClass_one hp rfl,
    natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 2) (by simp [rowLen_ofPartition])]
  simp [prod_range_succ, Multiset.filter_singleton]

/-- `G^{(2,1)}_{(1)(2)}(p) = p`: the cyclic subgroups of order `p ^ 2` of
`ZMod (p ^ 2) × ZMod p`. -/
theorem hallCoeff_twoOne_one_two {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨3, Nat.Partition.singletonSecondRow 1⟩ (columnClass 1) ⟨2, .indiscrete 2⟩ = p := by
  rw [hallCoeff_columnClass_one hp rfl,
    natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 2) (by simp [rowLen_ofPartition])]
  simp [prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]

/-- `G^{(1,1,1)}_{(1)(2)}(p) = 0`: a group killed by `p` has no cyclic subgroup of order `p ^ 2`. -/
theorem hallCoeff_oneOneOne_one_two {p : ℕ} (hp : p.Prime) :
    hallCoeff p (columnClass 3) (columnClass 1) ⟨2, .indiscrete 2⟩ = 0 := by
  rw [hallCoeff_columnClass_one hp (by simp),
    natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 2) (by simp [rowLen_ofPartition])]
  simp [prod_range_succ, Multiset.filter_singleton, ← Multiset.coe_replicate]

/-- `G^{(3)}_{(1)(1,1)}(p) = 0`: a cyclic group has no subgroup of type `(1, 1)`. -/
theorem hallCoeff_three_one_oneOne {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨3, .indiscrete 3⟩ (columnClass 1) (columnClass 2) = 0 := by
  rw [hallCoeff_columnClass_one hp (by simp), columnClass_def 2,
    natCard_addSubgroup_addEquiv_toGroup_ones hp]
  simp

/-- `G^{(2,1)}_{(1)(1,1)}(p) = 1`: the only subgroup of type `(1, 1)` of `ZMod (p ^ 2) × ZMod p` is
its `p`-torsion. -/
theorem hallCoeff_twoOne_one_oneOne {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨3, Nat.Partition.singletonSecondRow 1⟩ (columnClass 1) (columnClass 2) = 1 := by
  rw [hallCoeff_columnClass_one hp (by simp), columnClass_def 2,
    natCard_addSubgroup_addEquiv_toGroup_ones hp]
  simp

/-- `G^{(1,1,1)}_{(1)(1,1)}(p) = p² + p + 1`: the planes of `(ZMod p) ^ 3`. -/
theorem hallCoeff_oneOneOne_one_oneOne {p : ℕ} (hp : p.Prime) :
    hallCoeff p (columnClass 3) (columnClass 1) (columnClass 2) = p ^ 2 + p + 1 := by
  rw [hallCoeff_columnClass_one hp (by simp), columnClass_def 2,
    natCard_addSubgroup_addEquiv_toGroup_ones hp]
  simp [gaussianBinomial_succ_succ]
  ring

/-! ### Subgroups of order `p ^ 2` in groups of order `p ^ 4` -/

/-- `G^{(2,2)}_{(2)(2)}(p) = p² + p`, that is `6` for `p = 2` and `12` for `p = 3`: every cyclic
subgroup of order `p ^ 2` of `(ZMod (p ^ 2)) ^ 2` has a cyclic quotient, since `(2, 2) / (2)` is not
a vertical strip. -/
theorem hallCoeff_twoTwo_two_two {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ ⟨2, .indiscrete 2⟩ =
      p ^ 2 + p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hallCoeff_eq_natCard_addSubgroup_of_forall_eq hp fun κ hκ ↦ ?_,
    natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 2) (by simp [rowLen_ofPartition])]
  · simp [prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons,
      gaussianBinomial_succ_succ]
    ring
  · have hs : 4 = κ.1 + 2 := fst_eq_add_of_hallCoeff_ne_zero hp.one_lt hκ
    refine (eq_of_fst_eq_two (by omega)).resolve_right ?_
    rintro rfl
    rw [hallCoeff_comm, ← Nat.pos_iff_ne_zero, hallCoeff_columnClass_pos_iff hp] at hκ
    have := hκ.1.rowLen_le_succ 1
    simp [rowLen_ofPartition, Multiset.sort_cons] at this

/-- `G^{(2,1,1)}_{(1,1)(2)}(p) = p²`: a cyclic subgroup of `ZMod (p ^ 2) × (ZMod p) ^ 2` cannot have
a cyclic quotient, since the group has rank `3`. -/
theorem hallCoeff_twoOneOne_oneOne_two {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨4, ⟨{2, 1, 1}, by simp, rfl⟩⟩ (columnClass 2) ⟨2, .indiscrete 2⟩ = p ^ 2 := by
  rw [hallCoeff_eq_natCard_addSubgroup_of_forall_eq hp fun κ hκ ↦ ?_,
    natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 2) (by simp [rowLen_ofPartition])]
  · simp [prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]
  · have hs : 4 = κ.1 + 2 := fst_eq_add_of_hallCoeff_ne_zero hp.one_lt hκ
    refine (eq_of_fst_eq_two (by omega)).resolve_left ?_
    rintro rfl
    simpa using sum_map_min_parts_le_add_of_hallCoeff_ne_zero hp.one_lt hκ 1

/-- `G^{(3,1)}_{(2)(1,1)}(p) = 1`: the only subgroup of type `(1, 1)` of `ZMod (p ^ 3) × ZMod p` is
its `p`-torsion, and the quotient by it is cyclic. -/
theorem hallCoeff_threeOne_two_oneOne {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨4, Nat.Partition.singletonSecondRow 2⟩ ⟨2, .indiscrete 2⟩ (columnClass 2) = 1 := by
  rw [hallCoeff_eq_natCard_addSubgroup_of_forall_eq hp fun κ hκ ↦ ?_, columnClass_def 2,
    natCard_addSubgroup_addEquiv_toGroup_ones hp]
  · simp
  · have hs : 4 = κ.1 + 2 := by simpa using fst_eq_add_of_hallCoeff_ne_zero hp.one_lt hκ
    refine (eq_of_fst_eq_two (by omega)).resolve_right ?_
    rintro rfl
    rw [← Nat.pos_iff_ne_zero, hallCoeff_columnClass_pos_iff hp] at hκ
    have := hκ.1.rowLen_le_succ 0
    simp [rowLen_ofPartition, Multiset.sort_cons] at this

/-! ### Products in the Hall algebra -/

/-- To compute `u_μ u_ν` it is enough to know its coefficients at the classes of size
`|μ| + |ν|`. -/
private theorem hallMul_single_one_single_one_eq {p : ℕ} (hp : p.Prime) {mu nu : FinAbPGroupClass}
    {f : FinAbPGroupClass →₀ ℤ} (h : ∀ L, L.1 = mu.1 + nu.1 → (hallCoeff p L mu nu : ℤ) = f L)
    (h0 : ∀ L, L.1 ≠ mu.1 + nu.1 → f L = 0) :
    hallMul p (single mu 1) (single nu 1) = f := by
  ext L
  rw [hallMul_single_single_apply hp.one_lt, one_mul, one_mul]
  by_cases hL : L.1 = mu.1 + nu.1
  · exact h L hL
  · rw [h0 L hL, Nat.cast_eq_zero]
    exact not_not.1 (mt (fst_eq_add_of_hallCoeff_ne_zero hp.one_lt) hL)

/-- A basis vector vanishes at the classes of a different size. -/
private theorem single_apply_of_fst_ne {A L : FinAbPGroupClass} (h : L.1 ≠ A.1) (a : ℤ) :
    single A a L = 0 :=
  Finsupp.single_eq_of_ne fun hL ↦ h (congrArg Sigma.fst hL)

/-- The classes `(2, 1)` and `(1, 1, 1)` are different. -/
theorem twoOne_ne_oneOneOne :
    (⟨3, Nat.Partition.singletonSecondRow 1⟩ : FinAbPGroupClass) ≠ columnClass 3 := by
  intro h
  have := congrArg (fun A : FinAbPGroupClass ↦ Multiset.card A.2.parts) h
  simp at this

/-- `u_{(1)} u_{(1)} = u_{(2)} + (p + 1) u_{(1,1)}`. -/
theorem hallMul_one_one {p : ℕ} (hp : p.Prime) :
    hallMul p (single (columnClass 1) 1) (single (columnClass 1) 1) =
      single ⟨2, .indiscrete 2⟩ 1 + single (columnClass 2) (p + 1 : ℤ) := by
  refine hallMul_single_one_single_one_eq hp (fun L hL ↦ ?_) fun L hL ↦ ?_
  · obtain rfl | rfl := eq_of_fst_eq_two (by simpa using hL)
    · rw [hallCoeff_two_one_one hp]
      simp [columnClass_def, Nat.Partition.ext_iff]
    · rw [hallCoeff_oneOne_one_one hp]
      simp [columnClass_def, Nat.Partition.ext_iff]
  · simp only [fst_columnClass] at hL
    simp [single_apply_of_fst_ne, hL]

/-- `u_{(1)} u_{(2)} = u_{(3)} + p u_{(2,1)}`. -/
theorem hallMul_one_two {p : ℕ} (hp : p.Prime) :
    hallMul p (single (columnClass 1) 1) (single ⟨2, .indiscrete 2⟩ 1) =
      single ⟨3, .indiscrete 3⟩ 1 + single ⟨3, Nat.Partition.singletonSecondRow 1⟩ (p : ℤ) := by
  refine hallMul_single_one_single_one_eq hp (fun L hL ↦ ?_) fun L hL ↦ ?_
  · obtain rfl | rfl | rfl := eq_of_fst_eq_three (by simpa using hL)
    · rw [hallCoeff_three_one_two hp]
      simp [Nat.Partition.ext_iff]
    · rw [hallCoeff_twoOne_one_two hp]
      simp [Nat.Partition.ext_iff]
    · rw [hallCoeff_oneOneOne_one_two hp]
      have hne : (⟨3, .indiscrete 3⟩ : FinAbPGroupClass) ≠ columnClass 3 := by
        simp [columnClass_def, Nat.Partition.ext_iff]
      simp [hne, twoOne_ne_oneOneOne]
  · simp only [fst_columnClass] at hL
    simp [single_apply_of_fst_ne, hL]

/-- `u_{(1)} u_{(1,1)} = u_{(2,1)} + (p² + p + 1) u_{(1,1,1)}`. -/
theorem hallMul_one_oneOne {p : ℕ} (hp : p.Prime) :
    hallMul p (single (columnClass 1) 1) (single (columnClass 2) 1) =
      single ⟨3, Nat.Partition.singletonSecondRow 1⟩ 1 +
        single (columnClass 3) (p ^ 2 + p + 1 : ℤ) := by
  refine hallMul_single_one_single_one_eq hp (fun L hL ↦ ?_) fun L hL ↦ ?_
  · obtain rfl | rfl | rfl := eq_of_fst_eq_three (by simpa using hL)
    · rw [hallCoeff_three_one_oneOne hp]
      simp [columnClass_def, Nat.Partition.ext_iff]
    · rw [hallCoeff_twoOne_one_oneOne hp]
      simp [twoOne_ne_oneOneOne.symm]
    · rw [hallCoeff_oneOneOne_one_oneOne hp]
      simp [twoOne_ne_oneOneOne]
  · simp only [fst_columnClass] at hL
    simp [single_apply_of_fst_ne, hL]

/-- `u_{(1,1)} u_{(1)} = u_{(2,1)} + (p² + p + 1) u_{(1,1,1)}`, the product of the elementary
classes along the columns of `(2, 1)`. -/
example {p : ℕ} (hp : p.Prime) :
    hallMul p (single (columnClass 2) 1) (single (columnClass 1) 1) =
      single ⟨3, Nat.Partition.singletonSecondRow 1⟩ 1 +
        single (columnClass 3) (p ^ 2 + p + 1 : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hallMul_comm, hallMul_one_oneOne hp]

/-! ### Symmetry needs a finite group -/

/-- The subgroup `2ℤ` is the only subgroup `H` of `ℤ` with `ℤ ⧸ H ≃+ ZMod 2` and `H ≃+ ℤ`. -/
example : hallNumber ℤ (ZMod 2) ℤ = 1 := by
  rw [hallNumber_def, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun ⟨H, ⟨e⟩, _⟩ ⟨K, ⟨f⟩, _⟩ ↦ Subtype.ext <|
      IsAddCyclic.addSubgroup_eq_iff_index_eq.2 <| by
        rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card,
          Nat.card_congr (e.trans f.symm).toEquiv]⟩,
    ⟨⟨AddSubgroup.zmultiples 2, ⟨Int.quotientZMultiplesNatEquivZMod 2⟩,
      ⟨AddSubgroup.zmultiplesEquivInt two_ne_zero⟩⟩⟩⟩

/-- With the two roles exchanged the Hall number is `0`: `ℤ` is torsion-free, so it has no subgroup
isomorphic to `ZMod 2`. -/
example : hallNumber ℤ ℤ (ZMod 2) = 0 := by
  by_contra h
  rw [hallNumber_def] at h
  obtain ⟨H, -, ⟨f⟩⟩ := (Nat.card_ne_zero.1 h).1
  have h2 : 2 • f.symm 1 = 0 := by
    rw [← map_nsmul, CharTwo.two_nsmul, map_zero]
  have h1 : f.symm 1 = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact one_ne_zero (f.symm.map_eq_zero_iff.1 h1)

/-! ### Associativity -/

/-- At `p = 1` every representative is the trivial group, so every Hall coefficient is `1`. -/
private theorem hallCoeff_at_one (lam mu nu : FinAbPGroupClass) : hallCoeff 1 lam mu nu = 1 := by
  have (A : FinAbPGroupClass) : Unique (toGroup 1 A) :=
    @Unique.mk' _ _ (Nat.card_eq_one_iff_unique.1 (by simp)).1
  rw [hallCoeff_def, hallNumber_of_subsingleton_left, ite_eq_left ⟨.ofUnique⟩]

/-- Associativity of Hall numbers fails at `p = 1`: for `λ = μ = (2)` and `ν = ρ = ∅` the left side
is the number `2` of partitions of `2`, and the right side is the number `1` of partitions
of `0`. -/
example :
    ∑ β : Nat.Partition 2, hallCoeff 1 ⟨2, β⟩ ⟨2, .indiscrete 2⟩ ⟨0, .indiscrete 0⟩ *
        hallCoeff 1 ⟨2, .indiscrete 2⟩ ⟨2, β⟩ ⟨0, .indiscrete 0⟩ = 2 ∧
      ∑ γ : Nat.Partition 0, hallCoeff 1 ⟨2, .indiscrete 2⟩ ⟨2, .indiscrete 2⟩ ⟨0, γ⟩ *
        hallCoeff 1 ⟨0, γ⟩ ⟨0, .indiscrete 0⟩ ⟨0, .indiscrete 0⟩ = 1 := by
  simp [hallCoeff_at_one, Nat.Partition.card_two]

/-- Associativity for `λ = (1, 1, 1)` and `μ = ν = ρ = (1)`: both sides are the number
`(p + 1) (p² + p + 1)` of complete flags of `(ZMod p) ^ 3`, sorted by the line on the left and by
the plane on the right. -/
example {p : ℕ} (hp : p.Prime) :
    ∑ β : Nat.Partition 2, hallCoeff p ⟨2, β⟩ (columnClass 1) (columnClass 1) *
        hallCoeff p (columnClass 3) ⟨2, β⟩ (columnClass 1) = (p + 1) * (p ^ 2 + p + 1) ∧
      ∑ γ : Nat.Partition 2, hallCoeff p (columnClass 3) (columnClass 1) ⟨2, γ⟩ *
        hallCoeff p ⟨2, γ⟩ (columnClass 1) (columnClass 1) = (p ^ 2 + p + 1) * (p + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hne : Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
    simp [Nat.Partition.ext_iff]
  simp_rw [Nat.Partition.univ_two, hallCoeff_comm p (columnClass 3) _ (columnClass 1)]
  rw [sum_pair hne, sum_pair hne, ← columnClass_def, hallCoeff_oneOneOne_one_two hp,
    hallCoeff_oneOneOne_one_oneOne hp, hallCoeff_oneOne_one_one hp]
  simp

end TauCeti.Examples.HallSmallTypes
