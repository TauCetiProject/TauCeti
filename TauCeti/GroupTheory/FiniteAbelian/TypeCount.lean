/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

import TauCeti.Algebra.Group.Hom.InjectionCount
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.FiniteAbelian.SurjectionCount

/-!
# The number of subgroups of a given type in a finite abelian `p`-group

Let `p` be a prime, and let `A_λ` be the standard representative of the class `λ` of finite
abelian `p`-groups (`TauCeti.FinAbPGroupClass.toGroup`). Write `λ'ᵢ` for the length of column `i`
of the Young diagram of `λ`, starting at `i = 0`. This file counts the subgroups of `A_λ` that are
isomorphic to `A_ν`: there are some exactly when `ν ⊆ λ`, and in every case their number is

`∏ᵢ p ^ ((λ'ᵢ - ν'ᵢ) ν'ᵢ₊₁) · [λ'ᵢ - ν'ᵢ₊₁, ν'ᵢ - ν'ᵢ₊₁]_p`,

with the Gaussian binomial coefficients `[n, k]_p` (`TauCeti.gaussianBinomial`). For the group
`(ZMod p) ^ t` and `ν = (1 ^ r)` this is the number `[t, r]_p` of `r`-dimensional subspaces of a
`t`-dimensional vector space over the field with `p` elements.

## Main results

* `TauCeti.FinAbPGroupClass.natCard_addSubgroup_addEquiv_toGroup`: the count, for all `λ` and `ν`.
* `TauCeti.FinAbPGroupClass.natCard_addSubgroup_addEquiv_toGroup_pos_iff`: `A_λ` has a subgroup
  isomorphic to `A_ν` exactly when `ν ⊆ λ`.
* `TauCeti.FinAbPGroupClass.natCard_addSubgroup_addEquiv_toGroup_ones`: the elementary abelian
  subgroups of order `p ^ r` of a finite abelian `p`-group of rank `d` number `[d, r]_p`.

## Proof

A subgroup isomorphic to `A_ν` is the image of an injective homomorphism `A_ν → A_λ`, unique up to
an automorphism of `A_ν` (`TauCeti.natCard_addMonoidHom_injective_eq_mul`), so the number is
`|Inj(A_ν, A_λ)| / |Aut A_ν|`. Both counts are products over the columns
(`TauCeti.FinAbPGroupClass.surjCard_toGroup`), and the quotient of the factors at one column is a
power of `p` times a Gaussian binomial coefficient.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II.
* M. Tărnăuceanu, L. Tóth, *On the number of subgroups of a given exponent in a finite abelian
  group*, arXiv:1507.00532, Theorem 2.1.
-/

public section

namespace TauCeti

open Finset Function YoungDiagram

namespace FinAbPGroupClass

variable {p : ℕ}

/-- The subgroups of `A_λ` isomorphic to `A_ν`, counted with multiplicity `|Aut A_ν|`. -/
private theorem surjCard_toGroup_eq_natCard_addSubgroup_mul [NeZero p]
    (lam nu : FinAbPGroupClass) :
    surjCard (toGroup p lam) (toGroup p nu) =
      Nat.card {H : AddSubgroup (toGroup p lam) // Nonempty (H ≃+ toGroup p nu)} *
        surjCard (toGroup p nu) (toGroup p nu) := by
  rw [surjCard_eq_natCard_injective, natCard_addMonoidHom_injective_eq_mul, surjCard_self]

/-- **Existence of subgroups of a given type.** The finite abelian `p`-group of type `λ` has a
subgroup isomorphic to the group of type `ν` exactly when `ν ⊆ λ`. -/
theorem natCard_addSubgroup_addEquiv_toGroup_pos_iff (hp : p.Prime) {lam nu : FinAbPGroupClass} :
    0 < Nat.card {H : AddSubgroup (toGroup p lam) // Nonempty (H ≃+ toGroup p nu)} ↔
      ofPartition nu.2 ≤ ofPartition lam.2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← surjCard_toGroup_pos_iff hp, surjCard_toGroup_eq_natCard_addSubgroup_mul,
    Nat.mul_pos_iff_of_pos_right ((surjCard_toGroup_pos_iff hp nu nu).2 le_rfl)]

/-- **The number of subgroups of a given type.** The finite abelian `p`-group of type `λ` has
`∏ᵢ p ^ ((λ'ᵢ - ν'ᵢ) ν'ᵢ₊₁) · [λ'ᵢ - ν'ᵢ₊₁, ν'ᵢ - ν'ᵢ₊₁]_p` subgroups isomorphic to the group of
type `ν`, where `λ'ᵢ` and `ν'ᵢ` are the lengths of the columns `i ≥ 0` of the two diagrams. Any
bound `N` on the largest part of `ν` suffices, as the later factors are `1`. Unless `ν ⊆ λ`, both
sides vanish. -/
theorem natCard_addSubgroup_addEquiv_toGroup (hp : p.Prime) (lam nu : FinAbPGroupClass) {N : ℕ}
    (hN : (ofPartition nu.2).rowLen 0 ≤ N) :
    Nat.card {H : AddSubgroup (toGroup p lam) // Nonempty (H ≃+ toGroup p nu)} =
      ∏ i ∈ range N,
        p ^ (((ofPartition lam.2).colLen i - (ofPartition nu.2).colLen i) *
            (ofPartition nu.2).colLen (i + 1)) *
          gaussianBinomial p ((ofPartition lam.2).colLen i - (ofPartition nu.2).colLen (i + 1))
            ((ofPartition nu.2).colLen i - (ofPartition nu.2).colLen (i + 1)) := by
  by_cases h : ofPartition nu.2 ≤ ofPartition lam.2
  swap
  · rw [Nat.eq_zero_of_not_pos ((natCard_addSubgroup_addEquiv_toGroup_pos_iff hp).not.2 h)]
    -- A factor of the surjection count vanishes: `ν'ᵢ₊₁ ≤ j < ν'ᵢ` and `λ'ᵢ ≤ j` for some `i, j`.
    have h0 := Nat.eq_zero_of_not_pos ((surjCard_toGroup_pos_iff hp lam nu).not.2 h)
    rw [surjCard_toGroup hp lam nu hN] at h0
    obtain ⟨i, hi, h0⟩ := prod_eq_zero_iff.1 h0
    obtain ⟨j, hj, h0⟩ :=
      prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hp.ne_zero))
    obtain ⟨hbj, hja⟩ := mem_Ico.1 hj
    have hxj := (Nat.pow_le_pow_iff_right hp.one_lt).1 (Nat.sub_eq_zero_iff_le.1 h0)
    refine (prod_eq_zero hi ?_).symm
    rw [gaussianBinomial_eq_zero_of_lt _
      ((Nat.sub_le_sub_right hxj _).trans_lt (Nat.sub_lt_sub_right hbj hja)), mul_zero]
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < surjCard (toGroup p nu) (toGroup p nu) :=
    (surjCard_toGroup_pos_iff hp nu nu).2 le_rfl
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← surjCard_toGroup_eq_natCard_addSubgroup_mul, surjCard_toGroup hp lam nu hN,
    surjCard_toGroup hp nu nu hN, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have hba : (ofPartition nu.2).colLen (i + 1) ≤ (ofPartition nu.2).colLen i :=
    colLen_anti _ _ _ i.le_succ
  have hax := colLen_le_of_le h i
  generalize (ofPartition nu.2).colLen (i + 1) = b at *
  generalize (ofPartition nu.2).colLen i = a at *
  generalize (ofPartition lam.2).colLen i = x at *
  -- The subtractions `p ^ x - p ^ j` do not truncate, so the identity may be checked in `ℤ`.
  have hcast {m : ℕ} (hm : a ≤ m) : ((∏ j ∈ Ico b a, (p ^ m - p ^ j) : ℕ) : ℤ) =
      ∏ j ∈ Ico b a, ((p : ℤ) ^ m - (p : ℤ) ^ j) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos ((mem_Ico.1 hj).2.le.trans hm)), Nat.cast_pow,
      Nat.cast_pow]
  have hG : ((gaussianBinomial p (x - b) (a - b) : ℕ) : ℤ) =
      gaussianBinomial (p : ℤ) (x - b) (a - b) :=
    map_gaussianBinomial (Nat.castRingHom ℤ) p _ _
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_mul, Nat.cast_pow, hcast hax, hcast le_rfl, hG]
  rw [← gaussianBinomial_sub_mul_prod_Ico_pow_sub_pow (p : ℤ) (hba.trans hax) a,
    show x * b = (x - a) * b + a * b by rw [← add_mul, Nat.sub_add_cancel hax], pow_add]
  ring

/-- **The number of elementary abelian subgroups.** The subgroups isomorphic to `(ZMod p) ^ r` of
the finite abelian `p`-group of type `λ` number `[d, r]_p`, where `d` is the number of parts of
`λ`, the rank of the group. In particular `(ZMod p) ^ t` has `[t, r]_p` of them. -/
theorem natCard_addSubgroup_addEquiv_toGroup_ones (hp : p.Prime) (lam : FinAbPGroupClass) (r : ℕ) :
    Nat.card {H : AddSubgroup (toGroup p lam) //
        Nonempty (H ≃+ toGroup p ⟨r, TauCeti.Nat.Partition.ones r⟩)} =
      gaussianBinomial p (Multiset.card lam.2.parts) r := by
  have hcol : (ofPartition (TauCeti.Nat.Partition.ones r)).colLen 0 = r := by
    rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  have hcol' : (ofPartition (TauCeti.Nat.Partition.ones r)).colLen 1 = 0 := by
    simp [Multiset.mem_replicate]
  rw [natCard_addSubgroup_addEquiv_toGroup hp lam _ (rowLen_ofPartition_ones_le_one r 0),
    prod_range_one, hcol, hcol', colLen_zero_ofPartition]
  simp

end FinAbPGroupClass

end TauCeti
