/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

import TauCeti.Algebra.Group.Hom.InjectionCount
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.FiniteAbelian.SurjectionCount

/-!
# The number of subgroups of a given type in a finite abelian `p`-group

Let `p` be a prime, and let `A_λ` be the standard representative of the class `λ` of finite
abelian `p`-groups (`TauCeti.FinAbPGroupClass.toGroup`). Write `λ'ᵢ` for the length of column `i`
of the Young diagram of `λ`, starting at `i = 0`. This file counts the subgroups of `A_λ` that are
isomorphic to `A_ν`: there are some exactly when `ν ⊆ λ`, and then their number is

`∏ᵢ p ^ ((λ'ᵢ - ν'ᵢ) ν'ᵢ₊₁) · [λ'ᵢ - ν'ᵢ₊₁, ν'ᵢ - ν'ᵢ₊₁]_p`,

with the Gaussian binomial coefficients `[n, k]_p` (`TauCeti.gaussianBinomial`). For the group
`(ZMod p) ^ t` and `ν = (1 ^ r)` this is the number `[t, r]_p` of `r`-dimensional subspaces of a
`t`-dimensional vector space over the field with `p` elements.

## Main results

* `TauCeti.FinAbPGroupClass.natCard_addSubgroup_addEquiv_toGroup`: the count, for `ν ⊆ λ`.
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

/-- The quotient of the factors of the injection and automorphism counts at one column, where
`x`, `a` and `b` are `λ'ᵢ`, `ν'ᵢ` and `ν'ᵢ₊₁`. -/
private theorem pow_mul_gaussianBinomial_mul_prod_Ico {R : Type*} [CommRing R] (t : R)
    {x a b : ℕ} (hba : b ≤ a) (hax : a ≤ x) :
    t ^ ((x - a) * b) * gaussianBinomial t (x - b) (a - b) *
        (t ^ (a * b) * ∏ j ∈ Ico b a, (t ^ a - t ^ j)) =
      t ^ (x * b) * ∏ j ∈ Ico b a, (t ^ x - t ^ j) := by
  have hprod {m : ℕ} (hm : a ≤ m) : ∏ j ∈ Ico b a, (t ^ m - t ^ j) =
      (t ^ b) ^ (a - b) * ∏ i ∈ range (a - b), (t ^ (m - b) - t ^ i) := by
    rw [prod_Ico_eq_prod_range, ← card_range (a - b), ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [mul_sub, pow_mul_pow_sub t (hba.trans hm), pow_add]
  rw [hprod le_rfl, hprod hax, ← gaussianBinomial_mul_prod_pow_sub_pow t (x - b) (a - b),
    show x * b = (x - a) * b + a * b by rw [← add_mul, Nat.sub_add_cancel hax], pow_add]
  ring

namespace FinAbPGroupClass

variable {p : ℕ}

/-- The subgroups of `A_λ` isomorphic to `A_ν`, counted with multiplicity `|Aut A_ν|`. -/
private theorem surjCard_toGroup_eq_natCard_addSubgroup_mul [NeZero p]
    (lam nu : FinAbPGroupClass) :
    surjCard (toGroup p lam) (toGroup p nu) =
      Nat.card {H : AddSubgroup (toGroup p lam) // Nonempty (H ≃+ toGroup p nu)} *
        surjCard (toGroup p nu) (toGroup p nu) := by
  rw [surjCard_eq_natCard_injective, natCard_addMonoidHom_injective_eq_mul, surjCard_self]

/-- **The number of subgroups of a given type.** If `ν ⊆ λ`, the finite abelian `p`-group of type
`λ` has `∏ᵢ p ^ ((λ'ᵢ - ν'ᵢ) ν'ᵢ₊₁) · [λ'ᵢ - ν'ᵢ₊₁, ν'ᵢ - ν'ᵢ₊₁]_p` subgroups isomorphic to the
group of type `ν`, where `λ'ᵢ` and `ν'ᵢ` are the lengths of the columns `i ≥ 0` of the two
diagrams. Any bound `N` on the largest part of `ν` suffices, as the later factors are `1`. Without
`ν ⊆ λ` there is no such subgroup
(`TauCeti.FinAbPGroupClass.natCard_addSubgroup_addEquiv_toGroup_pos_iff`), while the product may be
positive, as for `λ = (1)` and `ν = (2)`. -/
theorem natCard_addSubgroup_addEquiv_toGroup (hp : p.Prime) {lam nu : FinAbPGroupClass}
    (h : ofPartition nu.2 ≤ ofPartition lam.2) {N : ℕ} (hN : (ofPartition nu.2).rowLen 0 ≤ N) :
    Nat.card {H : AddSubgroup (toGroup p lam) // Nonempty (H ≃+ toGroup p nu)} =
      ∏ i ∈ range N,
        p ^ (((ofPartition lam.2).colLen i - (ofPartition nu.2).colLen i) *
            (ofPartition nu.2).colLen (i + 1)) *
          gaussianBinomial p ((ofPartition lam.2).colLen i - (ofPartition nu.2).colLen (i + 1))
            ((ofPartition nu.2).colLen i - (ofPartition nu.2).colLen (i + 1)) := by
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
  exact (pow_mul_gaussianBinomial_mul_prod_Ico (p : ℤ) hba hax).symm

/-- **Existence of subgroups of a given type.** The finite abelian `p`-group of type `λ` has a
subgroup isomorphic to the group of type `ν` exactly when `ν ⊆ λ`. -/
theorem natCard_addSubgroup_addEquiv_toGroup_pos_iff (hp : p.Prime) {lam nu : FinAbPGroupClass} :
    0 < Nat.card {H : AddSubgroup (toGroup p lam) // Nonempty (H ≃+ toGroup p nu)} ↔
      ofPartition nu.2 ≤ ofPartition lam.2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← surjCard_toGroup_pos_iff hp, surjCard_toGroup_eq_natCard_addSubgroup_mul,
    Nat.mul_pos_iff_of_pos_right ((surjCard_toGroup_pos_iff hp nu nu).2 le_rfl)]

/-- **The number of elementary abelian subgroups.** The subgroups isomorphic to `(ZMod p) ^ r` of
the finite abelian `p`-group of type `λ` number `[d, r]_p`, where `d` is the number of parts of
`λ`, the rank of the group. In particular `(ZMod p) ^ t` has `[t, r]_p` of them. -/
theorem natCard_addSubgroup_addEquiv_toGroup_ones (hp : p.Prime) (lam : FinAbPGroupClass) (r : ℕ) :
    Nat.card {H : AddSubgroup (toGroup p lam) //
        Nonempty (H ≃+ toGroup p ⟨r, TauCeti.Nat.Partition.ones r⟩)} =
      gaussianBinomial p (Multiset.card lam.2.parts) r := by
  have hcol : (ofPartition (TauCeti.Nat.Partition.ones r)).colLen 0 = r := by
    rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  rcases le_or_gt r (Multiset.card lam.2.parts) with hr | hr
  · have h : ofPartition (TauCeti.Nat.Partition.ones r) ≤ ofPartition lam.2 := by
      refine le_iff_forall_rowLen_le.2 fun i ↦ ?_
      rw [rowLen_ofPartition_ones]
      split_ifs with hi
      · exact rowLen_ofPartition_pos_iff.2 (hi.trans_le hr)
      · exact Nat.zero_le _
    have hcol' : (ofPartition (TauCeti.Nat.Partition.ones r)).colLen 1 = 0 := by
      simp [Multiset.mem_replicate]
    rw [natCard_addSubgroup_addEquiv_toGroup hp h (rowLen_ofPartition_ones_le_one r 0),
      prod_range_one, hcol, hcol', colLen_zero_ofPartition]
    simp
  · rw [gaussianBinomial_eq_zero_of_lt _ hr, ← Nat.le_zero, ← not_lt,
      natCard_addSubgroup_addEquiv_toGroup_pos_iff hp]
    intro h
    have h0 := colLen_le_of_le h 0
    rw [hcol, colLen_zero_ofPartition] at h0
    exact hr.not_ge h0

end FinAbPGroupClass

end TauCeti
