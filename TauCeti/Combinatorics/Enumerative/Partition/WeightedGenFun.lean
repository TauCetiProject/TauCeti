/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.QCalculus.FormalProduct

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import TauCeti.Combinatorics.Enumerative.Partition.BoundedGenFun
import TauCeti.RingTheory.PowerSeries.Jet

/-!
# Part-count weighted partition series

Giving each part weight `a` gives the formal inverse of `∏_{j ≥ 1} (1 - a X^j)` for unrestricted
partitions and the product `∏_{j ≥ 1} (1 + a X^j)` for distinct-part partitions.

The unrestricted factor passes from the native bounded product to each coefficient. The bounded
inverse has a precedent in the Apache-2.0 [Axiom Math HigherDyson3 proof](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/PartitionSeriesInverse.lean#L23-L60).
For the distinct factor, Mathlib's weighted partition theorem makes choosing a part twice
contribute zero.
-/

public section

open Finset PowerSeries TauCeti
open scoped PowerSeries.WithPiTopology

namespace Nat.Partition

/-- Weight every part by `a`, counting all partitions of each size. -/
def partCountGenFun {R : Type*} [Semiring R] (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, a ^ p.parts.card

/-- Weight every part by `a`, counting partitions with distinct parts. -/
def distinctPartGenFun {R : Type*} [Semiring R] (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p ∈ distincts n, a ^ p.parts.card

/-- The coefficient of the unrestricted weighted partition series. -/
theorem coeff_partCountGenFun {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    coeff n (partCountGenFun a) = ∑ p : n.Partition, a ^ p.parts.card :=
  coeff_mk _ _

/-- The coefficient of the distinct weighted partition series. -/
theorem coeff_distinctPartGenFun {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    coeff n (distinctPartGenFun a) = ∑ p ∈ distincts n, a ^ p.parts.card :=
  coeff_mk _ _

private theorem coeff_partCountGenFun_eq_bounded {R : Type*} [Semiring R] (a : R) {n k : ℕ}
    (h : n ≤ k) : coeff n (partCountGenFun a) = coeff n (boundedPartGenFun a k) := by
  rw [coeff_partCountGenFun, coeff_boundedPartGenFun, restricted, filter_true_of_mem]
  intro p _ i hi
  exact (p.le_of_mem_parts hi).trans h

/-- The unrestricted weighted partition series inverts the positive q-Pochhammer product. -/
theorem partCountGenFun_mul_formalQPochhammerTail {R : Type*} [CommRing R] (a : R) :
    partCountGenFun a * formalQPochhammerTail a = 1 := by
  apply eq_of_forall_jet_eq
  intro D
  have h₁ : jet R D (partCountGenFun a) = jet R D (boundedPartGenFun a D) :=
    jet_eq_jet_iff.mpr fun _ hn ↦ coeff_partCountGenFun_eq_bounded a hn.le
  have h₂ : jet R D (formalQPochhammerTail a) = jet R D (qPochhammer (C a * X) X D) :=
    jet_eq_jet_iff.mpr fun _ hn ↦ coeff_formalQPochhammerTail_of_le a hn.le
  rw [map_mul, h₁, h₂, ← map_mul, boundedPartGenFun_mul_qPochhammer]

/-- The unrestricted weighted partition series is the formal inverse with constant coefficient
one of the positive q-Pochhammer product. -/
theorem partCountGenFun_eq_invOfUnit_formalQPochhammerTail {R : Type*} [CommRing R] (a : R) :
    partCountGenFun a = (formalQPochhammerTail a).invOfUnit 1 :=
  left_inv_eq_right_inv (partCountGenFun_mul_formalQPochhammerTail a)
    (mul_invOfUnit _ _ (by simp [constantCoeff_formalQPochhammerTail]))

private theorem prod_distinctPartWeight {R : Type*} [CommMonoidWithZero R] (a : R) {n : ℕ}
    (p : n.Partition) :
    p.parts.toFinsupp.prod (fun _ c ↦ if c = 1 then a else 0) =
      if p.parts.Nodup then a ^ p.parts.card else 0 := by
  classical
  by_cases h : p.parts.Nodup
  · rw [ite_eq_left h, Finsupp.prod, Multiset.toFinsupp_support,
      ← Multiset.toFinset_card_of_nodup h, ← prod_const]
    apply prod_congr rfl
    intro i hi
    have himem : i ∈ p.parts := Multiset.mem_toFinset.mp hi
    have hcount : p.parts.count i = 1 := by
      have hpos := Multiset.count_pos.mpr himem
      have hle := Multiset.nodup_iff_count_le_one.mp h i
      omega
    simp [hcount]
  · rw [ite_eq_right h, Finsupp.prod]
    obtain ⟨i, hi⟩ : ∃ i, 1 < p.parts.count i := by
      simpa only [Multiset.nodup_iff_count_le_one, not_forall, not_le] using h
    have hmem : i ∈ p.parts.toFinsupp.support := by
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, ← Multiset.count_pos]
      omega
    exact prod_eq_zero hmem (by simp [(ne_of_gt hi)])

/-- For distinct partitions each positive size contributes the factor `1 + a X^j`.
The argument specializes the native weighted partition product under a local discrete topology. -/
theorem distinctPartGenFun_eq_formalQPochhammerTail {R : Type*} [CommRing R] (a : R) :
    distinctPartGenFun a = formalQPochhammerTail (-a) := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun _ c ↦ if c = 1 then a else 0
  have hgen : distinctPartGenFun a = genFun w := by
    apply PowerSeries.ext
    intro n
    classical
    rw [coeff_distinctPartGenFun, coeff_genFun, distincts, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    exact (prod_distinctPartWeight a p).symm
  have hfactor (i : ℕ) :
      ((1 : R⟦X⟧) + ∑' j : ℕ, w (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) =
        (1 - C (-a) * X ^ (i + 1)) := by
    rw [tsum_eq_single 0 (fun j hj ↦ by
      simp [w, hj])]
    simp [w, PowerSeries.smul_eq_C_mul, sub_eq_add_neg]
  rw [hgen]
  have hh := hasProd_genFun w
  rw [funext hfactor] at hh
  exact hh.unique (hasProd_formalQPochhammerTail (-a))

end Nat.Partition
