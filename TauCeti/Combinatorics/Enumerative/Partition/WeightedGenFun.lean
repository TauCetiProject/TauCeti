/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Combinatorics.Enumerative.Partition.BoundedGenFun
public import TauCeti.RingTheory.QCalculus.FormalProduct

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import TauCeti.Data.Finsupp.Multiset
import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Part-count weighted partition series

Giving each part weight `a` gives the formal inverse of `∏_{j ≥ 1} (1 - a X^j)` for unrestricted
partitions and the product `∏_{j ≥ 1} (1 + a X^j)` for distinct-part partitions.

Multiplying the distinct-part series by `∏_{j ≥ 1} (1 - a X^j)` gives `∏_{j ≥ 1} (1 - a² X^{2j})`,
which at weight one relates the series to the pentagonal series.

This file gives coefficient formulas for both series. The product and inverse identities
give the factors in the Laurent-valued generating function for weighted vector partitions.

The bounded inverse has a precedent in the Apache-2.0 [Axiom Math HigherDyson3 proof](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/PartitionSeriesInverse.lean#L23-L60).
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
@[simp low]
theorem coeff_partCountGenFun {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    coeff n (partCountGenFun a) = ∑ p : n.Partition, a ^ p.parts.card :=
  coeff_mk _ _

/-- The coefficient of the distinct weighted partition series. -/
@[simp low]
theorem coeff_distinctPartGenFun {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    coeff n (distinctPartGenFun a) = ∑ p ∈ distincts n, a ^ p.parts.card :=
  coeff_mk _ _

/-- Changing the coefficient semiring maps the weight of every part. -/
@[simp]
theorem map_partCountGenFun {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a : R) :
    map f (partCountGenFun a) = partCountGenFun (f a) := by
  ext n
  simp

/-- The empty partition contributes one to the unrestricted series. -/
@[simp]
theorem constantCoeff_partCountGenFun {R : Type*} [Semiring R] (a : R) :
    constantCoeff (partCountGenFun a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_partCountGenFun]
  simp

/-- The empty partition contributes one to the distinct-part series. -/
@[simp]
theorem constantCoeff_distinctPartGenFun {R : Type*} [Semiring R] (a : R) :
    constantCoeff (distinctPartGenFun a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_distinctPartGenFun]
  simp [distincts]

/-- A bound at least the coefficient degree permits every partition of that degree. -/
theorem coeff_partCountGenFun_eq_coeff_boundedPartGenFun {R : Type*} [Semiring R]
    (a : R) {n k : ℕ} (h : n ≤ k) :
    coeff n (partCountGenFun a) = coeff n (boundedPartGenFun a k) := by
  rw [coeff_partCountGenFun, coeff_boundedPartGenFun, restricted, filter_true_of_mem]
  intro p _ i hi
  exact (p.le_of_mem_parts hi).trans h

/-- The unrestricted weighted partition series inverts the positive q-Pochhammer product. -/
theorem partCountGenFun_mul_formalQPochhammerTail {R : Type*} [CommRing R] (a : R) :
    partCountGenFun a * formalQPochhammerTail a = 1 := by
  apply eq_of_forall_jet_eq
  intro D
  have h₁ : jet R D (partCountGenFun a) = jet R D (boundedPartGenFun a D) :=
    jet_eq_jet_iff.mpr fun _ hn ↦ coeff_partCountGenFun_eq_coeff_boundedPartGenFun a hn.le
  have h₂ : jet R D (formalQPochhammerTail a) = jet R D (qPochhammer (C a * X) X D) :=
    jet_eq_jet_iff.mpr fun _ hn ↦ coeff_formalQPochhammerTail_of_le a hn.le
  rw [map_mul, h₁, h₂, ← map_mul, boundedPartGenFun_mul_qPochhammer]

/-- The unrestricted weighted partition series inverts the infinite product
`∏_{j ≥ 1} (1 - a X ^ j)`, taken in the coefficientwise topology. -/
theorem partCountGenFun_mul_tprod_one_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (a : R) :
    partCountGenFun a * ∏' j : ℕ, (1 - C a * X ^ (j + 1)) = 1 := by
  rw [(hasProd_formalQPochhammerTail a).tprod_eq, partCountGenFun_mul_formalQPochhammerTail]

/-- The partition series and the Euler product are inverse: `Π E = 1`. -/
theorem partCountGenFun_one_mul_pentagonalSeries (R : Type*) [CommRing R] :
    partCountGenFun (1 : R) * pentagonalSeries R = 1 := by
  rw [← formalQPochhammerTail_one]
  exact partCountGenFun_mul_formalQPochhammerTail 1

/-- The unrestricted weighted partition series is the formal inverse with constant coefficient
one of the positive q-Pochhammer product. -/
theorem partCountGenFun_eq_invOfUnit_formalQPochhammerTail {R : Type*} [CommRing R] (a : R) :
    partCountGenFun a = (formalQPochhammerTail a).invOfUnit 1 :=
  left_inv_eq_right_inv (partCountGenFun_mul_formalQPochhammerTail a)
    (mul_invOfUnit _ _ (by simp [constantCoeff_formalQPochhammerTail]))

/-- The distinct-part series with part weight `a` is the product of the factors `1 + a X^j`
over positive sizes `j`, namely `formalQPochhammerTail (-a)`. -/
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
    exact (p.parts.toFinsupp_prod_ite_eq_one a).symm
  have hfactor (i : ℕ) :
      ((1 : R⟦X⟧) + ∑' j : ℕ, w (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) =
        (1 - C (-a) * X ^ (i + 1)) := by
    rw [tsum_eq_single 0 (fun j hj ↦ by
      simp [w, hj])]
    simp [w, PowerSeries.smul_eq_C_mul, sub_eq_add_neg]
  rw [hgen]
  have hh := hasProd_genFun' w
  rw [funext hfactor] at hh
  exact hh.unique (hasProd_formalQPochhammerTail (-a))

/-- Pairing the factors `1 + a X^j` and `1 - a X^j` squares the weight and doubles the exponents. -/
theorem distinctPartGenFun_mul_formalQPochhammerTail {R : Type*} [CommRing R] (a : R) :
    distinctPartGenFun a * formalQPochhammerTail a =
      expand 2 two_ne_zero (formalQPochhammerTail (a ^ 2)) := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  rw [distinctPartGenFun_eq_formalQPochhammerTail]
  refine ((hasProd_formalQPochhammerTail (-a)).mul (hasProd_formalQPochhammerTail a)).unique
    (((hasProd_formalQPochhammerTail (a ^ 2)).map (expand 2 two_ne_zero)
      (WithPiTopology.continuous_expand 2 two_ne_zero)).congr_fun fun j ↦ ?_)
  simp only [Function.comp_apply, map_sub, map_one, map_mul, expand_C, map_pow, expand_X,
    map_neg, ← pow_mul]
  ring

/-- Formally, `(∑ Q(n) Xⁿ) ∏_{k ≥ 1} (1 - Xᵏ) = ∏_{k ≥ 1} (1 - X²ᵏ)` over every commutative ring,
where `Q(n)` is the number of partitions of `n` into distinct parts. -/
theorem distinctPartGenFun_one_mul_pentagonalSeries (R : Type*) [CommRing R] :
    distinctPartGenFun (1 : R) * PowerSeries.pentagonalSeries R =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.pentagonalSeries R) := by
  simpa only [one_pow, formalQPochhammerTail_one] using
    distinctPartGenFun_mul_formalQPochhammerTail (1 : R)

end Nat.Partition
