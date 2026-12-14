/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Data.Int.Progression
public import TauCeti.NumberTheory.Padics.PadicVal.Int

/-!
# Perfect powers in primitive arithmetic progressions

A `PrimitiveSolution` is a nontrivial primitive progression whose product is an integer
power with prime exponent. Its terms are nonzero. A prime at least the progression length
divides at most one term by `Int.eq_of_dvd_progressionTerm_of_length_le`, so the exponent
divides each term's valuation at that prime.

The strict three-term progression triples `progressionTriples k` index the triples of terms
`(n + i d, n + j d, n + h d)` that are themselves in arithmetic progression, `i + h = 2 j`; each
such triple of terms gives a Frey curve.

The predicates `PrimitiveSolution.H` and `PrimitiveSolution.HPlus` impose a
`Real.exp` lower bound on the exponent and successive lower bounds on the length.

See M. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
sums*, Lemma 3.1.
-/

public section

namespace TauCeti.ProgressionPowers

/-- A nontrivial primitive solution of the progression product equation
`∏ i < k, (n + i*d) = y^ℓ` with prime exponent `ℓ` and signed integer parameters. -/
@[mk_iff]
structure PrimitiveSolution (n d : ℤ) (k : ℕ) (y : ℤ) (ℓ : ℕ) : Prop where
  length_pos : 0 < k
  prime : ℓ.Prime
  gcd_eq_one : n.gcd d = 1
  prod_eq_pow : ∏ i ∈ Finset.range k, n.progressionTerm d i = y ^ ℓ
  mul_ne_zero : y * d ≠ 0

/-- A `PrimitiveSolution` with length at least `10 ^ 8` and exponent strictly above
`Real.exp ((10 : ℝ) ^ k)`. -/
def PrimitiveSolution.H (n d : ℤ) (k : ℕ) (y : ℤ) (ℓ : ℕ) : Prop :=
  PrimitiveSolution n d k y ℓ ∧ 10 ^ 8 ≤ k ∧ Real.exp ((10 : ℝ) ^ k) < (ℓ : ℝ)

/-- A `PrimitiveSolution.H` with length at least `2 * 10 ^ 10`. -/
def PrimitiveSolution.HPlus (n d : ℤ) (k : ℕ) (y : ℤ) (ℓ : ℕ) : Prop :=
  PrimitiveSolution.H n d k y ℓ ∧ 2 * 10 ^ 10 ≤ k

variable {n d y : ℤ} {k ℓ i q : ℕ}

/-- `H` is equivalent to primitivity and its two numerical bounds.
This is not a simp lemma: keeping `H` folded preserves its named projections. -/
theorem PrimitiveSolution.H_iff :
    PrimitiveSolution.H n d k y ℓ ↔
      PrimitiveSolution n d k y ℓ ∧ 10 ^ 8 ≤ k ∧ Real.exp ((10 : ℝ) ^ k) < (ℓ : ℝ) :=
  Iff.rfl

/-- `HPlus` is equivalent to `H` together with the stronger length bound.
This is not a simp lemma: keeping `HPlus` folded preserves its named projections. -/
theorem PrimitiveSolution.HPlus_iff :
    PrimitiveSolution.HPlus n d k y ℓ ↔ PrimitiveSolution.H n d k y ℓ ∧ 2 * 10 ^ 10 ≤ k :=
  Iff.rfl

/-- A large-exponent solution `H` is a `PrimitiveSolution`. -/
theorem PrimitiveSolution.H.toPrimitiveSolution (h : PrimitiveSolution.H n d k y ℓ) :
    PrimitiveSolution n d k y ℓ :=
  (PrimitiveSolution.H_iff.mp h).1

/-- A solution satisfying `HPlus` also satisfies `H`. -/
theorem PrimitiveSolution.HPlus.toH (h : PrimitiveSolution.HPlus n d k y ℓ) :
    PrimitiveSolution.H n d k y ℓ :=
  (PrimitiveSolution.HPlus_iff.mp h).1

/-- The length of a solution satisfying `H` is at least `10 ^ 8`. -/
theorem PrimitiveSolution.H.length_ge (h : PrimitiveSolution.H n d k y ℓ) : 10 ^ 8 ≤ k :=
  (PrimitiveSolution.H_iff.mp h).2.1

/-- The exponent of a solution satisfying `H` exceeds `Real.exp ((10 : ℝ) ^ k)`. -/
theorem PrimitiveSolution.H.exp_lt (h : PrimitiveSolution.H n d k y ℓ) :
    Real.exp ((10 : ℝ) ^ k) < (ℓ : ℝ) :=
  (PrimitiveSolution.H_iff.mp h).2.2

/-- The length of a solution satisfying `HPlus` is at least `2 * 10 ^ 10`. -/
theorem PrimitiveSolution.HPlus.length_ge (h : PrimitiveSolution.HPlus n d k y ℓ) :
    2 * 10 ^ 10 ≤ k :=
  (PrimitiveSolution.HPlus_iff.mp h).2

/-- Every term of a primitive solution is nonzero. -/
theorem PrimitiveSolution.progressionTerm_ne_zero (h : PrimitiveSolution n d k y ℓ) (hi : i < k) :
    n.progressionTerm d i ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (h.prod_eq_pow ▸ pow_ne_zero _ (left_ne_zero_of_mul h.mul_ne_zero))
    i (Finset.mem_range.mpr hi)

/-- At a prime at least the progression length, the full exponent divides the valuation of
each term. This also holds for a zero product, using the library's zero valuation at zero. -/
theorem dvd_padicValInt_progressionTerm (h : n.gcd d = 1)
    (hprod : ∏ j ∈ Finset.range k, n.progressionTerm d j = y ^ ℓ)
    (hp : q.Prime) (hq : k ≤ q) (hi : i < k) :
    ℓ ∣ padicValInt q (n.progressionTerm d i) :=
  Finset.dvd_padicValInt_of_prod_eq_pow (Finset.mem_range.mpr hi) hp hprod fun hqi _ hj hqj ↦
    Int.eq_of_dvd_progressionTerm_of_length_le h hq (Finset.mem_range.mp hj) hi hqj hqi

/-- The triples `(i, j, h)` of indices below `k` in strict arithmetic progression: `i < j` and
`i + h = 2 j`, so that `i < j < h` with equal positive spacing. -/
def progressionTriples (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.range k ×ˢ Finset.range k).filter
    fun t ↦ t.1 < t.2.1 ∧ t.1 + t.2.2 = 2 * t.2.1

variable {j h : ℕ}

@[simp]
theorem mem_progressionTriples :
    (i, j, h) ∈ progressionTriples k ↔ i < k ∧ j < k ∧ h < k ∧ i < j ∧ i + h = 2 * j := by
  simp [progressionTriples, and_assoc]

/-- The indices of a progression triple are strictly increasing. -/
theorem lt_and_lt_of_mem_progressionTriples (hm : (i, j, h) ∈ progressionTriples k) :
    i < j ∧ j < h := by
  rw [mem_progressionTriples] at hm
  omega

/-- The two gaps of a progression triple are equal and positive. -/
theorem sub_eq_sub_of_mem_progressionTriples (hm : (i, j, h) ∈ progressionTriples k) :
    j - i = h - j ∧ 0 < j - i := by
  rw [mem_progressionTriples] at hm
  omega

theorem progressionTriples_mono : Monotone progressionTriples := by
  intro k K hk ⟨i, j, h⟩
  simp only [mem_progressionTriples]
  omega

/-- There are progression triples below `k` exactly when `k ≥ 3`. -/
@[simp]
theorem progressionTriples_eq_empty_iff : progressionTriples k = ∅ ↔ k ≤ 2 := by
  refine ⟨fun he ↦ not_lt.mp fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have : (0, 1, 2) ∈ progressionTriples k := by
      rw [mem_progressionTriples]
      omega
    simp [he] at this
  · ext ⟨i, j, h⟩
    simp only [mem_progressionTriples, Finset.notMem_empty, iff_false]
    omega

end TauCeti.ProgressionPowers
