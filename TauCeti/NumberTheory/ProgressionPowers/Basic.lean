/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Data.Int.Progression
public import TauCeti.NumberTheory.Padics.PadicVal.Int
import Mathlib.Tactic.LinearCombination

/-!
# Perfect powers in primitive arithmetic progressions

A `PrimitiveSolution` is a nontrivial primitive progression whose product is an integer
power with prime exponent. Its terms are nonzero. A prime at least the progression length
divides at most one term by `Int.eq_of_dvd_progressionTerm_of_length_le`, so the exponent
divides each term's valuation at that prime.

The strict three-term progression triples `progressionTriples k` index the triples of terms
`(n + i d, n + j d, n + h d)` that are themselves in arithmetic progression, `i + h = 2 j`; each
such triple of terms gives a Frey curve.

The equal-sum quadruples `equalSumQuadruples k` index the outer pairs `(j₁, j₂)` and inner pairs
`(i₁, i₂)`, `j₁ < i₁ ≤ i₂ < j₂`, with `i₁ + i₂ = j₁ + j₂`. The products of the corresponding terms
(`progressionPairProduct`) then differ by `κ d²`, where
`κ = j₁ j₂ - i₁ i₂` (`quadrupleKappa`) is negative and less than `k²` in absolute value; each such
quadruple gives a second Frey curve. At a prime `p` with `k ≤ 2 p` not dividing `d`, the
exponent divides the valuation of the product of the two terms `p` indices apart
(`dvd_padicValInt_progressionPairProduct_add_of_le_two_mul`).

The predicates `PrimitiveSolution.H` and `PrimitiveSolution.HPlus` impose a
`Real.exp` lower bound on the exponent and successive lower bounds on the length.

See M. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
sums*, Lemma 3.1 and §§3.1–3.2.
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

/-- The quadruples `(j₁, i₁, i₂, j₂)` of indices below `k` with `j₁ < i₁ ≤ i₂ < j₂` and
`i₁ + i₂ = j₁ + j₂`: an outer pair and an inner pair of indices with equal sums. The inner indices
may coincide. -/
def equalSumQuadruples (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.range k ×ˢ Finset.range k ×ˢ Finset.range k).filter
    fun q ↦ q.1 < q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.1 + q.2.2.1 = q.1 + q.2.2.2

variable {j₁ i₁ i₂ j₂ : ℕ}

@[simp]
theorem mem_equalSumQuadruples :
    (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k ↔
      j₁ < k ∧ i₁ < k ∧ i₂ < k ∧ j₂ < k ∧ j₁ < i₁ ∧ i₁ ≤ i₂ ∧ i₂ < j₂ ∧ i₁ + i₂ = j₁ + j₂ := by
  simp [equalSumQuadruples, and_assoc]

/-- The inner and outer index pairs of an equal-sum quadruple have equal sums. -/
theorem add_eq_of_mem_equalSumQuadruples (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) :
    i₁ + i₂ = j₁ + j₂ :=
  ((mem_equalSumQuadruples ..).mp hm).2.2.2.2.2.2.2

theorem equalSumQuadruples_mono : Monotone equalSumQuadruples := by
  intro k K hk ⟨j₁, i₁, i₂, j₂⟩
  simp only [mem_equalSumQuadruples]
  omega

/-- There are equal-sum quadruples below `k` exactly when `k ≥ 3`. -/
@[simp]
theorem equalSumQuadruples_eq_empty_iff : equalSumQuadruples k = ∅ ↔ k ≤ 2 := by
  refine ⟨fun he ↦ not_lt.mp fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have : (0, 1, 1, 2) ∈ equalSumQuadruples k := by
      rw [mem_equalSumQuadruples]
      omega
    simp [he] at this
  · ext ⟨j₁, i₁, i₂, j₂⟩
    simp only [mem_equalSumQuadruples, Finset.notMem_empty, iff_false]
    omega

/-- The only equal-sum quadruple below `3` is `(0, 1, 1, 2)`. -/
theorem equalSumQuadruples_three : equalSumQuadruples 3 = {(0, 1, 1, 2)} := by
  decide

/-- The signed product difference `κ = j₁ j₂ - i₁ i₂` of the outer and inner index pairs of a
quadruple `(j₁, i₁, i₂, j₂)`. -/
def quadrupleKappa (j₁ i₁ i₂ j₂ : ℕ) : ℤ := j₁ * j₂ - i₁ * i₂

theorem quadrupleKappa_def : quadrupleKappa j₁ i₁ i₂ j₂ = j₁ * j₂ - i₁ * i₂ :=
  (rfl)

/-- For index pairs with equal sums, `κ = -(i₁ - j₁) (i₂ - j₁)`. -/
theorem quadrupleKappa_eq_neg_mul_of_add_eq (hs : i₁ + i₂ = j₁ + j₂) :
    quadrupleKappa j₁ i₁ i₂ j₂ = -(((i₁ : ℤ) - j₁) * ((i₂ : ℤ) - j₁)) := by
  have hs' : (i₁ : ℤ) + i₂ = j₁ + j₂ := by exact_mod_cast hs
  rw [quadrupleKappa_def]
  linear_combination -(j₁ : ℤ) * hs'

variable (n d) in
/-- The product `t_r t_s` of the terms at two indices `r` and `s`. For an equal-sum quadruple
`(j₁, i₁, i₂, j₂)` it gives the outer product `A = t_{j₁} t_{j₂}` and the inner product
`B = t_{i₁} t_{i₂}`. -/
def progressionPairProduct (r s : ℕ) : ℤ := n.progressionTerm d r * n.progressionTerm d s

theorem progressionPairProduct_def {r s : ℕ} :
    progressionPairProduct n d r s = n.progressionTerm d r * n.progressionTerm d s :=
  (rfl)

/-- **The product relation of index pairs with equal sums.** The outer and inner products differ
by `κ d²`: `A - B = t_{j₁} t_{j₂} - t_{i₁} t_{i₂} = κ d²`. -/
theorem progressionPairProduct_sub_progressionPairProduct (hs : i₁ + i₂ = j₁ + j₂) :
    progressionPairProduct n d j₁ j₂ - progressionPairProduct n d i₁ i₂ =
      quadrupleKappa j₁ i₁ i₂ j₂ * d ^ 2 := by
  rw [progressionPairProduct_def, progressionPairProduct_def,
    n.progressionTerm_mul_progressionTerm_sub_progressionTerm_mul_progressionTerm_of_add_eq d
      hs.symm, quadrupleKappa_def]

/-- The product of the terms at two indices below the length of a primitive solution is
nonzero. -/
theorem PrimitiveSolution.progressionPairProduct_ne_zero (hS : PrimitiveSolution n d k y ℓ)
    {r s : ℕ} (hr : r < k) (hs : s < k) : progressionPairProduct n d r s ≠ 0 := by
  rw [progressionPairProduct_def]
  exact _root_.mul_ne_zero (hS.progressionTerm_ne_zero hr) (hS.progressionTerm_ne_zero hs)

/-- At a prime at least the progression length, the exponent of a primitive progression power
divides the valuation of the product of the terms at any two indices below the length. -/
theorem dvd_padicValInt_progressionPairProduct (h : n.gcd d = 1)
    (hprod : ∏ j ∈ Finset.range k, n.progressionTerm d j = y ^ ℓ) (hp : q.Prime) (hq : k ≤ q)
    {r s : ℕ} (hr : r < k) (hs : s < k) :
    ℓ ∣ padicValInt q (progressionPairProduct n d r s) := by
  rw [progressionPairProduct_def]
  rcases eq_or_ne (n.progressionTerm d r) 0 with h₀ | h₀
  · simp [h₀]
  rcases eq_or_ne (n.progressionTerm d s) 0 with h₁ | h₁
  · simp [h₁]
  have := Fact.mk hp
  rw [padicValInt.mul h₀ h₁]
  exact dvd_add (dvd_padicValInt_progressionTerm h hprod hp hq hr)
    (dvd_padicValInt_progressionTerm h hprod hp hq hs)

/-- **At a prime `p` with `k ≤ 2 p` not dividing the difference, the exponent of a progression
power divides the valuation of the product of the terms `p` indices apart.** Both lie in the one
residue class of indices whose terms `p` divides, which has no other member below `k`. -/
theorem dvd_padicValInt_progressionPairProduct_add_of_le_two_mul
    (hprod : ∏ j ∈ Finset.range k, n.progressionTerm d j = y ^ ℓ) (hp : q.Prime)
    (hd : ¬ (q : ℤ) ∣ d) (hk : k ≤ 2 * q) (hik : i + q < k) :
    ℓ ∣ padicValInt q (progressionPairProduct n d i (i + q)) := by
  have hqZ := Nat.prime_iff_prime_int.mp hp
  by_cases hqi : (q : ℤ) ∣ n.progressionTerm d i
  swap
  · -- the terms `q` indices apart are congruent modulo `q`, so neither is divisible by `q`
    have hqi' : ¬ (q : ℤ) ∣ n.progressionTerm d (i + q) := fun h ↦ hqi <| by
      have : n.progressionTerm d i = n.progressionTerm d (i + q) - q * d := by
        simp only [Int.progressionTerm_def]
        push_cast
        ring
      rw [this]
      exact dvd_sub h (dvd_mul_right _ _)
    rw [progressionPairProduct_def, padicValInt.eq_zero_of_not_dvd (hqZ.not_dvd_mul hqi hqi')]
    exact dvd_zero _
  have hne : i ≠ i + q := by
    have := hp.pos
    omega
  rw [progressionPairProduct_def, ← Finset.prod_pair hne]
  refine Finset.dvd_padicValInt_prod_of_prod_eq_pow (fun r hr ↦ ?_) hp hprod fun r hr hqr ↦ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_range]
    omega
  -- an index whose term `q` divides is congruent to `i` modulo `q`
  rw [Finset.mem_range] at hr
  have hdvd : (q : ℤ) ∣ ((r : ℤ) - i) * d := by
    have : ((r : ℤ) - i) * d = n.progressionTerm d r - n.progressionTerm d i := by
      simp only [Int.progressionTerm_def]
      ring
    rw [this]
    exact dvd_sub hqr hqi
  have hmod : i % q = r % q := Nat.modEq_iff_dvd.mpr ((hqZ.dvd_or_dvd hdvd).resolve_right hd)
  rw [Nat.mod_eq_of_lt (by omega : i < q)] at hmod
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_ge r q with hrq | hrq
  · rw [Nat.mod_eq_of_lt hrq] at hmod
    omega
  · rw [Nat.mod_eq_sub_mod hrq, Nat.mod_eq_of_lt (by omega)] at hmod
    omega

/-- The signed product difference of an equal-sum quadruple is negative. -/
theorem quadrupleKappa_neg (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) :
    quadrupleKappa j₁ i₁ i₂ j₂ < 0 := by
  obtain ⟨-, -, -, -, hj, hi, -, hs⟩ := (mem_equalSumQuadruples ..).mp hm
  rw [quadrupleKappa_eq_neg_mul_of_add_eq hs, neg_neg_iff_pos]
  exact mul_pos (by omega) (by omega)

/-- The signed product difference of an equal-sum quadruple is nonzero. -/
theorem quadrupleKappa_ne_zero (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) :
    quadrupleKappa j₁ i₁ i₂ j₂ ≠ 0 :=
  (quadrupleKappa_neg hm).ne

/-- The signed product difference of an equal-sum quadruple below `k` is less than `k²` in
absolute value. -/
theorem abs_quadrupleKappa_lt (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) :
    |quadrupleKappa j₁ i₁ i₂ j₂| < (k : ℤ) ^ 2 := by
  rw [abs_of_neg (quadrupleKappa_neg hm), quadrupleKappa_def]
  obtain ⟨-, hi₁, hi₂, -⟩ := (mem_equalSumQuadruples ..).mp hm
  have h1 : (i₁ : ℤ) < k := by exact_mod_cast hi₁
  have h2 : (i₂ : ℤ) < k := by exact_mod_cast hi₂
  have hlt : (i₁ : ℤ) * i₂ < k ^ 2 := by
    rw [sq]
    exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have : (0 : ℤ) ≤ j₁ * j₂ := by positivity
  linarith

end TauCeti.ProgressionPowers
