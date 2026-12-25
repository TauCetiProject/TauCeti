/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.PrimeFin

/-!
# Rough numbers, sifted sums, and Buchstab's identity

For a real sifting level `z`, a natural number `n` is **`z`-rough** (`IsRough z n`) if `n ≠ 0`
and every prime `p ∣ n` satisfies `z ≤ p`. Notice that `1` is `z`-rough for every `z` and every
nonzero `n` is `z`-rough for `z ≤ 2`; this differs from Mathlib's `Nat.roughNumbersUpTo`, which
collects numbers that are not smooth (have at least one large prime factor).

Given a finitely supported weight `w : ℕ →₀ M`, a modulus `d : ℕ`, and a sifting level `z : ℝ`,
the **sifted sum** `siftedSum w d z` is

`S(w; d, z) = ∑_{d ∣ m, IsRough z (m / d)} w(m)`.

Because `0` is never `z`-rough, the index `m = 0` is automatically excluded.

## Main definitions

* `TauCeti.PrimeDetectingSieve.IsRough z n`: `n ≠ 0` and every prime factor of `n` is at least `z`.
* `TauCeti.PrimeDetectingSieve.siftedSum w d z`: the sifted sum `S(w; d, z)`.

## Main results

* `TauCeti.PrimeDetectingSieve.isRough_iff_coprime_prod_primes`: for `n ≠ 0`, `IsRough z n` is
  equivalent to coprimality with `P(z) = ∏_{p < z} p`.
* `TauCeti.PrimeDetectingSieve.siftedSum_add`, `TauCeti.PrimeDetectingSieve.siftedSum_smul`,
  `TauCeti.PrimeDetectingSieve.siftedSum_eq_siftedSum_one`: linearity and dilation invariance.
* `TauCeti.PrimeDetectingSieve.siftedSum_of_le_two`, `TauCeti.PrimeDetectingSieve.siftedSum_of_lt`,
  `TauCeti.PrimeDetectingSieve.siftedSum_one_of_sqrt_lt`: evaluation for `z ≤ 2`, `x < d * z`,
  and `√x < z` (reduction to primes).
* `TauCeti.PrimeDetectingSieve.siftedSum_le_siftedSum_of_le`: monotonicity in `z` for nonnegative
  weights.
* `TauCeti.PrimeDetectingSieve.siftedSum_eq_sum_moebius` and
  `TauCeti.PrimeDetectingSieve.siftedSum_eq_sum_moebius_mul`: Legendre's identity.
* `TauCeti.PrimeDetectingSieve.siftedSum_buchstab` and
  `TauCeti.PrimeDetectingSieve.siftedSum_buchstab_iterate`: Buchstab's identity and its `k`-fold
  iteration.

## References

* G. Harman, *Prime-Detecting Sieves*, London Mathematical Society Monographs **33**, Princeton
  University Press (2007), Chapter 1.
* J. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications **57** (2010),
  Chapter 1.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TauCeti.PrimeDetectingSieve

/-! ### Rough numbers -/

/-- A natural number `n` is `z`-rough if `n ≠ 0` and every prime dividing `n` is at least `z`. -/
def IsRough (z : ℝ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)

/-- Unfolding `IsRough`. -/
theorem isRough_iff {z : ℝ} {n : ℕ} :
    IsRough z n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ) :=
  Iff.rfl

/-- Characterization of `IsRough` in terms of `Nat.primeFactors`. -/
theorem isRough_iff_primeFactors {z : ℝ} {n : ℕ} :
    IsRough z n ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactors, z ≤ (p : ℝ) := by
  simp only [isRough_iff, Nat.mem_primeFactors]
  exact ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun p hp ↦ h p hp.1 hp.2.1⟩,
    fun ⟨hn, h⟩ ↦ ⟨hn, fun p hp hpn ↦ h p ⟨hp, hpn, hn⟩⟩⟩

/-- A `z`-rough natural number is nonzero. -/
theorem IsRough.ne_zero {z : ℝ} {n : ℕ} (h : IsRough z n) : n ≠ 0 :=
  h.1

/-- A `z`-rough natural number is positive. -/
theorem IsRough.pos {z : ℝ} {n : ℕ} (h : IsRough z n) : 0 < n :=
  Nat.pos_of_ne_zero h.1

/-- `0` is never `z`-rough. -/
@[simp]
theorem not_isRough_zero (z : ℝ) : ¬IsRough z 0 :=
  fun h ↦ h.1 rfl

/-- `1` is `z`-rough for every real `z`. -/
@[simp]
theorem isRough_one (z : ℝ) : IsRough z 1 :=
  ⟨one_ne_zero, fun _ hp h ↦ (hp.not_dvd_one h).elim⟩

/-- Every nonzero natural number is `z`-rough when `z ≤ 2`. -/
theorem isRough_of_le_two {z : ℝ} (hz : z ≤ 2) {n : ℕ} (hn : n ≠ 0) : IsRough z n :=
  ⟨hn, fun _ hp _ ↦ hz.trans (by exact_mod_cast hp.two_le)⟩

/-- Roughness is antitone in the sifting level `z`. -/
theorem IsRough.mono {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) {n : ℕ} (hn : IsRough z₂ n) : IsRough z₁ n :=
  ⟨hn.1, fun p hp hpn ↦ h.trans (hn.2 p hp hpn)⟩

/-- Every divisor of a `z`-rough number is `z`-rough. -/
theorem IsRough.of_dvd {z : ℝ} {m n : ℕ} (h : IsRough z n) (hmn : m ∣ n) : IsRough z m :=
  ⟨fun hm ↦ h.1 (zero_dvd_iff.1 (hm ▸ hmn)), fun p hp hpm ↦ h.2 p hp (hpm.trans hmn)⟩

/-- A product is `z`-rough if and only if both factors are `z`-rough. -/
theorem isRough_mul_iff {z : ℝ} {m n : ℕ} :
    IsRough z (m * n) ↔ IsRough z m ∧ IsRough z n := by
  refine ⟨fun h ↦ ⟨h.of_dvd (dvd_mul_right m n), h.of_dvd (dvd_mul_left n m)⟩, fun ⟨hm, hn⟩ ↦ ?_⟩
  refine ⟨mul_ne_zero hm.1 hn.1, fun p hp hpmn ↦ ?_⟩
  rcases hp.dvd_mul.1 hpmn with hpm | hpn
  · exact hm.2 p hp hpm
  · exact hn.2 p hp hpn

/-- A prime `p` is `z`-rough if and only if `z ≤ p`. -/
theorem isRough_prime_iff {z : ℝ} {p : ℕ} (hp : p.Prime) : IsRough z p ↔ z ≤ (p : ℝ) := by
  refine ⟨fun h ↦ h.2 p hp dvd_rfl, fun hz ↦ ⟨hp.ne_zero, fun q hq hqp ↦ ?_⟩⟩
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hqp]
  exact hz

/-- For `n ≥ 2`, `n` is `z`-rough if and only if its least prime factor is at least `z`. -/
theorem isRough_iff_le_minFac {z : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    IsRough z n ↔ z ≤ (n.minFac : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  refine ⟨fun h ↦ h.2 n.minFac (Nat.minFac_prime hn1) (Nat.minFac_dvd n), fun hz ↦ ⟨hn0, ?_⟩⟩
  intro p hp hpn
  exact hz.trans (Nat.cast_le.2 (Nat.minFac_le_of_dvd hp.two_le hpn))

/-- A `z`-rough natural number strictly smaller than `z` must be `1`. -/
theorem IsRough.eq_one_of_lt {z : ℝ} {n : ℕ} (h : IsRough z n) (hn : (n : ℝ) < z) : n = 1 := by
  by_contra hn1
  have h2 : 2 ≤ n := by have := h.pos; omega
  have hle : z ≤ (n.minFac : ℝ) := (isRough_iff_le_minFac h2).1 h
  have hfac : (n.minFac : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.minFac_le h.pos)
  linarith

/-- If `n` is `z`-rough with `n ≤ x` and `√x < z`, then `n = 1` or `n` is prime. -/
theorem IsRough.eq_one_or_prime_of_sqrt_lt {z x : ℝ} {n : ℕ} (h : IsRough z n)
    (hn : (n : ℝ) ≤ x) (hz : Real.sqrt x < z) : n = 1 ∨ n.Prime := by
  by_cases hn1 : n = 1
  · exact Or.inl hn1
  · right
    by_contra hnp
    have h2 : 2 ≤ n := by have := h.pos; omega
    have hsq : ((n.minFac : ℝ) ^ 2) ≤ (n : ℝ) := by
      exact_mod_cast Nat.minFac_sq_le_self h.pos hnp
    have hle : (n.minFac : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg n.minFac)]
      exact Real.sqrt_le_sqrt (hsq.trans hn)
    have hrough : z ≤ (n.minFac : ℝ) := (isRough_iff_le_minFac h2).1 h
    linarith

/-- For `n ≠ 0`, `n` is `z`-rough if and only if `n` is coprime to `∏_{p < z} p`. -/
theorem isRough_iff_coprime_prod_primes {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    IsRough z n ↔ n.Coprime (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, p) := by
  rw [Nat.coprime_prod_right_iff, isRough_iff]
  constructor
  · rintro ⟨-, h⟩ p hp
    simp only [mem_filter, mem_range, Nat.lt_ceil] at hp
    exact (hp.2.coprime_iff_not_dvd.2 fun hpn ↦ (h p hp.2 hpn).not_gt hp.1).symm
  · intro h
    refine ⟨hn, fun p hp hpn ↦ not_lt.1 fun hlt ↦ ?_⟩
    have hmem : p ∈ (range ⌈z⌉₊).filter Nat.Prime :=
      mem_filter.2 ⟨mem_range.2 (Nat.lt_ceil.2 hlt), hp⟩
    exact (hp.coprime_iff_not_dvd.1 (h p hmem).symm) hpn

/-! ### Sifted sums -/

/-- The sifted sum `S(w; d, z)`: the sum of `w m` over `m ∈ w.support` divisible by `d` such that
`m / d` is `z`-rough. Since `0` is not `z`-rough, `m = 0` is excluded automatically. -/
noncomputable def siftedSum {M : Type*} [AddCommMonoid M] (w : ℕ →₀ M) (d : ℕ) (z : ℝ) : M := by
  classical
  exact ∑ m ∈ w.support with d ∣ m ∧ IsRough z (m / d), w m

/-- The defining formula of `siftedSum`. -/
theorem siftedSum_def {M : Type*} [AddCommMonoid M] (w : ℕ →₀ M) (d : ℕ) (z : ℝ)
    [DecidablePred fun m ↦ d ∣ m ∧ IsRough z (m / d)] :
    siftedSum w d z = ∑ m ∈ w.support with d ∣ m ∧ IsRough z (m / d), w m := by
  unfold siftedSum
  congr!

/-- `siftedSum w d z` may be computed over any finset containing `w.support`. -/
theorem siftedSum_eq_sum_of_subset {M : Type*} [AddCommMonoid M] {w : ℕ →₀ M} {s : Finset ℕ}
    (hs : w.support ⊆ s) (d : ℕ) (z : ℝ)
    [DecidablePred fun m ↦ d ∣ m ∧ IsRough z (m / d)] :
    siftedSum w d z = ∑ m ∈ s with d ∣ m ∧ IsRough z (m / d), w m := by
  rw [siftedSum_def]
  exact sum_subset (filter_subset_filter _ hs) fun m hm hmw ↦ by
    simp only [mem_filter, Finsupp.mem_support_iff, not_and] at hm hmw
    by_contra h
    exact hmw h hm.2.1 hm.2.2

/-- The sifted sum of the zero weight is `0`. -/
@[simp]
theorem siftedSum_zero_weight {M : Type*} [AddCommMonoid M] (d : ℕ) (z : ℝ) :
    siftedSum (0 : ℕ →₀ M) d z = 0 := by
  classical
  simp [siftedSum_def]

/-- The sifted sum at modulus `0` is `0`. -/
@[simp]
theorem siftedSum_zero_div {M : Type*} [AddCommMonoid M] (w : ℕ →₀ M) (z : ℝ) :
    siftedSum w 0 z = 0 := by
  classical
  rw [siftedSum_def]
  exact sum_eq_zero fun m hm ↦ by simp at hm

/-- `siftedSum` is additive in the weight `w`. -/
theorem siftedSum_add {M : Type*} [AddCommMonoid M] (w₁ w₂ : ℕ →₀ M) (d : ℕ) (z : ℝ) :
    siftedSum (w₁ + w₂) d z = siftedSum w₁ d z + siftedSum w₂ d z := by
  classical
  let s := w₁.support ∪ w₂.support
  rw [siftedSum_eq_sum_of_subset (s := s) (Finsupp.support_add),
    siftedSum_eq_sum_of_subset (s := s) subset_union_left,
    siftedSum_eq_sum_of_subset (s := s) subset_union_right, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ rfl

/-- `siftedSum` commutes with scalar multiplication of the weight `w`. -/
theorem siftedSum_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : R) (w : ℕ →₀ M) (d : ℕ) (z : ℝ) :
    siftedSum (c • w) d z = c • siftedSum w d z := by
  classical
  rw [siftedSum_eq_sum_of_subset (s := w.support) (Finsupp.support_smul), siftedSum_def, smul_sum]
  exact sum_congr rfl fun _ _ ↦ rfl

/-- `siftedSum` commutes with negation of the weight `w`. -/
theorem siftedSum_neg {M : Type*} [AddCommGroup M] (w : ℕ →₀ M) (d : ℕ) (z : ℝ) :
    siftedSum (-w) d z = -siftedSum w d z := by
  classical
  rw [siftedSum_eq_sum_of_subset (s := w.support) (by simp), siftedSum_def, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ rfl

/-- `siftedSum` respects subtraction of weights. -/
theorem siftedSum_sub {M : Type*} [AddCommGroup M] (w₁ w₂ : ℕ →₀ M) (d : ℕ) (z : ℝ) :
    siftedSum (w₁ - w₂) d z = siftedSum w₁ d z - siftedSum w₂ d z := by
  rw [sub_eq_add_neg, siftedSum_add, siftedSum_neg, sub_eq_add_neg]

/-- Dilation invariance: if `w'(n) = w(d n)` for all `n ≠ 0`, then `S(w; d, z) = S(w'; 1, z)`.
At `d = 0`, finite support of `w'` forces `w 0 = 0` and hence both sides vanish. -/
theorem siftedSum_eq_siftedSum_one {M : Type*} [AddCommMonoid M] {w w' : ℕ →₀ M} {d : ℕ}
    (hw : ∀ n ≠ 0, w' n = w (d * n)) (z : ℝ) :
    siftedSum w d z = siftedSum w' 1 z := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · rw [siftedSum_zero_div, siftedSum_def]
    symm
    have hw0 : w 0 = 0 := by
      let N := w'.support.sup id + 1
      have hN0 : N ≠ 0 := Nat.succ_ne_zero _
      have hNnot : N ∉ w'.support := fun h ↦ by
        have := Finset.le_sup (f := id) h; dsimp at this; omega
      have h0 : w' N = 0 := Finsupp.notMem_support_iff.1 hNnot
      simpa [h0] using (hw N hN0).symm
    exact sum_eq_zero fun m hm ↦ by
      have hm0 : m ≠ 0 := by simpa using (mem_filter.1 hm).2.2.ne_zero
      simpa [hw0] using hw m hm0
  · rw [siftedSum_def, siftedSum_def]
    refine sum_nbij' (· / d) (d * ·) (fun m hm ↦ ?_) (fun n hn ↦ ?_) (fun m hm ↦ ?_)
      (fun n _ ↦ Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hd)) (fun m hm ↦ ?_)
    · simp only [mem_filter, Finsupp.mem_support_iff] at hm ⊢
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hm.2.1
      exact ⟨by rw [hw _ hm.2.2.ne_zero, hmul]; exact hm.1, one_dvd _, by simpa using hm.2.2⟩
    · simp only [mem_filter, Finsupp.mem_support_iff, Nat.div_one] at hn ⊢
      exact ⟨by rw [← hw n hn.2.2.ne_zero]; exact hn.1, dvd_mul_right d n,
        by rw [Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hd)]; exact hn.2.2⟩
    · exact Nat.mul_div_cancel' (mem_filter.1 hm).2.1
    · have hm' := (mem_filter.1 hm).2
      rw [hw _ hm'.2.ne_zero, Nat.mul_div_cancel' hm'.1]

/-- For `z ≤ 2`, roughness imposes no condition beyond `m ≠ 0`, so
`S(w; d, z) = ∑_{m ≠ 0, d ∣ m} w(m)`. -/
theorem siftedSum_of_le_two {M : Type*} [AddCommMonoid M] (w : ℕ →₀ M) (d : ℕ) {z : ℝ}
    (hz : z ≤ 2) :
    siftedSum w d z = ∑ m ∈ w.support with m ≠ 0 ∧ d ∣ m, w m := by
  classical
  rw [siftedSum_def]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [mem_filter]
  constructor <;> intro h
  · refine ⟨h.1, ?_, h.2.1⟩
    intro hm0
    have := h.2.2.ne_zero
    simp [hm0] at this
  · refine ⟨h.1, h.2.2, isRough_of_le_two hz ?_⟩
    rcases h.2.2 with ⟨k, rfl⟩
    intro hk
    have hd0 : d ≠ 0 := fun hd ↦ h.2.1 (by simp [hd])
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd0)] at hk
    exact h.2.1 (by simp [hk])

/-- If `w` is supported in `[0, x]` and `x < d * z`, then the only possible `z`-rough quotient
`m / d` is `1`, so `S(w; d, z) = w d`. -/
theorem siftedSum_of_lt {M : Type*} [AddCommMonoid M] (w : ℕ →₀ M) (d : ℕ) {x z : ℝ}
    (hw : ∀ m ∈ w.support, (m : ℝ) ≤ x) (hdz : x < (d : ℝ) * z) :
    siftedSum w d z = w d := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · have hsup : w.support = ∅ := eq_empty_iff_forall_notMem.2 fun m hm ↦ by
      have := hw m hm; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; simp at hdz; linarith
    have hw0 : w = 0 := Finsupp.support_eq_empty.1 hsup
    simp [hw0]
  · have huniq : ∀ m ∈ w.support, d ∣ m → IsRough z (m / d) → m = d := fun m hm hdm hr ↦ by
      have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdm
      have hlt : ((m / d : ℕ) : ℝ) < z :=
        lt_of_mul_lt_mul_left (hmul.symm ▸ (hw m hm).trans_lt hdz) (Nat.cast_nonneg d)
      rw [← Nat.mul_div_cancel' hdm, hr.eq_one_of_lt hlt, mul_one]
    rw [siftedSum_def]
    by_cases hdw : d ∈ w.support
    · refine sum_eq_single d (fun m hm hmd ↦ ?_) (fun h ↦ ?_)
      · simp only [mem_filter] at hm
        exact (hmd (huniq m hm.1 hm.2.1 hm.2.2)).elim
      · have hd1 : IsRough z (d / d) := by rw [Nat.div_self (Nat.pos_of_ne_zero hd)]; simp
        exact (h (mem_filter.2 ⟨hdw, dvd_rfl, hd1⟩)).elim
    · rw [Finsupp.notMem_support_iff.1 hdw]
      exact sum_eq_zero fun m hm ↦ by
        simp only [mem_filter] at hm
        exact (hdw (huniq m hm.1 hm.2.1 hm.2.2 ▸ hm.1)).elim

/-- Monotonicity in the sifting level: for a nonnegative weight `w` and `z₁ ≤ z₂`,
`S(w; d, z₂) ≤ S(w; d, z₁)`. -/
theorem siftedSum_le_siftedSum_of_le {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {w : ℕ →₀ M} (hw : ∀ n, 0 ≤ w n) (d : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    siftedSum w d z₂ ≤ siftedSum w d z₁ := by
  classical
  rw [siftedSum_def, siftedSum_def]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hw m
  simp only [mem_filter] at hm ⊢
  exact ⟨hm.1, hm.2.1, hm.2.2.mono hz⟩

/-- Reduction to primes: if `w` is supported in `[0, x]` and `√x < z`, then
`S(w; 1, z) = w(1) + ∑_{p ≥ z} w(p)`. -/
theorem siftedSum_one_of_sqrt_lt {M : Type*} [AddCommMonoid M] (w : ℕ →₀ M) {x z : ℝ}
    (hw : ∀ m ∈ w.support, (m : ℝ) ≤ x) (hz : Real.sqrt x < z) :
    siftedSum w 1 z = w 1 + ∑ p ∈ w.support with Nat.Prime p ∧ z ≤ (p : ℝ), w p := by
  classical
  rw [siftedSum_def]
  have hfilt : {m ∈ w.support | 1 ∣ m ∧ IsRough z (m / 1)} =
      {m ∈ w.support | m = 1 ∨ (Nat.Prime m ∧ z ≤ (m : ℝ))} := by
    ext m
    simp only [mem_filter, one_dvd, Nat.div_one, true_and]
    refine ⟨fun ⟨hm, hr⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩⟩
    · rcases hr.eq_one_or_prime_of_sqrt_lt (hw m hm) hz with rfl | hp
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, (isRough_prime_iff hp).1 hr⟩
    · rcases h with rfl | ⟨hp, hpz⟩
      · exact isRough_one z
      · exact (isRough_prime_iff hp).2 hpz
  rw [hfilt]
  have hdisj : Disjoint {m ∈ w.support | m = 1} {m ∈ w.support | Nat.Prime m ∧ z ≤ (m : ℝ)} :=
    disjoint_left.2 fun m h1 h2 ↦ by
      have hm1 : m = 1 := (mem_filter.1 h1).2
      exact (mem_filter.1 h2).2.1.ne_one hm1
  have hunion : {m ∈ w.support | m = 1 ∨ (Nat.Prime m ∧ z ≤ (m : ℝ))} =
      {m ∈ w.support | m = 1} ∪ {m ∈ w.support | Nat.Prime m ∧ z ≤ (m : ℝ)} := by
    ext m; simp [and_or_left]
  rw [hunion, sum_union hdisj]
  congr 1
  by_cases h1 : 1 ∈ w.support
  · rw [show {m ∈ w.support | m = 1} = {1} by
      ext m; simp only [mem_filter, mem_singleton]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h1, h⟩⟩,
      sum_singleton]
  · rw [Finsupp.notMem_support_iff.1 h1, show {m ∈ w.support | m = 1} = ∅ by
      ext m; simp only [mem_filter, notMem_empty, iff_false, not_and]; rintro hm rfl; exact h1 hm,
      sum_empty]

/-! ### Legendre's identity -/

/-- **Legendre's identity** for a finitely supported weight in any additive commutative group:
`S(w; d, z) = ∑_{e ∣ P(z)} μ(e) • ∑_{m ≠ 0, d e ∣ m} w(m)`, where `P(z) = ∏_{p < z} p`. -/
theorem siftedSum_eq_sum_moebius {M : Type*} [AddCommGroup M] (w : ℕ →₀ M) (d : ℕ) (z : ℝ) :
    siftedSum w d z =
      ∑ e ∈ (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, p).divisors,
        μ e • ∑ m ∈ w.support with m ≠ 0 ∧ d * e ∣ m, w m := by
  classical
  set P : ℕ := ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, p
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun p hp ↦ (mem_filter.1 hp).2.ne_zero
  rcases eq_or_ne d 0 with rfl | hd
  · rw [siftedSum_zero_div]
    symm
    exact sum_eq_zero fun e _ ↦ by
      rw [show {m ∈ w.support | m ≠ 0 ∧ 0 * e ∣ m} = ∅ by ext m; simp, sum_empty, smul_zero]
  · have hmob (n : ℕ) : (∑ e ∈ P.divisors with e ∣ n, μ e) = if n.Coprime P then 1 else 0 := by
      have hfilt : {e ∈ P.divisors | e ∣ n} = (n.gcd P).divisors := by
        ext e; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨⟨heP, _⟩, hen⟩ ↦ ⟨⟨hen, heP⟩, fun h ↦ hP0 (Nat.gcd_eq_zero_iff.1 h).2⟩,
          fun ⟨⟨hen, heP⟩, _⟩ ↦ ⟨⟨heP, hP0⟩, hen⟩⟩
      have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f (n.gcd P)) moebius_mul_coe_zeta
      simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      rw [hfilt, h]
    have hrhs : ∑ e ∈ P.divisors, μ e • ∑ m ∈ w.support with m ≠ 0 ∧ d * e ∣ m, w m =
        ∑ m ∈ w.support with m ≠ 0 ∧ d ∣ m, (∑ e ∈ P.divisors with e ∣ m / d, μ e) • w m := by
      simp_rw [smul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun m _ ↦ ?_
      split_ifs with hmd
      · rw [sum_smul]
        refine sum_congr rfl fun e _ ↦ ?_
        have hiff : (m ≠ 0 ∧ d * e ∣ m) ↔ e ∣ m / d := by
          refine ⟨fun ⟨_, hde⟩ ↦ (Nat.dvd_div_iff_mul_dvd hmd.2).2 hde,
            fun hed ↦ ⟨hmd.1, (Nat.dvd_div_iff_mul_dvd hmd.2).1 hed⟩⟩
        simp [hiff]
      · refine sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ hmd ⟨h.1, (dvd_mul_right d e).trans h.2⟩
    rw [hrhs, siftedSum_def, sum_filter, sum_filter]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases hmd : m ≠ 0 ∧ d ∣ m
    · have hq0 : m / d ≠ 0 := by
        rcases hmd.2 with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd)]
        exact fun hk ↦ hmd.1 (by simp [hk])
      have hcop : (m / d).Coprime P ↔ IsRough z (m / d) :=
        (isRough_iff_coprime_prod_primes hq0).symm
      rw [ite_eq_left hmd, hmob (m / d)]
      by_cases hr : IsRough z (m / d) <;> simp [hmd.2, hr, hcop]
    · rw [ite_eq_right hmd, ite_eq_right fun h ↦ hmd ⟨fun hm0 ↦ h.2.ne_zero (by simp [hm0]), h.1⟩]

/-- **Legendre's identity** in ring form: for `w : ℕ →₀ R` over a non-associative ring `R`,
`S(w; d, z) = ∑_{e ∣ P(z)} μ(e) * ∑_{m ≠ 0, d e ∣ m} w(m)`. -/
theorem siftedSum_eq_sum_moebius_mul {R : Type*} [NonAssocRing R] (w : ℕ →₀ R) (d : ℕ) (z : ℝ) :
    siftedSum w d z =
      ∑ e ∈ (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, p).divisors,
        (μ e : R) * ∑ m ∈ w.support with m ≠ 0 ∧ d * e ∣ m, w m := by
  simpa only [zsmul_eq_mul] using siftedSum_eq_sum_moebius w d z

/-! ### Buchstab's identity -/

/-- Disjointness of the Buchstab fibers `{m ∈ s | d * p ∣ m ∧ IsRough p (m / (d * p))}` over
distinct primes `p`. -/
private theorem pairwiseDisjoint_buchstab_fibers (s : Finset ℕ) (d : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) [∀ p, DecidablePred fun m ↦ d * p ∣ m ∧ IsRough p (m / (d * p))] :
    (P : Set ℕ).PairwiseDisjoint fun p ↦ {m ∈ s | d * p ∣ m ∧ IsRough p (m / (d * p))} := by
  intro p hp q hq hpq
  refine disjoint_left.2 fun m hm1 hm2 ↦ hpq ?_
  have hp' := hP p hp
  have hq' := hP q hq
  have h1 := (mem_filter.1 hm1).2
  have h2 := (mem_filter.1 hm2).2
  have hmn1 : p ∣ m / d := (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right d p).trans h1.1)).2 h1.1
  have hmn2 : q ∣ m / d := (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right d q).trans h2.1)).2 h2.1
  have hq_le : q ≤ p := by
    rcases hp'.dvd_mul.1 (by rwa [Nat.mul_div_cancel' hmn2]) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hp' hq').1 h).ge
    · exact Nat.cast_le.1 (h2.2.2 p hp' ((Nat.div_div_eq_div_mul m d q) ▸ h))
  have hp_le : p ≤ q := by
    rcases hq'.dvd_mul.1 (by rwa [Nat.mul_div_cancel' hmn1]) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hq' hp').1 h).ge
    · exact Nat.cast_le.1 (h1.2.2 q hq' ((Nat.div_div_eq_div_mul m d p) ▸ h))
  exact le_antisymm hp_le hq_le

/-- Partition of the `z₁`-rough but not `z₂`-rough multiples of `d` in `s` by their least prime
factor `p ∈ [z₁, z₂)`. -/
private theorem biUnion_buchstab_fibers (s : Finset ℕ) (d : ℕ) {z₁ z₂ : ℝ}
    [DecidablePred fun m ↦ d ∣ m ∧ IsRough z₁ (m / d) ∧ ¬IsRough z₂ (m / d)]
    [∀ p, DecidablePred fun m ↦ d * p ∣ m ∧ IsRough p (m / (d * p))] :
    ((range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)).biUnion
        (fun p ↦ {m ∈ s | d * p ∣ m ∧ IsRough p (m / (d * p))}) =
      {m ∈ s | d ∣ m ∧ IsRough z₁ (m / d) ∧ ¬IsRough z₂ (m / d)} := by
  ext m
  simp only [mem_biUnion, mem_filter, mem_range, Nat.lt_ceil]
  constructor
  · rintro ⟨p, ⟨hpz2, hp, hpz1⟩, hms, hdpm, hrp⟩
    have hdm : d ∣ m := (dvd_mul_right d p).trans hdpm
    have hpm : p ∣ m / d := (Nat.dvd_div_iff_mul_dvd hdm).2 hdpm
    have hmq : m / d = p * (m / (d * p)) := by
      rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hpm]
    have hr1 : IsRough z₁ (m / d) := by
      rw [hmq]; exact isRough_mul_iff.2 ⟨(isRough_prime_iff hp).2 hpz1, hrp.mono hpz1⟩
    exact ⟨hms, hdm, hr1, fun hr2 ↦ (hr2.2 p hp hpm).not_gt hpz2⟩
  · rintro ⟨hms, hdm, hr1, hnr2⟩
    have hn1 : m / d ≠ 1 := fun h1 ↦ hnr2 (h1 ▸ isRough_one z₂)
    have h2 : 2 ≤ m / d := by have := hr1.pos; omega
    set p := (m / d).minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpm : p ∣ m / d := Nat.minFac_dvd (m / d)
    have hpz2 : (p : ℝ) < z₂ := lt_of_not_ge fun hge ↦ hnr2 ((isRough_iff_le_minFac h2).2 hge)
    have hdpm : d * p ∣ m := (Nat.dvd_div_iff_mul_dvd hdm).1 hpm
    have hrp : IsRough p (m / (d * p)) := by
      rw [← Nat.div_div_eq_div_mul]
      exact ((isRough_iff_le_minFac h2).2 le_rfl).of_dvd (Nat.div_dvd_of_dvd hpm)
    exact ⟨p, ⟨hpz2, hp, hr1.2 p hp hpm⟩, hms, hdpm, hrp⟩

/-- **Buchstab's identity**: for `z₁ ≤ z₂`,
`S(w; d, z₂) = S(w; d, z₁) - ∑_{z₁ ≤ p < z₂} S(w; d p, p)`. -/
theorem siftedSum_buchstab {M : Type*} [AddCommGroup M] (w : ℕ →₀ M) (d : ℕ)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    siftedSum w d z₂ = siftedSum w d z₁ -
      ∑ p ∈ (range ⌈z₂⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)),
        siftedSum w (d * p) p := by
  classical
  rw [eq_sub_iff_add_eq, siftedSum_def, siftedSum_def]
  simp_rw [siftedSum_def]
  set P := (range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)
  set A := {m ∈ w.support | d ∣ m ∧ IsRough z₂ (m / d)}
  set B := {m ∈ w.support | d ∣ m ∧ IsRough z₁ (m / d) ∧ ¬IsRough z₂ (m / d)}
  have hA_disj : Disjoint A B :=
    disjoint_left.2 fun m h1 h2 ↦ (mem_filter.1 h2).2.2.2 (mem_filter.1 h1).2.2
  have hAB : A ∪ B = {m ∈ w.support | d ∣ m ∧ IsRough z₁ (m / d)} := by
    ext m; simp only [A, B, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1, h.2.2.mono hz⟩) fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
      fun h ↦ ?_⟩
    by_cases hr2 : IsRough z₂ (m / d)
    · exact Or.inl ⟨h.1, h.2.1, hr2⟩
    · exact Or.inr ⟨h.1, h.2.1, h.2.2, hr2⟩
  have hdisj := pairwiseDisjoint_buchstab_fibers w.support d P fun p hp ↦ (mem_filter.1 hp).2.1
  rw [← sum_biUnion hdisj, biUnion_buchstab_fibers, ← sum_union hA_disj, hAB]

/-- Reindexing pairs `(S, q)` with `S ∈ powersetCard (k + 1) P`, `q ∈ P`, `q < min S` as
subsets `T ∈ powersetCard (k + 2) P` via `insert q S` and `T.erase (min T)`. -/
private theorem sum_powersetCard_insert_min {M : Type*} [AddCommMonoid M] (P : Finset ℕ) (k : ℕ)
    (f : Finset ℕ → ℕ → M) :
    ∑ S ∈ powersetCard (k + 1) P, ∑ q ∈ P with q < S.min.untopD 0, f (insert q S) q =
      ∑ T ∈ powersetCard (k + 2) P, f T (T.min.untopD 0) := by
  have huntop (S : Finset ℕ) (hS : S.Nonempty) : S.min.untopD 0 = S.min' hS := by
    rw [← Finset.coe_min' hS, WithTop.untopD_coe]
  have hmin (S : Finset ℕ) (hS : S.Nonempty) {q : ℕ} (hqlt : q < S.min' hS) :
      (insert q S).min.untopD 0 = q := by
    rw [huntop _ (insert_nonempty q S)]
    exact le_antisymm (min'_le _ q (mem_insert_self q S)) <|
      (le_min'_iff _ _).2 fun r hr ↦
        (mem_insert.1 hr).elim (·.ge) fun hrS ↦ hqlt.le.trans (min'_le S r hrS)
  rw [sum_sigma']
  refine sum_nbij' (fun x ↦ insert x.2 x.1) (fun T ↦ ⟨T.erase (T.min.untopD 0), T.min.untopD 0⟩)
    (fun ⟨S, q⟩ hx ↦ ?_) (fun T hT ↦ ?_) (fun ⟨S, q⟩ hx ↦ ?_) (fun T hT ↦ ?_) (fun ⟨S, q⟩ hx ↦ ?_)
  · simp only [mem_sigma, mem_powersetCard, mem_filter] at hx ⊢
    have hS : S.Nonempty := card_pos.1 (by omega)
    have hqS : q ∉ S := fun hq ↦ (min'_le S q hq).not_gt ((huntop S hS) ▸ hx.2.2)
    exact ⟨insert_subset hx.2.1 hx.1.1, by rw [card_insert_of_notMem hqS, hx.1.2]⟩
  · simp only [mem_sigma, mem_powersetCard, mem_filter] at hT ⊢
    have hTne : T.Nonempty := card_pos.1 (by omega)
    have hq : T.min.untopD 0 ∈ T := by rw [huntop T hTne]; exact min'_mem T hTne
    have hSne : (T.erase (T.min.untopD 0)).Nonempty :=
      card_pos.1 (by rw [card_erase_of_mem hq, hT.2]; omega)
    have hmem := min'_mem _ hSne
    have hlt : T.min.untopD 0 < (T.erase (T.min.untopD 0)).min' hSne :=
      lt_of_le_of_ne ((huntop T hTne).le.trans (min'_le T _ (mem_of_mem_erase hmem)))
        (Ne.symm (ne_of_mem_erase hmem))
    exact ⟨⟨(erase_subset _ T).trans hT.1, by rw [card_erase_of_mem hq, hT.2]; omega⟩,
      hT.1 hq, by rwa [huntop _ hSne]⟩
  · simp only [mem_sigma, mem_powersetCard, mem_filter] at hx
    have hS : S.Nonempty := card_pos.1 (by omega)
    have hqlt : q < S.min' hS := by simpa [huntop S hS] using hx.2.2
    dsimp only
    rw [hmin S hS hqlt, erase_insert fun hq ↦ (min'_le S q hq).not_gt hqlt]
  · have hTne : T.Nonempty := card_pos.1 (by have := (mem_powersetCard.1 hT).2; omega)
    exact insert_erase (by rw [huntop T hTne]; exact min'_mem T hTne)
  · simp only [mem_sigma, mem_powersetCard, mem_filter] at hx
    have hS : S.Nonempty := card_pos.1 (by omega)
    rw [hmin S hS ((huntop S hS) ▸ hx.2.2)]

/-- One-step expansion of the remainder sum in iterated Buchstab's identity. -/
private theorem siftedSum_buchstab_rem_step {M : Type*} [AddCommGroup M] (w : ℕ →₀ M) (d : ℕ)
    (z₁ z₂ : ℝ) (k : ℕ) :
    ∑ S ∈ powersetCard (k + 1) ((range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)),
        siftedSum w (d * ∏ p ∈ S, p) ((S.min.untopD 0 : ℕ) : ℝ) =
      (∑ S ∈ powersetCard (k + 1) ((range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)),
          siftedSum w (d * ∏ p ∈ S, p) z₁) -
      ∑ T ∈ powersetCard (k + 2) ((range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)),
        siftedSum w (d * ∏ p ∈ T, p) ((T.min.untopD 0 : ℕ) : ℝ) := by
  set P := (range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)
  have hstep : ∀ S ∈ powersetCard (k + 1) P,
      siftedSum w (d * ∏ p ∈ S, p) ((S.min.untopD 0 : ℕ) : ℝ) =
        siftedSum w (d * ∏ p ∈ S, p) z₁ -
        ∑ q ∈ P with q < S.min.untopD 0, siftedSum w (d * ∏ p ∈ insert q S, p) q := by
    intro S hS
    have hSne : S.Nonempty := card_pos.1 (by rw [(mem_powersetCard.1 hS).2]; omega)
    have hmin_mem : S.min.untopD 0 ∈ P :=
      (mem_powersetCard.1 hS).1 (by
        rw [← Finset.coe_min' hSne, WithTop.untopD_coe]; exact min'_mem S hSne)
    have hz1m : z₁ ≤ ((S.min.untopD 0 : ℕ) : ℝ) := (mem_filter.1 hmin_mem).2.2
    have hfilt :
        (range ⌈((S.min.untopD 0 : ℕ) : ℝ)⌉₊).filter (fun q : ℕ ↦ q.Prime ∧ z₁ ≤ (q : ℝ)) =
        P.filter (· < S.min.untopD 0) := by
      ext q
      simp only [P, mem_filter, mem_range, Nat.lt_ceil]
      have hm2 : ((S.min.untopD 0 : ℕ) : ℝ) < z₂ :=
        Nat.lt_ceil.1 (mem_range.1 (mem_filter.1 hmin_mem).1)
      exact ⟨fun ⟨hqm, hqp, hqz1⟩ ↦ ⟨⟨hqm.trans hm2, hqp, hqz1⟩, Nat.cast_lt.1 hqm⟩,
        fun ⟨⟨_, hqp, hqz1⟩, hqm⟩ ↦ ⟨Nat.cast_lt.2 hqm, hqp, hqz1⟩⟩
    rw [siftedSum_buchstab w (d * ∏ p ∈ S, p) hz1m, hfilt]
    congr 1
    refine sum_congr rfl fun q hq ↦ ?_
    have hqlt : q < S.min' hSne := by
      have h := (mem_filter.1 hq).2
      rwa [← Finset.coe_min' hSne, WithTop.untopD_coe] at h
    rw [prod_insert (fun hmem ↦ (min'_le S q hmem).not_gt hqlt), mul_left_comm, mul_comm q]
  rw [sum_congr rfl hstep, sum_sub_distrib,
    sum_powersetCard_insert_min P k (fun T m ↦ siftedSum w (d * ∏ p ∈ T, p) (m : ℝ))]

/-- **Iterated Buchstab's identity**: applying Buchstab's identity `k + 1` times expands
`S(w; d, z₂)` into an alternating sum over `j`-element sets `S` of primes in `[z₁, z₂)`
(`0 ≤ j ≤ k`) evaluated at level `z₁`, plus a remainder over `(k + 1)`-element sets `S` evaluated
at `min S`. -/
theorem siftedSum_buchstab_iterate {M : Type*} [AddCommGroup M] (w : ℕ →₀ M) (d : ℕ)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (k : ℕ) :
    siftedSum w d z₂ =
      (∑ j ∈ range (k + 1), (-1 : ℤ) ^ j •
        ∑ S ∈ powersetCard j ((range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)),
          siftedSum w (d * ∏ p ∈ S, p) z₁) +
      (-1 : ℤ) ^ (k + 1) •
        ∑ S ∈ powersetCard (k + 1) ((range ⌈z₂⌉₊).filter fun p : ℕ ↦ p.Prime ∧ z₁ ≤ (p : ℝ)),
          siftedSum w (d * ∏ p ∈ S, p) ((S.min.untopD 0 : ℕ) : ℝ) := by
  induction k with
  | zero =>
    rw [sum_range_one, pow_zero, one_zsmul, powersetCard_zero, sum_singleton, prod_empty, mul_one,
      pow_one, neg_one_zsmul, powersetCard_one, sum_map]
    simp only [Function.Embedding.coeFn_mk, prod_singleton, min_singleton, WithTop.untopD_coe]
    exact (siftedSum_buchstab w d hz).trans (sub_eq_add_neg _ _)
  | succ k ih =>
    rw [ih, siftedSum_buchstab_rem_step w d z₁ z₂ k, smul_sub, sub_eq_add_neg, ← neg_smul,
      show -(-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ (k + 2) by ring,
      ← add_assoc, ← sum_range_succ]

/-! ### Examples -/

/-- `6` is not `3`-rough, since `2 ∣ 6`. -/
example : ¬IsRough 3 6 := fun h ↦ by
  have := h.2 2 Nat.prime_two (by decide)
  norm_num at this

/-- For `w = 1_{[1, 10]}`, `S(w; 1, 3) = 5` (from `1, 3, 5, 7, 9`). -/
example : siftedSum (Finsupp.indicator (Icc 1 10) fun _ _ ↦ (1 : ℤ)) 1 3 = 5 := by
  classical
  have hsup : (Finsupp.indicator (Icc 1 10) fun _ _ ↦ (1 : ℤ)).support ⊆ Icc 1 10 :=
    Finsupp.support_indicator_subset _ _
  rw [siftedSum_eq_sum_of_subset hsup]
  have hset : {m ∈ Icc 1 10 | 1 ∣ m ∧ IsRough 3 (m / 1)} = {1, 3, 5, 7, 9} := by
    ext m
    simp only [mem_filter, mem_Icc, one_dvd, Nat.div_one, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hm1, hm10⟩, hr⟩
      have h2 : ¬2 ∣ m := fun h ↦ by have := hr.2 2 Nat.prime_two h; norm_num at this
      omega
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨by omega, isRough_one 3⟩
      · exact ⟨by omega, (isRough_prime_iff Nat.prime_three).2 le_rfl⟩
      · exact ⟨by omega, (isRough_prime_iff (by decide)).2 (by norm_num)⟩
      · exact ⟨by omega, (isRough_prime_iff (by decide)).2 (by norm_num)⟩
      · exact ⟨by omega, show IsRough 3 (3 * 3) from
          isRough_mul_iff.2 ⟨(isRough_prime_iff Nat.prime_three).2 le_rfl,
            (isRough_prime_iff Nat.prime_three).2 le_rfl⟩⟩
  rw [hset]
  simp only [Finsupp.indicator_apply]
  decide

end TauCeti.PrimeDetectingSieve
