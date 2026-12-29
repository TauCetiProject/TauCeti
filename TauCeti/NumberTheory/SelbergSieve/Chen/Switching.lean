/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Chen's switching step for Goldbach representations

Start with the primes `p ≤ N` for which no odd prime `q < N^(1/10)` divides
`N - p`. Charge each prime divisor in `(N^(1/10), N^(1/3)]` half a unit.
A remaining positive contribution with at least three prime factors comes
from a square divisor or a switched triple. The two larger primes in a
triple are allowed to coincide.

All cuts are expressed by integer powers. No rounding of a real root is
needed in the switching argument.

## References

* J. R. Chen, *On the representation of a large even integer as the sum of a
  prime and the product of at most two primes*, Science in China, Chinese
  edition (1973), pp. 111–128, in particular (28) on p. 128.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace TauCeti.SieveWeighted.Chen

/-- Primes counted in the original family at level `N^(1/10)`. -/
@[expose] noncomputable def sifted (N : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE N).filter fun p ↦ ∀ q : ℕ, q.Prime → 3 ≤ q → q ^ 10 < N → ¬ q ∣ N - p

/-- Prime divisors in the range of Chen's half deduction. -/
@[expose] def middle (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter fun q ↦ N < q ^ 10 ∧ q ^ 3 ≤ N

/-- The prime component of a representation `N = p + m` with one or two prime
factors of `m`, counted with multiplicity. -/
@[expose] def representations (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter fun p ↦ 1 ≤ Ω (N - p) ∧ Ω (N - p) ≤ 2

/-- The small-prime product of the switched family, with a strict upper endpoint. -/
@[expose] def sieveProduct (N : ℕ) : ℕ :=
  ∏ q ∈ (Nat.primesLE N).filter (fun q ↦ q ^ 4 < N), q

/-- Ordered triples from the switched family of Chen's Lemma 8. The bound
`r * s ^ 2 ≤ N` follows from `s ≤ t` and the product bound. -/
@[expose] def triples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let P := Nat.primesLE N
  (P ×ˢ P ×ˢ P).filter fun (r, s, t) ↦
    N < r ^ 10 ∧ r ^ 3 ≤ N ∧ N < s ^ 3 ∧ s ≤ t ∧ r * s * t ≤ N ∧
      (N - r * s * t).Coprime (sieveProduct N)

private theorem split_minFac {m k : ℕ} (h : k + 2 ≤ Ω m) :
    ∃ a : ℕ, m = m.minFac * a ∧ k + 1 ≤ Ω a ∧ m.minFac ≤ a.minFac := by
  have hm : 1 < m := cardFactors_pos_iff_one_lt.mp (by omega)
  have hp := Nat.minFac_prime hm.ne'
  obtain ⟨a, ha⟩ := Nat.minFac_dvd m
  have ha₀ : a ≠ 0 := by rintro rfl; simp at ha; omega
  have hΩ := h
  rw [ha, cardFactors_mul hp.ne_zero ha₀, cardFactors_apply_prime hp] at hΩ
  have ha' : 1 < a := cardFactors_pos_iff_one_lt.mp (by omega)
  exact ⟨a, ha, by omega, Nat.minFac_le_of_dvd (Nat.minFac_prime ha'.ne').two_le
    ((Nat.minFac_dvd a).trans ⟨m.minFac, by rw [mul_comm a]; exact ha⟩)⟩

/-- Split off the two smallest prime factors with multiplicities. If the
second one exceeds the cube root of the original number, the cofactor is prime. -/
theorem exists_mul_mul_of_three_le_cardFactors {m : ℕ} (hm : 3 ≤ Ω m) :
    ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ 1 < t ∧ r ≤ s ∧ s ≤ t.minFac ∧
      m = r * s * t ∧ (m < s ^ 3 → t.Prime) := by
  obtain ⟨a, ha, hΩ, hr⟩ := split_minFac (k := 1) hm
  obtain ⟨t, ht, htΩ, hs⟩ := split_minFac (k := 0) hΩ
  have hm' : 1 < m := cardFactors_pos_iff_one_lt.mp (by omega)
  have ha' : 1 < a := cardFactors_pos_iff_one_lt.mp (by omega)
  have ht' : 1 < t := cardFactors_pos_iff_one_lt.mp htΩ
  have hprod : m = m.minFac * a.minFac * t := by rw [mul_assoc, ← ht]; exact ha
  have hp := Nat.minFac_prime hm'.ne'
  refine ⟨m.minFac, a.minFac, t, hp, Nat.minFac_prime ha'.ne', ht', hr,
    hs, hprod, fun h ↦ ?_⟩
  by_contra hn
  have hsq : a.minFac ^ 2 ≤ t :=
    (Nat.pow_le_pow_left hs 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  apply h.not_ge
  calc
    a.minFac ^ 3 = 1 * a.minFac * a.minFac ^ 2 := by ring
    _ ≤ m.minFac * a.minFac * t := by gcongr; exact hp.one_le
    _ = m := hprod.symm

private theorem coprime_sieveProduct {N p : ℕ} (hp : p.Prime) (h : N ≤ p ^ 4) :
    p.Coprime (sieveProduct N) := by
  unfold sieveProduct
  refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_
  obtain ⟨hm, hq'⟩ := mem_filter.mp hq
  have he := ((Nat.mem_primesLE.mp hm).2.dvd_iff_eq hp.ne_one).mp hd
  exact h.not_gt (he ▸ hq')

/-- The correction due to repetitions of a prime in the middle range. -/
@[expose] def repeated (N : ℕ) : Finset ℕ :=
  (Nat.primesBelow N).filter fun p ↦ ∃ q ∈ middle N, q ^ 2 ∣ N - p

/-- Project each ordered triple to the complementary summand. -/
@[expose] def complements (N : ℕ) : Finset ℕ :=
  (triples N).image fun (r, s, t) ↦ N - r * s * t

/-- The divisors charged to a particular prime in the original family. -/
@[expose] def marks (N p : ℕ) : Finset ℕ :=
  (middle N).filter fun q ↦ q ∣ N - p

private theorem mem_marks {N p q : ℕ} (hN : Even N) (hp : p ∈ sifted N)
    (hp' : p ≠ 2) (hq : q.Prime) (hd : q ∣ N - p) (hu : q ^ 3 ≤ N) :
    q ∈ marks N p := by
  classical
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp h₁
  have hq' : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ p := by
      simpa only [Nat.sub_sub_self hle] using Nat.dvd_sub (even_iff_two_dvd.mp hN) hd
    exact hp' ((hpr.dvd_iff_eq (by decide : 2 ≠ 1)).mp this)
  have hl : N ≤ q ^ 10 := le_of_not_gt fun h ↦
    h₂ q hq (by have := hq.two_le; omega) h hd
  have hne : N ≠ q ^ 10 := fun h ↦
    Nat.not_even_iff_odd.mpr (hq.odd_of_ne_two hq').pow (h ▸ hN)
  have hqN : q ≤ N := (Nat.le_self_pow (by decide : 3 ≠ 0) q).trans hu
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqN, hq⟩, hl.lt_of_ne hne, hu⟩, hd⟩

private theorem mem_complements {N p r s t : ℕ} (hp : p.Prime)
    (hp₄ : N ≤ p ^ 4) (hr : r ∈ marks N p) (hs : s.Prime) (ht : t.Prime)
    (hs₃ : N < s ^ 3) (hst : s ≤ t) (he : N - p = r * s * t) :
    p ∈ complements N := by
  obtain ⟨hpr, hrl, hru⟩ := mem_filter.mp (mem_filter.mp hr).1
  have hn : 0 < N - p := by
    rw [he]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mem_primesLE.mp hpr).2.pos hs.pos) ht.pos
  have hple : p ≤ N := by omega
  have ds : s ∣ N - p := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left s r) t
  have dt : t ∣ N - p := by rw [he]; exact dvd_mul_left t _
  have hsN := (Nat.le_of_dvd hn ds).trans (Nat.sub_le ..)
  have htN := (Nat.le_of_dvd hn dt).trans (Nat.sub_le ..)
  have hsub : N - r * s * t = p := by rw [← he, Nat.sub_sub_self hple]
  refine mem_image.mpr ⟨(r, s, t), mem_filter.mpr ⟨mem_product.mpr ⟨hpr,
    mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hsN, hs⟩, Nat.mem_primesLE.mpr ⟨htN, ht⟩⟩⟩,
      hrl, hru, hs₃, hst, he ▸ Nat.sub_le N p, ?_⟩, hsub⟩
  rw [hsub]
  exact coprime_sieveProduct hp hp₄

private def exceptions (N : ℕ) : Finset ℕ :=
  range (N.sqrt + 1) ∪ ({2, N - 1} : Finset ℕ) ∪ repeated N

private theorem alternatives {N p : ℕ} (hN : Even N) (hp : p ∈ sifted N)
    (hx : p ∉ exceptions N) (hrp : p ∉ representations N) :
    2 ≤ #(marks N p) ∨ 1 ≤ #(marks N p) ∧ p ∈ complements N := by
  classical
  obtain ⟨hpn, hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  simp only [exceptions, mem_union, mem_range, mem_insert, mem_singleton, not_or] at hx
  have hp' : p ≠ 2 := hx.1.2.1
  have hn' : p ≠ N := fun he ↦
    hp' ((hpr.dvd_iff_eq (by decide : 2 ≠ 1)).mp (he.symm ▸ even_iff_two_dvd.mp hN))
  have hm : 1 < N - p := by omega
  have hΩ : 3 ≤ Ω (N - p) := by
    have := cardFactors_pos_iff_one_lt.mpr hm
    by_contra! h
    exact hrp (mem_filter.mpr ⟨(mem_filter.mp hp).1, by omega, by omega⟩)
  obtain ⟨r, s, t, hr, hs, ht, hrs, hmin, he, htp⟩ := exists_mul_mul_of_three_le_cardFactors hΩ
  have hst := hmin.trans (Nat.minFac_le (by omega))
  have hr₃ : r ^ 3 ≤ N := calc
    r ^ 3 = r * r * r := by ring
    _ ≤ r * s * t := by gcongr; exact hrs.trans hst
    _ = N - p := he.symm
    _ ≤ N := Nat.sub_le ..
  have hmr := mem_marks hN hp hp' hr
    (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right r s) t) hr₃
  rcases le_or_gt (s ^ 3) N with hs₃ | hs₃
  · have hrs' : r ≠ s := by
      rintro rfl
      exact hx.2 (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hpn.lt_of_ne hn', hpr⟩,
        r, (mem_filter.mp hmr).1, by rw [he, sq]; exact dvd_mul_right ..⟩)
    have hms := mem_marks hN hp hp' hs
      (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left s r) t) hs₃
    exact Or.inl (one_lt_card_iff.mpr ⟨r, s, hmr, hms, hrs'⟩)
  · have hp₂ : N < p ^ 2 := by
      rw [sq, ← Nat.sqrt_lt]
      omega
    have hp₄ : N ≤ p ^ 4 := hp₂.le.trans (Nat.pow_le_pow_right hpr.pos (by decide))
    exact Or.inr ⟨one_le_card.mpr ⟨r, hmr⟩,
      mem_complements hpr hp₄ hmr hs (htp ((Nat.sub_le N p).trans_lt hs₃)) hs₃ hst he⟩

private theorem card_exceptions (N : ℕ) :
    #(exceptions N) ≤ N.sqrt + 3 + #(repeated N) := by
  refine (card_union_le ..).trans (Nat.add_le_add_right ?_ _)
  have h := card_insert_le 2 ({N - 1} : Finset ℕ)
  have h' := card_union_le (range (N.sqrt + 1)) ({2, N - 1} : Finset ℕ)
  rw [card_range] at h'
  rw [card_singleton] at h
  omega

private theorem sum_mem_le (A B : Finset ℕ) (k : ℕ) :
    (∑ p ∈ A, if p ∈ B then k else 0) ≤ k * #B := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left k (card_le_card fun p h ↦ (mem_filter.mp h).2)

/-- Sum the half deductions by divisors, not by primes in the sifted set. -/
theorem sum_marks (N : ℕ) :
    ∑ p ∈ sifted N, #(marks N p) =
      ∑ q ∈ middle N, #((sifted N).filter fun p ↦ q ∣ N - p) := by
  simp only [marks, card_filter]
  exact sum_comm

/-- The finite switching inequality behind (28), cleared of denominators. The two
exceptional endpoints, small primes, and repetitions are charged explicitly.
No analytic sieve estimate is used. -/
theorem switching_le {N : ℕ} (hN : Even N) :
    2 * #(sifted N) ≤ 2 * #(representations N) +
      ∑ q ∈ middle N, #((sifted N).filter fun p ↦ q ∣ N - p) +
      #(triples N) + 2 * (N.sqrt + 3 + #(repeated N)) := by
  have hpt (p : ℕ) (hp : p ∈ sifted N) :
      2 ≤ (if p ∈ representations N then 2 else 0) + #(marks N p) +
        (if p ∈ complements N then 1 else 0) + (if p ∈ exceptions N then 2 else 0) := by
    by_cases hx : p ∈ exceptions N
    · rw [ite_eq_left hx]
      omega
    by_cases hr : p ∈ representations N
    · rw [ite_eq_left hr]
      omega
    rcases alternatives hN hp hx hr with hm | ⟨hm, hc⟩
    · omega
    · rw [ite_eq_left hc]
      omega
  have h := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_marks] at h
  have hc : #(complements N) ≤ #(triples N) := card_image_le
  have hr := sum_mem_le (sifted N) (representations N) 2
  have ht := sum_mem_le (sifted N) (complements N) 1
  have hx := sum_mem_le (sifted N) (exceptions N) 2
  have he := card_exceptions N
  omega

end TauCeti.SieveWeighted.Chen
