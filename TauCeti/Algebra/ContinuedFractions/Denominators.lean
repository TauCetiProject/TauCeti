/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Determinant
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Denominators of simple continued fractions with partial denominators at least one

Let `s = [h; b₁, b₂, …]` be a simple continued fraction over an ordered field `K`, finite or
infinite, with numerators `Aₙ` and denominators `Bₙ`, so that its convergents are `Aₙ / Bₙ`. The
partial denominators `bᵢ` are arbitrary elements of `K`, not necessarily integers. If every
`bᵢ` is at least `1`, then the denominators behave as they do for the continued fraction of a
real number:

* `SimpContFract.dens_add_two`: the recurrence `Bₙ₊₂ = bₙ₊₂ Bₙ₊₁ + Bₙ`, valid for every simple
  continued fraction;
* `SimpContFract.one_le_dens`, `SimpContFract.dens_pos`: `1 ≤ Bₙ`;
* `SimpContFract.dens_mono`: `Bₙ ≤ Bₙ₊₁`;
* `SimpContFract.dens_add_dens_le`: `Bₙ + Bₙ₊₁ ≤ Bₙ₊₂` before the fraction terminates, hence
  `SimpContFract.fib_add_two_le_dens_add_one`: `Bₙ₊₁` is at least the Fibonacci number
  `Fₙ₊₂`;
* `SimpContFract.convs_sub_convs_succ`: before the fraction terminates and provided `Bₙ` and
  `Bₙ₊₁` are nonzero, consecutive convergents differ by `(-1)ⁿ⁺¹ / (Bₙ Bₙ₊₁)`, by the
  determinant formula `SimpContFract.determinant`. This identity needs no bound on `bᵢ`;
  `SimpContFract.abs_convs_sub_convs_succ` gives the absolute gap under `1 ≤ bᵢ`;
* `SimpContFract.eventually_abs_convs_sub_convs_succ_lt`: over an archimedean field, the
  distance between consecutive convergents is eventually less than any `ε > 0`.

The last statement is what makes the intervals between consecutive convergents arbitrarily short,
as needed when such intervals are used to isolate the real roots of a polynomial (Vincent's
theorem). A terminating fraction has eventually constant convergents
(`GenContFract.convs_stable_of_terminated`); an infinite one has denominators growing at least
like the Fibonacci numbers.

For the continued fraction `GenContFract.of v` of an element of a floor field, whose partial
denominators are positive integers, Mathlib proves the corresponding facts in
`Mathlib.Algebra.ContinuedFractions.Computation.Approximations`
(`GenContFract.succ_nth_fib_le_of_nth_den`, `GenContFract.of_den_mono`,
`GenContFract.abs_sub_convs_le`); the proofs here follow the same plan, using only the bound
`1 ≤ bᵢ`.

## References

* A. Ya. Khinchin, *Continued Fractions*, University of Chicago Press, 1964, §§1–2.
* M. Mignotte, *Mathematics for Computer Algebra*, Springer, 1992, §5.1.
-/

public section

open GenContFract

namespace SimpContFract

section DivisionRing

variable {K : Type*} [DivisionRing K] {s : SimpContFract K} {n : ℕ}

/-- The recurrence `Bₙ₊₂ = bₙ₊₂ Bₙ₊₁ + Bₙ` for the denominators of a simple continued fraction,
where `bₙ₊₂` is the partial denominator `(s : GenContFract K).partDens.get? (n + 1)`. -/
theorem dens_add_two {b : K} (hb : (s : GenContFract K).partDens.get? (n + 1) = some b) :
    (s : GenContFract K).dens (n + 2) =
      b * (s : GenContFract K).dens (n + 1) + (s : GenContFract K).dens n := by
  obtain ⟨gp, hgp, rfl⟩ := exists_s_b_of_partDen hb
  rw [dens_recurrence hgp rfl rfl, s.property _ _ (partNum_eq_s_a hgp), one_mul]

end DivisionRing

variable {K : Type*} [Field K] {s : SimpContFract K} {n : ℕ}

/-- Before a simple continued fraction terminates, and provided `Bₙ` and `Bₙ₊₁` are nonzero,
consecutive convergents differ by `(-1)ⁿ⁺¹ / (Bₙ Bₙ₊₁)`. -/
theorem convs_sub_convs_succ (hn : ¬(s : GenContFract K).TerminatedAt n)
    (h₀ : (s : GenContFract K).dens n ≠ 0) (h₁ : (s : GenContFract K).dens (n + 1) ≠ 0) :
    (s : GenContFract K).convs n - (s : GenContFract K).convs (n + 1) =
      (-1) ^ (n + 1) / ((s : GenContFract K).dens n * (s : GenContFract K).dens (n + 1)) := by
  rw [conv_eq_num_div_den, conv_eq_num_div_den, ← determinant hn]
  field_simp

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The denominators of a simple continued fraction whose partial denominators are at least `1`
are at least `1`. -/
theorem one_le_dens (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b)
    (n : ℕ) : 1 ≤ (s : GenContFract K).dens n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [zeroth_den_eq_one]
  | one =>
    cases h : (s : GenContFract K).partDens.get? 0 with
    | none =>
      rw [dens_stable_of_terminated zero_le_one (terminatedAt_iff_partDen_none.2 h),
        zeroth_den_eq_one]
    | some b =>
      obtain ⟨gp, hgp, rfl⟩ := exists_s_b_of_partDen h
      rw [first_den_eq hgp]
      exact hs 0 _ h
  | more n ih₀ ih₁ =>
    cases h : (s : GenContFract K).partDens.get? (n + 1) with
    | none => rwa [dens_stable_of_terminated (n + 1).le_succ (terminatedAt_iff_partDen_none.2 h)]
    | some b =>
      rw [dens_add_two h]
      nlinarith [hs _ _ h]

/-- The denominators of a simple continued fraction whose partial denominators are at least `1`
are positive. -/
theorem dens_pos (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b) (n : ℕ) :
    0 < (s : GenContFract K).dens n :=
  zero_lt_one.trans_le (one_le_dens hs n)

/-- The denominators of a simple continued fraction whose partial denominators are at least `1`
form a monotone sequence. -/
theorem dens_mono (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b) :
    Monotone (s : GenContFract K).dens := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero => rw [zeroth_den_eq_one]; exact one_le_dens hs 1
  | succ n =>
    cases h : (s : GenContFract K).partDens.get? (n + 1) with
    | none => rw [dens_stable_of_terminated (n + 1).le_succ (terminatedAt_iff_partDen_none.2 h)]
    | some b =>
      rw [dens_add_two h]
      nlinarith [hs _ _ h, one_le_dens hs n, one_le_dens hs (n + 1)]

/-- Before a simple continued fraction whose partial denominators are at least `1` terminates,
its denominators satisfy `Bₙ + Bₙ₊₁ ≤ Bₙ₊₂`. -/
theorem dens_add_dens_le (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b)
    (hn : ¬(s : GenContFract K).TerminatedAt (n + 1)) :
    (s : GenContFract K).dens n + (s : GenContFract K).dens (n + 1) ≤
      (s : GenContFract K).dens (n + 2) := by
  obtain ⟨b, hb⟩ : ∃ b, (s : GenContFract K).partDens.get? (n + 1) = some b :=
    Option.ne_none_iff_exists'.1 (mt terminatedAt_iff_partDen_none.2 hn)
  rw [dens_add_two hb]
  nlinarith [hs _ _ hb, one_le_dens hs (n + 1)]

/-- Before a simple continued fraction whose partial denominators are at least `1` terminates,
its denominators grow at least like the Fibonacci numbers: `Fₙ₊₂ ≤ Bₙ₊₁`. -/
theorem fib_add_two_le_dens_add_one
    (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b)
    (hn : ¬(s : GenContFract K).TerminatedAt n) :
    (Nat.fib (n + 2) : K) ≤ (s : GenContFract K).dens (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using one_le_dens hs 1
  | one =>
    have h := dens_add_dens_le hs hn
    rw [zeroth_den_eq_one] at h
    norm_num [Nat.fib_add_two]
    linarith [one_le_dens hs 1]
  | more n ih₀ ih₁ =>
    have hn₁ : ¬(s : GenContFract K).TerminatedAt (n + 1) :=
      mt (terminated_stable (n + 1).le_succ) hn
    have hn₀ : ¬(s : GenContFract K).TerminatedAt n := mt (terminated_stable n.le_succ) hn₁
    rw [Nat.fib_add_two, Nat.cast_add]
    linarith [ih₀ hn₀, ih₁ hn₁, dens_add_dens_le hs hn]

/-- Before a simple continued fraction whose partial denominators are at least `1` terminates,
consecutive convergents are at distance `1 / (Bₙ Bₙ₊₁)`. -/
theorem abs_convs_sub_convs_succ
    (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b)
    (hn : ¬(s : GenContFract K).TerminatedAt n) :
    |(s : GenContFract K).convs n - (s : GenContFract K).convs (n + 1)| =
      ((s : GenContFract K).dens n * (s : GenContFract K).dens (n + 1))⁻¹ := by
  rw [convs_sub_convs_succ hn (dens_pos hs n).ne' (dens_pos hs (n + 1)).ne']
  simp [abs_div, abs_of_pos (mul_pos (dens_pos hs n) (dens_pos hs _))]

/-- Consecutive convergents of a simple continued fraction whose partial denominators are at
least `1` are at distance at most `1 / (Bₙ Bₙ₊₁)`. -/
theorem abs_convs_sub_convs_succ_le
    (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b) (n : ℕ) :
    |(s : GenContFract K).convs n - (s : GenContFract K).convs (n + 1)| ≤
      ((s : GenContFract K).dens n * (s : GenContFract K).dens (n + 1))⁻¹ := by
  by_cases hn : (s : GenContFract K).TerminatedAt n
  · rw [convs_stable_of_terminated n.le_succ hn, sub_self, abs_zero]
    exact inv_nonneg.2 (mul_pos (dens_pos hs n) (dens_pos hs _)).le
  · exact (abs_convs_sub_convs_succ hs hn).le

/-- Over an archimedean ordered field, consecutive convergents of a simple continued fraction
whose partial denominators are at least `1` eventually lie within any given distance `ε > 0` of
each other. -/
theorem eventually_abs_convs_sub_convs_succ_lt [Archimedean K]
    (hs : ∀ n b, (s : GenContFract K).partDens.get? n = some b → 1 ≤ b) {ε : K} (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop,
      |(s : GenContFract K).convs m - (s : GenContFract K).convs (m + 1)| < ε := by
  by_cases hT : ∃ k, (s : GenContFract K).TerminatedAt k
  · -- A terminating fraction has eventually constant convergents.
    obtain ⟨k, hk⟩ := hT
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    rwa [convs_stable_of_terminated m.le_succ (terminated_stable hm hk), sub_self, abs_zero]
  · -- Otherwise `m + 1 ≤ Fₘ₊₂ ≤ Bₘ₊₁ ≤ Bₘ Bₘ₊₁`, so the distance is at most `1 / (m + 1)`.
    push Not at hT
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hfib : (m + 1 : K) ≤ Nat.fib (m + 2) := by
      have := Nat.le_fib_add_one (m + 2)
      exact_mod_cast (by omega : m + 1 ≤ Nat.fib (m + 2))
    have hden : (m + 1 : K) ≤ (s : GenContFract K).dens m * (s : GenContFract K).dens (m + 1) := by
      nlinarith [fib_add_two_le_dens_add_one hs (hT m), one_le_dens hs m]
    calc |(s : GenContFract K).convs m - (s : GenContFract K).convs (m + 1)|
        ≤ ((s : GenContFract K).dens m * (s : GenContFract K).dens (m + 1))⁻¹ :=
          abs_convs_sub_convs_succ_le hs m
      _ ≤ (m + 1 : K)⁻¹ := inv_anti₀ (by positivity) hden
      _ < ε := by
        refine inv_lt_of_inv_lt₀ hε (hN.trans_le ?_)
        exact_mod_cast hm.trans m.le_succ

end SimpContFract
