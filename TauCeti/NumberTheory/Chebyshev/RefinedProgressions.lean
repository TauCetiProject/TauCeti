/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass

/-!
# Summing relative prime-counting errors over refined progressions

To estimate a Jacobi-weighted prime sum in a progression, one applies relative prime-counting
estimates to the finer progressions on which the weight is constant. The lower side of each
relative estimate bounds its main term by the observed fine count divided by `1 - ε`. Summing
these inequalities bounds the total main-term mass by the coarse count, without determining
which exceptional terms cancel. In a window sum this controls the errors at both endpoints;
the exceptional term in the weighted main term is a separate calculation.

For the relative error in this application, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339.
The Jacobi-window application is from Levent Alpöge's
[formalization of Dirichlet GRH](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Finset

namespace Chebyshev

/-- Counts in any collection of distinct finer classes reducing to `a` add up to at most the
count in `a`. This allows restriction to reduced finer classes even if the coarse count
includes primes dividing the finer modulus. -/
theorem sum_primeCountAP_le_of_castHom_eq {m M : ℕ} (hmM : m ∣ M) {a : ZMod m}
    {S : Finset (ZMod M)} (hS : ∀ b ∈ S, ZMod.castHom hmM (ZMod m) b = a) (x : ℝ) :
    (∑ b ∈ S, primeCountAP M b x) ≤ primeCountAP m a x := by
  rw [primeCountAP_def m a x]
  simp_rw [primeCountAP_def M]
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro p hp
  obtain ⟨hp, hpS⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, by simpa only [map_natCast] using hS (p : ZMod M) hpS⟩

/-- Lower relative estimates in the finer classes control the sum of the finer main terms by
the observed count in the coarse class. The main terms may already include an exceptional-zero
correction, and need not be comparable to the uncorrected main terms. -/
theorem sum_mainTerm_le_of_primeCountAP_lower {m M : ℕ} (hmM : m ∣ M) {a : ZMod m}
    {S : Finset (ZMod M)} (hS : ∀ b ∈ S, ZMod.castHom hmM (ZMod m) b = a)
    {x ε : ℝ} (hε : ε < 1) {A : ZMod M → ℝ}
    (h : ∀ b ∈ S, (1 - ε) * A b ≤ primeCountAP M b x) :
    ∑ b ∈ S, A b ≤ (primeCountAP m a x : ℝ) / (1 - ε) := by
  apply (le_div_iff₀ (sub_pos.mpr hε)).mpr
  rw [mul_comm, mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [← Nat.cast_sum]
  exact_mod_cast sum_primeCountAP_le_of_castHom_eq hmM hS x

/-- The sum of the absolute errors at both endpoints in the finer classes is bounded by
`ε / (1 - ε)` times the sum of the coarse window count and twice the coarse lower-endpoint
count. The factor does not depend on the number of finer classes or the size of the exceptional
correction. -/
theorem sum_abs_primeCountAP_sub_le_of_relative {m M : ℕ} (hmM : m ∣ M) {a : ZMod m}
    {S : Finset (ZMod M)} (hS : ∀ b ∈ S, ZMod.castHom hmM (ZMod m) b = a)
    {L U ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1) {A B : ZMod M → ℝ}
    (hL : ∀ b ∈ S, |(primeCountAP M b L : ℝ) - A b| ≤ ε * A b)
    (hU : ∀ b ∈ S, |(primeCountAP M b U : ℝ) - B b| ≤ ε * B b) :
    ∑ b ∈ S, (|(primeCountAP M b U : ℝ) - B b| + |(primeCountAP M b L : ℝ) - A b|) ≤
      ε / (1 - ε) * ((primeCountAP m a U : ℝ) - primeCountAP m a L + 2 * primeCountAP m a L) := by
  have hmass (x : ℝ) (C : ZMod M → ℝ)
      (hx : ∀ b ∈ S, |(primeCountAP M b x : ℝ) - C b| ≤ ε * C b) :=
    sum_mainTerm_le_of_primeCountAP_lower hmM hS hε₁ (A := C) fun b hb ↦ by
      linarith [(neg_le_abs ((primeCountAP M b x : ℝ) - C b)).trans (hx b hb)]
  calc
    _ ≤ ∑ b ∈ S, (ε * B b + ε * A b) :=
      sum_le_sum fun b hb ↦ add_le_add (hU b hb) (hL b hb)
    _ = ε * ((∑ b ∈ S, B b) + ∑ b ∈ S, A b) := by
      rw [mul_add, sum_add_distrib, mul_sum, mul_sum]
    _ ≤ ε * ((primeCountAP m a U : ℝ) / (1 - ε) + primeCountAP m a L / (1 - ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hmass U B hU) (hmass L A hL)) hε
    _ = _ := by ring

/-- If the count up to the lower cutoff is at most the count in the window, then endpoint
relative errors with `3ε / (1 - ε) ≤ δ` cost at most `δ` times the observed coarse window count.
In the Jacobi-weighted sum this controls the entire contribution of the finer endpoint errors. -/
theorem sum_abs_primeCountAP_sub_le_mul_window_of_relative {m M : ℕ} (hmM : m ∣ M) {a : ZMod m}
    {S : Finset (ZMod M)} (hS : ∀ b ∈ S, ZMod.castHom hmM (ZMod m) b = a)
    {L U ε δ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1) (hδ : 3 * ε / (1 - ε) ≤ δ)
    (hsmall : 2 * (primeCountAP m a L : ℝ) ≤ primeCountAP m a U) {A B : ZMod M → ℝ}
    (hL : ∀ b ∈ S, |(primeCountAP M b L : ℝ) - A b| ≤ ε * A b)
    (hU : ∀ b ∈ S, |(primeCountAP M b U : ℝ) - B b| ≤ ε * B b) :
    ∑ b ∈ S, (|(primeCountAP M b U : ℝ) - B b| + |(primeCountAP M b L : ℝ) - A b|) ≤
      δ * ((primeCountAP m a U : ℝ) - primeCountAP m a L) := by
  have hfac : 0 ≤ ε / (1 - ε) := div_nonneg hε (sub_nonneg.mpr hε₁.le)
  let W : ℝ := (primeCountAP m a U : ℝ) - primeCountAP m a L
  have hW : (primeCountAP m a L : ℝ) ≤ W := by dsimp [W]; linarith
  calc
    _ ≤ ε / (1 - ε) * (W + 2 * primeCountAP m a L) :=
      sum_abs_primeCountAP_sub_le_of_relative hmM hS hε hε₁ hL hU
    _ ≤ ε / (1 - ε) * (3 * W) := mul_le_mul_of_nonneg_left (by linarith) hfac
    _ = (3 * ε / (1 - ε)) * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ ((Nat.cast_nonneg _).trans hW)

end Chebyshev
