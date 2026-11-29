/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Remainder

/-!
# Extending mixed-exponential estimates for twisted prime sums

An estimate from a truncated explicit formula typically starts at a fixed large cutoff and
requires the conductor to be at most the square root of the cutoff. On the complementary
ranges, the Chebyshev bound suffices: the mixed exponential is bounded below by a positive
constant. This extends the estimate to all cutoffs at least one, as required when integrating
it to bound a first Riesz remainder. The proof permits any uniformly linearly bounded
correction, including either zero or the term from a real exceptional zero.

For the prime number theorem with the exceptional term, see Iwaniec–Kowalski,
*Analytic Number Theory*, Theorem 5.27.
-/

public section

open ArithmeticFunction (vonMangoldt)
open Real

namespace TauCeti

/-- Outside the range of the explicit formula the mixed-exponential rate stays bounded:
either the cutoff is bounded, or its logarithm is at most twice the logarithm of the level. -/
private theorem mixedRate_le_of_cutoff_or_conductor {q x X : ℝ} (hq : 1 < q) (hx : 1 ≤ x)
    (h : x ≤ X ∨ √x ≤ q) :
    log x / (√(log x) + log q) ≤ max 2 (√(log X)) := by
  have hlogq := log_pos hq
  have hden : 0 < √(log x) + log q := by positivity
  rcases h with hxX | hqx
  · have hs := sqrt_le_sqrt (log_le_log (zero_lt_one.trans_le hx) hxX)
    refine ((div_le_iff₀ hden).mpr ?_ : log x / (√(log x) + log q) ≤ √(log X)).trans
      (le_max_right _ _)
    calc
      log x = √(log x) * √(log x) := by rw [← pow_two, sq_sqrt (log_nonneg hx)]
      _ ≤ √(log X) * (√(log x) + log q) := by gcongr; linarith
  · have hlog := log_le_log (sqrt_pos.mpr (zero_lt_one.trans_le hx)) hqx
    rw [log_sqrt (by positivity : 0 ≤ x)] at hlog
    have hrate : log x / (√(log x) + log q) ≤ 2 := by
      apply (div_le_iff₀ hden).mpr
      linarith [sqrt_nonneg (log x)]
    exact hrate.trans (le_max_left _ _)

/-- A mixed-exponential bound for a twisted Chebyshev sum minus a correction `E` extends
from `X ≤ x` and `q ≤ √x` to all real `x ≥ 1`. The enlarged constant is uniform in the
modulus, character and correction, provided `‖E x‖ ≤ M * x`. For the exceptional term one
can take `E x = -x^β / β` with `1/2 ≤ β ≤ 1` and `M = 2`. -/
theorem exists_norm_sum_mul_vonMangoldt_sub_le_of_small_conductor (C c X M : ℝ) :
    ∃ C' > 0, ∀ {q : ℕ}, 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (E : ℝ → ℂ),
      (∀ x ≥ 1, ‖E x‖ ≤ M * x) →
      (∀ x, X ≤ x → (q : ℝ) ≤ √x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (vonMangoldt n : ℂ)) - E x‖ ≤
          C * x * log q ^ 4 * exp (-c * (log x / (√(log x) + log q)))) →
      ∀ x ≥ 1, ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (vonMangoldt n : ℂ)) - E x‖ ≤
        C' * x * log q ^ 4 * exp (-c * (log x / (√(log x) + log q))) := by
  let K := log 4 + 4 + max M 0
  let D := log 2 ^ 4 * exp (-(max c 0) * max 2 (√(log X)))
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hD : 0 < D := mul_pos (pow_pos hlog₂ _) (exp_pos _)
  have hK : 0 < K := by
    dsimp only [K]
    linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4), le_max_right M 0]
  have hC' : 0 < max C (K / D) := (div_pos hK hD).trans_le (le_max_right _ _)
  refine ⟨_, hC', ?_⟩
  intro q hq χ E hE hsmall x hx
  by_cases h : X ≤ x ∧ (q : ℝ) ≤ √x
  · refine (hsmall x h.1 h.2).trans ?_
    gcongr
    exact le_max_left _ _
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hout : x ≤ X ∨ √x ≤ (q : ℝ) := by
    rcases not_and_or.mp h with hh | hh
    · exact Or.inl (le_of_not_ge hh)
    · exact Or.inr (le_of_not_ge hh)
  have hu : 0 ≤ log x / (√(log x) + log q) := by
    have := hlog₂.le.trans (log_le_log (by norm_num) hq')
    exact div_nonneg (log_nonneg hx) (by positivity)
  have hprofile : D ≤ log q ^ 4 * exp (-c * (log x / (√(log x) + log q))) := by
    dsimp only [D]
    refine mul_le_mul (pow_le_pow_left₀ hlog₂.le (log_le_log (by norm_num) hq') _) ?_
      (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr
    rw [neg_mul, neg_mul]
    exact neg_le_neg ((mul_le_mul_of_nonneg_right (le_max_left c 0) hu).trans
      (mul_le_mul_of_nonneg_left (mixedRate_le_of_cutoff_or_conductor (by linarith) hx hout)
        (le_max_right c 0)))
  have hψ : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (vonMangoldt n : ℂ)‖ ≤ (log 4 + 4) * x := by
    refine (norm_sum_le_of_le _ (fun n _ ↦ χ.norm_mul_vonMangoldt_le n)).trans ?_
    refine le_trans ?_ (Chebyshev.psi_le_const_mul_self (by positivity))
    rw [Chebyshev.psi_eq_sum_Icc]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hn).2⟩)
      (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  calc
    _ ≤ K * x := by
      have hEx := (hE x hx).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
      exact (norm_sub_le _ _).trans ((add_le_add hψ hEx).trans_eq (add_mul _ _ _).symm)
    _ = K / D * x * D := by field_simp
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc, mul_assoc]
      exact mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left hprofile (by positivity))
        (by positivity) hC'.le

end TauCeti
