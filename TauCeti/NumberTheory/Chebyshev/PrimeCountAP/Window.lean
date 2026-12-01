/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Squaring
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm

/-!
# Prime counts on square-root windows with an exceptional zero

A relative error in a progression count remains useful when its main term is depleted by a
real zero near `1`. At the lower endpoint `√U` the corrected main term is uniformly negligible
relative to the one at `U`, including for a progression that suffers this depletion. Thus
relative endpoint estimates give a window count retaining the factor
`min 1 ((1 - β) * log U)`.

For the relative endpoint estimates and exceptional main term, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339.
-/

public section

open Filter Finset Real TauCeti.Real

namespace Chebyshev

/-- On a sufficiently large square-root window, the corrected main term at `√U` is at most a
quarter of the one at `U`. The cutoff is independent of the modulus and of the exceptional
zero `β ∈ [δ, 1]`, for any fixed `δ > 0`. -/
theorem eventually_mainTerm_sqrt_le_quarter_mul {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ q : ℕ, ∀ β ∈ Set.Icc δ 1, ∀ c ≤ 1,
      let E := fun x : ℝ ↦ (logIntegral x - c * logIntegral (x ^ β)) / (q.totient : ℝ)
      E √U ≤ 1 / 4 * E U := by
  have hratio := tendsto_sqrt_atTop.eventually
    (eventually_logIntegral_sub_mul_logIntegral_rpow_le_mul_sq hδ (by norm_num : 0 < (1 / 4 : ℝ)))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hratio] with U hU hratio q β hβ c hc
  have hquarter := div_le_div_of_nonneg_right (hratio β hβ c hc) (Nat.cast_nonneg q.totient)
  rwa [sq_sqrt hU, mul_div_assoc] at hquarter

/-- At both endpoints of a sufficiently large square-root window, suppose the prime counts
are bounded below at `U` and above at `√U` by the same corrected main term with a relative
error of at most `1/5`. The window then contains at least half the corrected main term at `U`.
The cutoff is independent of the modulus, the class, and the exceptional zero `β ∈ [δ, 1]`, for
any fixed `δ > 0`. -/
theorem eventually_half_mainTerm_le_primeCountAP_sub_sqrt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q), ∀ β ∈ Set.Icc δ 1, ∀ c ≤ 1,
      let E := fun x : ℝ ↦ (logIntegral x - c * logIntegral (x ^ β)) / (q.totient : ℝ)
      E U - E U / 5 ≤ (primeCountAP q a U : ℝ) →
      (primeCountAP q a √U : ℝ) ≤ E √U + E √U / 5 →
      E U / 2 ≤ (primeCountAP q a U : ℝ) - primeCountAP q a √U := by
  filter_upwards [eventually_mainTerm_sqrt_le_quarter_mul hδ] with U hquarter q a β hβ c hc E hhi
    hlo
  have hquarter' : E √U ≤ 1 / 4 * E U := hquarter q β hβ c hc
  linarith only [hquarter', hhi, hlo]

/-- Under the relative endpoint estimates on a sufficiently large square-root window, the
count up to `√U` is at most the count on `(√U, U]`. This holds also for a depleted class. -/
theorem eventually_two_mul_primeCountAP_sqrt_le_of_relative_error {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q), ∀ β ∈ Set.Icc δ 1, ∀ c ≤ 1,
      let E := fun x : ℝ ↦ (logIntegral x - c * logIntegral (x ^ β)) / (q.totient : ℝ)
      E U - E U / 5 ≤ (primeCountAP q a U : ℝ) →
      (primeCountAP q a √U : ℝ) ≤ E √U + E √U / 5 →
      2 * (primeCountAP q a √U : ℝ) ≤ primeCountAP q a U := by
  filter_upwards [eventually_mainTerm_sqrt_le_quarter_mul hδ] with U hquarter q a β hβ c hc E hhi
    hlo
  have hquarter' : E √U ≤ 1 / 4 * E U := hquarter q β hβ c hc
  -- Nonnegativity of the count at the lower endpoint also gives nonnegativity of its model.
  linarith only [hquarter', hhi, hlo, Nat.cast_nonneg (α := ℝ) (primeCountAP q a √U)]

/-- The prime count on `(√U, U]` retains the depletion factor of the exceptional main term
when the lower estimate at `U` and the upper estimate at `√U` have relative error at most
`1/5`. A nonpositive exceptional coefficient causes no depletion. The cutoff is uniform
over `β ∈ [δ, 1]` for any fixed `δ > 0`. Use `c = 0` without an exceptional term. -/
theorem eventually_le_card_primeCountAP_window_of_relative_error {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q), ∀ β ∈ Set.Icc δ 1, ∀ c ≤ 1,
      let E := fun x : ℝ ↦ (logIntegral x - c * logIntegral (x ^ β)) / (q.totient : ℝ)
      E U - E U / 5 ≤ (primeCountAP q a U : ℝ) →
      (primeCountAP q a √U : ℝ) ≤ E √U + E √U / 5 →
      (if 0 < c then min 1 ((1 - β) * log U) else 1) * U / (4 * log U * (q.totient : ℝ)) ≤
        (#{p ∈ Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊ | ((p : ℕ) : ZMod q) = a} : ℝ) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), (tendsto_rpow_atTop hδ).eventually_ge_atTop 2,
    eventually_half_mainTerm_le_primeCountAP_sub_sqrt hδ]
    with U hU hUδ hbound q a β hβ c hc E hhi hlo
  have hU₁ : 1 < U := by linarith
  have hUβ : 2 ≤ U ^ β := hUδ.trans (rpow_le_rpow_of_exponent_le hU₁.le hβ.1)
  have hμ : 0 ≤ if 0 < c then min 1 ((1 - β) * log U) else 1 := by
    split_ifs <;> positivity [sub_nonneg.mpr hβ.2, log_nonneg hU₁.le]
  have hmain := ite_mul_div_le_logIntegral_sub_mul_logIntegral_rpow hU hUβ hc hμ
  have hscaled := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hmain (Nat.cast_nonneg q.totient)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [card_filter_primesLE_sdiff_eq_primeCountAP_sub q a
    (sqrt_le_self_iff.mpr (Or.inr hU₁.le))]
  refine le_trans ?_ (hbound q a β hβ c hc hhi hlo)
  convert hscaled using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Chebyshev
