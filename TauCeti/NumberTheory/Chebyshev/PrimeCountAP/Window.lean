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

/-- Counting the primes in a residue class in `(x, y]` amounts to subtracting the endpoint
counts. The cutoffs are rounded down, as in `primeCountAP`. -/
theorem card_filter_primesLE_sdiff_eq_primeCountAP_sub (q : ℕ) (a : ZMod q) {x y : ℝ}
    (hxy : x ≤ y) :
    (#{p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a} : ℝ) =
      (primeCountAP q a y : ℝ) - primeCountAP q a x := by
  have hsub := Nat.primesLE_mono (Nat.floor_mono hxy)
  have hfilter :
      {p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a} =
        {p ∈ Nat.primesLE ⌊y⌋₊ | ((p : ℕ) : ZMod q) = a} \
        {p ∈ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a} := by
    ext p
    simp only [mem_filter, Finset.mem_sdiff]
    tauto
  rw [hfilter, card_sdiff_of_subset (filter_subset_filter _ hsub),
    Nat.cast_sub (card_le_card (filter_subset_filter _ hsub)), primeCountAP_def, primeCountAP_def]

/-- At both endpoints of a sufficiently large square-root window, suppose the prime counts
are bounded below at `U` and above at `√U` by the same corrected main term with a relative
error of at most `1/5`. The window then contains at least half the corrected main term at `U`.
The cutoff is independent of the modulus, the class, and the exceptional zero. -/
theorem eventually_half_mainTerm_le_primeCountAP_sub_sqrt :
    ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q), ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ c ≤ 1,
      let E := fun x : ℝ ↦ (logIntegral x - c * logIntegral (x ^ β)) / (q.totient : ℝ)
      E U - E U / 5 ≤ (primeCountAP q a U : ℝ) →
      (primeCountAP q a √U : ℝ) ≤ E √U + E √U / 5 →
      E U / 2 ≤ (primeCountAP q a U : ℝ) - primeCountAP q a √U := by
  have hratio := tendsto_sqrt_atTop.eventually
    (eventually_logIntegral_sub_mul_logIntegral_rpow_le_mul_sq (by norm_num : 0 < (1 / 4 : ℝ)))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hratio] with U hU hratio q a β hβ c hc E hhi hlo
  have hquarter := div_le_div_of_nonneg_right (hratio β hβ c hc) (Nat.cast_nonneg q.totient)
  rw [sq_sqrt hU, mul_div_assoc] at hquarter
  have hquarter' : E √U ≤ (1 / 4 : ℝ) * E U := hquarter
  linarith only [hquarter', hhi, hlo]

/-- The prime count on `(√U, U]` retains the depletion factor of the exceptional main term
when the lower estimate at `U` and the upper estimate at `√U` have relative error at most
`1/5`. Use `c = 0` for an estimate without an exceptional term, with `β = 1/2`. -/
theorem eventually_le_card_primeCountAP_window_of_relative_error :
    ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q), ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ c ≤ 1,
      let E := fun x : ℝ ↦ (logIntegral x - c * logIntegral (x ^ β)) / (q.totient : ℝ)
      E U - E U / 5 ≤ (primeCountAP q a U : ℝ) →
      (primeCountAP q a √U : ℝ) ≤ E √U + E √U / 5 →
      U * min 1 ((1 - β) * log U) / (4 * log U * (q.totient : ℝ)) ≤
        (#{p ∈ Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊ | ((p : ℕ) : ZMod q) = a} : ℝ) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_half_mainTerm_le_primeCountAP_sub_sqrt]
    with U hU hbound q a β hβ c hc E hhi hlo
  have hU₁ : 1 < U := by linarith
  have hUβ : 2 ≤ U ^ β := by
    calc
      _ ≤ U ^ (1 / 2 : ℝ) := by
        rw [← sqrt_eq_rpow]
        exact le_sqrt_of_sq_le (by norm_num; exact hU)
      _ ≤ _ := rpow_le_rpow_of_exponent_le hU₁.le hβ.1
  have hmain := mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow hU₁ hβ.2 hUβ hc
  have hscaled := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hmain (Nat.cast_nonneg q.totient)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [card_filter_primesLE_sdiff_eq_primeCountAP_sub q a
    (sqrt_le_self_iff.mpr (Or.inr hU₁.le))]
  refine le_trans ?_ (hbound q a β hβ c hc hhi hlo)
  convert hscaled using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Chebyshev
