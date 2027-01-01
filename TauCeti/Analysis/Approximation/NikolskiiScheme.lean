/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Nikolskii inequalities for a family of sets of functions

Nikolskii's inequality of dimension `D` at the exponent `p` for a family `S n` of sets of
functions says that `‖a‖_∞ ≤ C n ^ (D / p) ‖a‖_p` for every `a ∈ S n` and `n ≥ 1`. This file
transfers such an inequality to smaller exponents and derives from it bounds between `Lᵖ` and
`Lʳ` for `p ≤ r ≤ ∞`. The measure and the family are arbitrary, and the exponents may lie
below `1`. These bounds are used to prove embeddings between Besov spaces.

## Main results

* `TauCeti.eLpNorm_top_le_of_nikolskii_of_le`: Nikolskii's inequality at `p₀` implies Nikolskii's
  inequality at every `0 < p ≤ p₀`, with constant `C ^ (p₀ / p)`.
* `TauCeti.eLpNorm_le_of_nikolskii`: Nikolskii's inequality at `p` bounds `‖a‖_r` by
  a multiple of `‖a‖_p` for every `p ≤ r ≤ ∞`.

## References

* Z. Ditzian, A. Prymak, *On Nikol'skii inequalities for domains in ℝᵈ*, Constructive
  Approximation 44 (2016), 23–51, Theorem 2.1.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [TopologicalSpace E] [ContinuousENorm E]

/-- **Transfer of Nikolskii's inequality to smaller exponents.** If every function in a family
of sets is essentially bounded and satisfies Nikolskii's inequality of dimension `D` at the
exponent `p₀` with constant `C`, then the family satisfies Nikolskii's inequality at every
`0 < p ≤ p₀` with constant `C ^ (p₀ / p)`. See Ditzian–Prymak (2016), Theorem 2.1. -/
theorem eLpNorm_top_le_of_nikolskii_of_le {S : ℕ → Set (Ω → E)} {D : ℝ}
    {p p₀ C : ℝ≥0∞} (hp : p ≠ 0) (hpp₀ : p ≤ p₀) (hp₀ : p₀ ≠ ∞)
    (hfin : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n, eLpNorm a ∞ μ ≠ ∞)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a ∞ μ ≤ C * (n : ℝ≥0∞) ^ (D / p₀.toReal) * eLpNorm a p₀ μ) :
    ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a ∞ μ ≤
        C ^ (p₀.toReal / p.toReal) * (n : ℝ≥0∞) ^ (D / p.toReal) * eLpNorm a p μ := by
  intro n hn a ha
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hp₀ hpp₀)
  have hp₀' : 0 < p₀.toReal := hp'.trans_le (ENNReal.toReal_mono hp₀ hpp₀)
  have key := eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul (f := a) (μ := μ)
    (p := p) (q := ∞) (s := p₀) (r := ∞)
    hp hpp₀ (lt_top_iff_ne_top.2 hp₀) le_top le_rfl (hfin n hn a ha) (h n hn a ha)
  have he : (p⁻¹.toReal - (∞ : ℝ≥0∞)⁻¹.toReal) /
      (p₀⁻¹.toReal - (∞ : ℝ≥0∞)⁻¹.toReal) = p₀.toReal / p.toReal := by
    simp only [ENNReal.toReal_inv, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    field_simp
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp₀'.le hp'.le),
    ← ENNReal.rpow_mul] at key
  have hd : D / p₀.toReal * (p₀.toReal / p.toReal) = D / p.toReal := by field_simp
  rwa [hd] at key

/-- **Nikolskii's inequality between intermediate exponents.** If a family of sets of functions
satisfies Nikolskii's inequality of dimension `D` at the exponent `p > 0` with constant `C`,
then for every `p ≤ r ≤ ∞` its functions satisfy
`‖a‖_r ≤ C ^ (1 - p / r) n ^ (D (1 / p - 1 / r)) ‖a‖_p`, where `1 / r = 0` for `r = ∞`. -/
theorem eLpNorm_le_of_nikolskii {S : ℕ → Set (Ω → E)} {D : ℝ} {p r C : ℝ≥0∞}
    (hp : p ≠ 0) (hpr : p ≤ r)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a ∞ μ ≤ C * (n : ℝ≥0∞) ^ (D / p.toReal) * eLpNorm a p μ) :
    ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a r μ ≤
        C ^ (1 - p.toReal * r⁻¹.toReal) *
          (n : ℝ≥0∞) ^ (D * (p.toReal⁻¹ - r⁻¹.toReal)) * eLpNorm a p μ := by
  intro n hn a ha
  by_cases hpt : p = ∞
  · have hrt : r = ∞ := top_unique (hpt ▸ hpr)
    subst hpt hrt
    simpa using h n hn a ha
  have hp' : p.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hp, hpt⟩
  have key := eLpNorm_le_rpow_mul_eLpNorm_of_le_of_le (f := a) (μ := μ) (q := r)
    hp hpr le_top (h n hn a ha)
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] at key
  have hθ : 0 ≤ (p⁻¹.toReal - r⁻¹.toReal) / p⁻¹.toReal := by
    exact div_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hp)
      (ENNReal.inv_le_inv.2 hpr))) ENNReal.toReal_nonneg
  have he : (p⁻¹.toReal - r⁻¹.toReal) / p⁻¹.toReal = 1 - p.toReal * r⁻¹.toReal := by
    rw [ENNReal.toReal_inv]
    field_simp
  have hd : D / p.toReal * (1 - p.toReal * r⁻¹.toReal) =
      D * (p.toReal⁻¹ - r⁻¹.toReal) := by
    field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ, ← ENNReal.rpow_mul, he, hd] at key
  exact key

end TauCeti
