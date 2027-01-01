/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Nikolskii inequalities for a family of sets of functions

Nikolskii's inequality of dimension `D` at the exponent `p` for a family `S n` of sets of
functions says that `‖a‖_∞ ≤ C n ^ (D / p) ‖a‖_p` for every `a ∈ S n` and `n ≥ 1`. This file
transfers such an inequality to smaller exponents and derives from it bounds between `Lᵖ` and
`Lʳ` for `p ≤ r ≤ ∞`. The measure and the family are arbitrary, and the exponents may lie
below `1`. These bounds are used to prove embeddings between Besov spaces.

## Main results

* `TauCeti.nikolskii_scheme_of_le`: Nikolskii's inequality at `p₀` implies Nikolskii's
  inequality at every `0 < p ≤ p₀`, with constant `C ^ (p₀ / p)`.
* `TauCeti.nikolskii_scheme_eLpNorm_le`: Nikolskii's inequality at `p` bounds `‖a‖_r` by
  a multiple of `‖a‖_p` for every `p ≤ r ≤ ∞`.

## References

* Z. Ditzian, A. Prymak, *On Nikol'skii inequalities for domains in ℝᵈ*, Constructive
  Approximation 44 (2016), 23–51, Theorem 2.1.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal NNReal

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [TopologicalSpace E] [ContinuousENorm E]

private lemma ofReal_nikolskii_rpow {C : ℝ≥0} {D p u : ℝ} {n : ℕ}
    (hu : 0 ≤ u) :
    ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ (D / p)) ^ u =
      ENNReal.ofReal ((C : ℝ) ^ u * (n : ℝ) ^ (D / p * u)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnpow : 0 ≤ (n : ℝ) ^ (D / p) := Real.rpow_nonneg hn0 _
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg C.coe_nonneg hnpow) hu,
    Real.mul_rpow C.coe_nonneg hnpow, ← Real.rpow_mul hn0]

/-- **Transfer of Nikolskii's inequality to smaller exponents.** If every function in a family
of sets is essentially bounded and satisfies Nikolskii's inequality of dimension `D` at the
exponent `p₀` with constant `C`, then the family satisfies Nikolskii's inequality at every
`0 < p ≤ p₀` with constant `C ^ (p₀ / p)`. See Ditzian–Prymak (2016), Theorem 2.1. -/
theorem nikolskii_scheme_of_le {S : ℕ → Set (Ω → E)} {D p p₀ : ℝ} {C : ℝ≥0}
    (hp : 0 < p) (hpp₀ : p ≤ p₀)
    (hfin : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n, eLpNorm a ∞ μ ≠ ∞)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a ∞ μ ≤
        ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ (D / p₀)) * eLpNorm a (ENNReal.ofReal p₀) μ) :
    ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a ∞ μ ≤
        ENNReal.ofReal ((C : ℝ) ^ (p₀ / p) * (n : ℝ) ^ (D / p)) *
          eLpNorm a (ENNReal.ofReal p) μ := by
  intro n hn a ha
  have hp₀ : 0 < p₀ := hp.trans_le hpp₀
  have hle : ENNReal.ofReal p ≤ ENNReal.ofReal p₀ := ENNReal.ofReal_le_ofReal hpp₀
  have key := eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul (f := a) (μ := μ)
    (p := ENNReal.ofReal p) (q := ∞) (s := ENNReal.ofReal p₀) (r := ∞)
    (ENNReal.ofReal_pos.2 hp).ne' hle ENNReal.ofReal_lt_top le_top le_rfl
    (hfin n hn a ha) (h n hn a ha)
  have he : ((ENNReal.ofReal p)⁻¹.toReal - (∞ : ℝ≥0∞)⁻¹.toReal) /
      ((ENNReal.ofReal p₀)⁻¹.toReal - (∞ : ℝ≥0∞)⁻¹.toReal) = p₀ / p := by
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hp₀.le,
      ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    field_simp
  rw [he, ofReal_nikolskii_rpow (div_nonneg hp₀.le hp.le)] at key
  have hd : D / p₀ * (p₀ / p) = D / p := by field_simp
  rwa [hd] at key

/-- **Nikolskii's inequality between intermediate exponents.** If a family of sets of functions
satisfies Nikolskii's inequality of dimension `D` at the exponent `p > 0` with constant `C`,
then for every `p ≤ r ≤ ∞` its functions satisfy
`‖a‖_r ≤ C ^ (1 - p / r) n ^ (D (1 / p - 1 / r)) ‖a‖_p`, where `1 / r = 0` for `r = ∞`. -/
theorem nikolskii_scheme_eLpNorm_le {S : ℕ → Set (Ω → E)} {D p : ℝ} {C : ℝ≥0}
    {r : ℝ≥0∞} (hp : 0 < p) (hpr : ENNReal.ofReal p ≤ r)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a ∞ μ ≤
        ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ (D / p)) * eLpNorm a (ENNReal.ofReal p) μ) :
    ∀ n : ℕ, 1 ≤ n → ∀ a ∈ S n,
      eLpNorm a r μ ≤
        ENNReal.ofReal ((C : ℝ) ^ (1 - p * (r⁻¹).toReal) *
          (n : ℝ) ^ (D * (1 / p - (r⁻¹).toReal))) *
          eLpNorm a (ENNReal.ofReal p) μ := by
  intro n hn a ha
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  set θ := ((ENNReal.ofReal p)⁻¹.toReal - r⁻¹.toReal) /
    ((ENNReal.ofReal p)⁻¹.toReal - (∞ : ℝ≥0∞)⁻¹.toReal) with hθdef
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
    (TauCeti.mem_Icc_and_inv_eq_of_le_of_le hpne hpr le_top).1
  have hθe : θ = 1 - p * (r⁻¹).toReal := by
    rw [hθdef, ENNReal.toReal_inv (a := ENNReal.ofReal p), ENNReal.toReal_ofReal hp.le,
      ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    field_simp
  have hi := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_le_of_le (f := a) (μ := μ)
    hpne hpr (le_top : r ≤ ∞)
  have hd : D / p * (1 - p * (r⁻¹).toReal) = D * (1 / p - (r⁻¹).toReal) := by
    field_simp
  calc eLpNorm a r μ
      ≤ eLpNorm a (ENNReal.ofReal p) μ ^ (1 - θ) * eLpNorm a ∞ μ ^ θ := hi
    _ ≤ eLpNorm a (ENNReal.ofReal p) μ ^ (1 - θ) *
        (ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ (D / p)) *
          eLpNorm a (ENNReal.ofReal p) μ) ^ θ := by
        gcongr
        · exact hθ.1
        · exact h n hn a ha
    _ = ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ (D / p)) ^ θ *
          eLpNorm a (ENNReal.ofReal p) μ := by
        simpa only [one_mul, ENNReal.one_rpow] using
          ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.1 hθ.2 1
            (ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ (D / p)))
            (eLpNorm a (ENNReal.ofReal p) μ)
    _ = _ := by
        rw [ofReal_nikolskii_rpow hθ.1, hθe, hd]

end TauCeti
