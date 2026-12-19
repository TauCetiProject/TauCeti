/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Probability.Moments.Basic

/-!
# Herbst's argument for a single random variable

If the entropy of `exp (t Z)` is at most `(t² v / 2) E exp (t Z)` for every `t > 0`, then
`Z - E Z` is sub-Gaussian on the right with variance proxy `v`, that is
`E exp (t (Z - E Z)) ≤ exp (v t² / 2)` for every `t ≥ 0`. This is the step from an entropy
bound to a moment generating function bound through which logarithmic Sobolev inequalities,
and the modified logarithmic Sobolev inequalities on product spaces, yield concentration.

Writing `ψ(t) = log E exp (t (Z - E Z))`, the entropy bound is the differential inequality
`t ψ'(t) - ψ(t) ≤ v t² / 2`, and `ψ(t) / t → 0` as `t → 0⁺` because the right derivative of the
cumulant generating function at `0` is the mean (`TauCeti.tendsto_cgf_div_nhdsGT_zero`). The
comparison lemma `TauCeti.le_mul_integral_of_differential_ineq` with `f(t) = t` and constant
right side `v / 2` then gives `ψ(t) ≤ v t² / 2`.

## Main results

* `TauCeti.entropy_exp_mul_eq`: the entropy of `exp (t X)` is `t E[X exp (t X)] - M log M`
  with `M = E exp (t X)`;
* `TauCeti.entropy_exp_mul_div_mgf_eq`: at interior rates, dividing the entropy by `M` gives
  `t K′(t) - K(t)` for the cumulant generating function `K`;
* `TauCeti.cgf_le_of_entropy_le`: Herbst's argument in the form `cgf X μ t ≤ t E X + v t² / 2`;
* `TauCeti.hasSubgammaMGF_zero_of_entropy_le`: Herbst's argument in the form
  `HasSubgammaMGF (Z - E Z) v 0`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), Proposition 6.1 (p. 169) and (6.2).
* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University (2016),
  Lemma 3.13 (p. 56).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- The entropy of `exp (t X)` in terms of the moment generating function `M = E exp (t X)`:
`Ent(exp (t X)) = t E[X exp (t X)] - M log M`. No integrability is needed, since both sides use
the same Bochner integrals. -/
theorem entropy_exp_mul_eq (t : ℝ) :
    μ.entropy (fun ω ↦ exp (t * X ω)) =
      t * ∫ ω, X ω * exp (t * X ω) ∂μ - mgf X μ t * log (mgf X μ t) := by
  have h : (fun ω ↦ exp (t * X ω) * log (exp (t * X ω))) =
      fun ω ↦ t * (X ω * exp (t * X ω)) := by
    ext ω
    rw [log_exp]
    ring
  rw [Measure.entropy_def, h, integral_const_mul, mgf]

/-- At an interior point of the exponential-integrability domain, the entropy of `exp (t X)`
divided by its expectation is `t K′(t) - K(t)`, where `K` is the cumulant generating function
of `X` (BLM (6.2)). This also holds for the zero measure, when both sides vanish. -/
theorem entropy_exp_mul_div_mgf_eq {t : ℝ} (ht : t ∈ interior (integrableExpSet X μ)) :
    μ.entropy (fun ω ↦ exp (t * X ω)) / mgf X μ t =
      t * deriv (cgf X μ) t - cgf X μ t := by
  rw [entropy_exp_mul_eq, deriv_cgf ht, cgf]
  by_cases h : mgf X μ t = 0
  · simp only [h, div_zero, mul_zero, log_zero, sub_zero]
  field_simp

/-- **Herbst's argument**, uncentred form. Let `μ` be a probability measure and `X` an
integrable random variable such that `exp (t X)` is integrable and
`Ent(exp (t X)) ≤ (t² v / 2) E exp (t X)` for every `t > 0`. Then
`cgf X μ t ≤ t E X + v t² / 2` for every `t > 0`. -/
theorem cgf_le_of_entropy_le [IsProbabilityMeasure μ] (hX : Integrable X μ) {v : ℝ}
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hent : ∀ t : ℝ, 0 < t →
      μ.entropy (fun ω ↦ exp (t * X ω)) ≤ t ^ 2 * v / 2 * mgf X μ t)
    {t : ℝ} (ht : 0 < t) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + v * t ^ 2 / 2 := by
  -- `ψ(s) = cgf X μ s - s E X` satisfies `s ψ'(s) - ψ(s) = Ent(exp (s X)) / E exp (s X)`.
  set m := ∫ ω, X ω ∂μ
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun s ↦ cgf X μ s - s * m)
        ((∫ ω, X ω * exp (s * X ω) ∂μ) / mgf X μ s - m) s := by
    have hi : s ∈ interior (integrableExpSet X μ) :=
      interior_mono (fun r hr ↦ hint r hr) (by rwa [interior_Ioi])
    have h := (analyticAt_cgf hi).differentiableAt.hasDerivAt
    rw [deriv_cgf hi] at h
    exact (h.sub ((hasDerivAt_id' s).mul_const m)).congr_deriv (by rw [one_mul])
  have hlim : Tendsto (fun s ↦ (cgf X μ s - s * m) / s) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_cgf_div_nhdsGT_zero hX one_pos (by simpa using hint 1 one_pos)).sub_const m
    rw [sub_self] at h
    refine (tendsto_congr' ?_).1 h
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  -- The comparison lemma with `f(s) = s` and `g = v / 2` gives `ψ(t) ≤ t · (t v / 2)`.
  have key := le_mul_integral_of_differential_ineq (a := 0) (b := t + 1) (f := fun s ↦ s)
    (G := fun s ↦ cgf X μ s - s * m) (g := fun _ ↦ v / 2) differentiableOn_id
    (fun s hs ↦ hs.1) (fun s hs ↦ (hderiv s hs.1).differentiableAt.differentiableWithinAt)
    continuousOn_const hlim (fun s hs ↦ ?_) t ⟨ht, by linarith⟩
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at key
    linarith
  · -- Divide `Ent(exp (s X)) ≤ (s² v / 2) M` by `M = mgf X μ s > 0`.
    have hM := mgf_pos (hint s hs.1)
    have h := hent s hs.1
    rw [entropy_exp_mul_eq, ← div_le_iff₀ hM, sub_div, mul_div_cancel_left₀ _ hM.ne',
      mul_div_assoc s] at h
    rw [(hderiv s hs.1).deriv, deriv_id'']
    simp only [one_mul, cgf]
    linarith

/-- **Herbst's argument.** Let `μ` be a probability measure and `Z` an integrable random
variable such that `exp (t Z)` is integrable and `Ent(exp (t Z)) ≤ (t² v / 2) E exp (t Z)` for
every `t > 0`. Then `Z - E Z` is sub-Gaussian on the right with variance proxy `v`:
`E exp (t (Z - E Z)) ≤ exp (v t² / 2)` for every `t ≥ 0`.

The integrability of `Z exp (t Z)`, which makes the entropy meaningful, follows from that of
`exp (s Z)` for all `s > 0`, so it is not assumed. -/
theorem hasSubgammaMGF_zero_of_entropy_le [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : Integrable Z μ) {v : ℝ≥0}
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ exp (t * Z ω)) μ)
    (hent : ∀ t : ℝ, 0 < t →
      μ.entropy (fun ω ↦ exp (t * Z ω)) ≤ t ^ 2 * v / 2 * ∫ ω, exp (t * Z ω) ∂μ) :
    HasSubgammaMGF (fun ω ↦ Z ω - ∫ ω', Z ω' ∂μ) v 0 μ := by
  set m := ∫ ω, Z ω ∂μ
  refine ⟨fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · rcases ht.eq_or_lt with rfl | ht
    · simp
    · exact integrable_exp_mul_sub_const_iff.2 (hint t ht)
  · rcases ht.eq_or_lt with rfl | ht
    · simp
    -- `mgf (Z - m) t = exp (cgf Z t - t m)`, and Herbst's argument bounds the exponent.
    rw [mgf_sub_const, ← exp_cgf (hint t ht), ← exp_add]
    refine exp_le_exp.2 ?_
    have h := cgf_le_of_entropy_le hZ hint (fun s hs ↦ by rw [mgf]; exact hent s hs) ht
    have hrhs : (v : ℝ) * t ^ 2 / (2 * (1 - ((0 : ℝ≥0) : ℝ) * t)) = v * t ^ 2 / 2 := by simp
    rw [hrhs]
    linarith

end TauCeti
