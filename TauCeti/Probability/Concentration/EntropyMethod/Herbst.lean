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
import TauCeti.Probability.Moments.Convex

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

/-- **Herbst's argument on a finite interval.** If the exponential moment at `t > 0` is finite
and `Ent(exp (s X)) ≤ (s² v / 2) E exp (s X)` for `0 < s < t`, then
`cgf X μ t ≤ t E X + v t² / 2`. No entropy estimate at the endpoint is required. -/
theorem cgf_le_of_entropy_le [IsProbabilityMeasure μ] (hX : Integrable X μ) {v t : ℝ}
    (ht : 0 < t) (hint : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hent : ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * X ω)) ≤ s ^ 2 * v / 2 * mgf X μ s) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + v * t ^ 2 / 2 := by
  set m := ∫ ω, X ω ∂μ
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ interior (integrableExpSet X μ) :=
    interior_mono (s := Ioo 0 t)
      (fun r hr ↦ integrable_exp_mul_of_nonneg_of_le hint hr.1.le hr.2.le)
      (by rwa [interior_Ioo])
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r ↦ cgf X μ r - r * m) (deriv (cgf X μ) s - 1 * m) s :=
    (analyticAt_cgf (hi s hs)).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' s).mul_const m)
  have hlim : Tendsto (fun s ↦ (cgf X μ s - s * m) / s) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_cgf_div_nhdsGT_zero hX ht hint).sub_const m
    rw [sub_self] at h
    refine (tendsto_congr' ?_).1 h
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  have key := le_mul_integral_of_differential_ineq (a := 0) (b := t) (f := fun s ↦ s)
    (G := fun s ↦ cgf X μ s - s * m) (g := fun _ ↦ v / 2) differentiableOn_id
    (fun s hs ↦ hs.1) (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    continuousOn_const hlim (fun s hs ↦ ?_)
  · -- Continuity from the left holds even at the boundary of the moment domain.
    have hm := (continuousOn_mgf_Icc (a := 0) (by simp) hint t ⟨ht.le, le_rfl⟩)
      |>.mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self)
    have hc : Tendsto (cgf X μ) (𝓝[<] t) (𝓝 (cgf X μ t)) :=
      hm.tendsto.log (mgf_pos hint).ne'
    refine le_of_tendsto_of_tendsto hc
      (Continuous.continuousWithinAt (f := fun s : ℝ ↦ s * m + v * s ^ 2 / 2) (by fun_prop)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have h := key s hs
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    linarith
  · have hM := mgf_pos (integrable_exp_mul_of_nonneg_of_le hint hs.1.le hs.2.le)
    have h := hent s hs
    rw [← div_le_iff₀ hM, entropy_exp_mul_div_mgf_eq (hi s hs)] at h
    rw [(hd s hs).deriv, deriv_id'']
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
    have h := cgf_le_of_entropy_le hZ ht (hint t ht) (fun s hs ↦ hent s hs.1)
    have hrhs : (v : ℝ) * t ^ 2 / (2 * (1 - ((0 : ℝ≥0) : ℝ) * t)) = v * t ^ 2 / 2 := by simp
    rw [hrhs]
    linarith

end TauCeti
