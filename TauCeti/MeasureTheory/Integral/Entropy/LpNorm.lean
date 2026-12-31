/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Analysis.Calculus.ParametricIntegral.Rpow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The entropy derivative of a varying-exponent norm

For a positive family on a compact space with a finite measure, differentiating the logarithm
of its norm with a varying exponent gives an entropy term and a pairing with the derivative
of the family. Joint continuity of the family and its time derivative justifies differentiation
under the integral, without any differentiable structure on the compact space. In particular,
the result applies to smooth positive functions evolving on the circle.

This is the calculus identity used in the semigroup proof of hypercontractivity: the derivative
of the exponent multiplies the entropy, while the time derivative of the family supplies the
generator pairing.

The computation extends `MeasureTheory.hasDerivAt_lpNorm_ofReal` in
`TauCeti.MeasureTheory.Integral.Entropy.Finite.LpNorm`. Differentiation under the integral
uses `TauCeti.hasFDerivAt_integral_of_compact_support`.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics **97** (1975),
  1061–1083.
* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, Journal of Functional Analysis **37** (1980), 218–234.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {U : Set ℝ} {g g' : ℝ × X → ℝ} {q : ℝ → ℝ} {q' : ℝ} {t : ℝ}

/-- The derivative of the logarithmic `Lᵖ` norm of a positive smooth family on a compact
space, when the exponent is differentiable at the evaluation point. The exponent derivative
contributes the entropy of the corresponding power. The time domain need only be a
neighbourhood of that point, and positivity is required only at that point. The measure may be
any finite measure, including the zero measure. -/
theorem hasDerivAt_log_lpNorm_of_continuousOn
    (hU : U ∈ 𝓝 t) (hg : ContinuousOn g (U ×ˢ univ))
    (hg' : ContinuousOn g' (U ×ˢ univ))
    (hdg : ∀ s ∈ U, ∀ x, HasDerivAt (fun r ↦ g (r, x)) (g' (s, x)) s)
    (hdq : HasDerivAt q q' t)
    (hpos : ∀ x, 0 < g (t, x)) (hqt : 0 < q t) :
    HasDerivAt (fun s ↦ Real.log (lpNorm (fun x ↦ g (s, x)) (.ofReal (q s)) μ))
      ((q' / q t ^ 2 * μ.entropy (fun x ↦ g (t, x) ^ q t) +
        ∫ x, g (t, x) ^ (q t - 1) * g' (t, x) ∂μ) /
        (∫ x, g (t, x) ^ q t ∂μ)) t := by
  have ht := mem_of_mem_nhds hU
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp only [lpNorm_measure_zero, Real.log_zero, Measure.entropy_zero_measure,
      integral_zero_measure, mul_zero, zero_add, zero_div]
    exact hasDerivAt_const t 0
  let M : ℝ → ℝ := fun s ↦ ∫ x, g (s, x) ^ q s ∂μ
  let L : ℝ := ∫ x, g (t, x) ^ q t * Real.log (g (t, x)) ∂μ
  let D : ℝ := ∫ x, g (t, x) ^ (q t - 1) * g' (t, x) ∂μ
  have hgt : Continuous (fun x ↦ g (t, x)) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, mem_univ _⟩)
  have hgt' := hg'.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, trivial⟩)
  have hpow (r : ℝ) : Continuous (fun x ↦ g (t, x) ^ r) :=
    hgt.rpow_const (fun x ↦ Or.inl (hpos x).ne')
  have hlog := hgt.log (fun x ↦ (hpos x).ne')
  have hM : HasDerivAt M (q t * D + q' * L) t := by
    have hDi : Integrable (fun x ↦ g (t, x) ^ (q t - 1) * g' (t, x)) μ :=
      ((hpow _).mul hgt').integrable_of_compactSpace
    have hLi : Integrable (fun x ↦ g (t, x) ^ q t * Real.log (g (t, x))) μ :=
      ((hpow _).mul hlog).integrable_of_compactSpace
    convert hasDerivAt_integral_rpow_of_continuousOn (μ := μ)
      hU hg hg' hdg hdq hpos using 1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hDi.const_mul _) (hLi.const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun _ ↦ by ring
  have hMpos : 0 < M t := by
    apply (integral_pos_iff_support_of_nonneg (fun x ↦ (Real.rpow_pos_of_pos (hpos x) _).le)
      ((hpow _).integrable_of_compactSpace)).2
    have hne : ∀ x, g (t, x) ^ q t ≠ 0 := fun x ↦ (Real.rpow_pos_of_pos (hpos x) _).ne'
    simpa [Function.support, hne] using (Measure.measure_univ_pos.mpr hμ.out)
  have hent : μ.entropy (fun x ↦ g (t, x) ^ q t) = q t * L - M t * Real.log (M t) := by
    rw [Measure.entropy_def, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by dsimp only; rw [Real.log_rpow (hpos x)]; ring
  have hev : (fun s ↦ Real.log (lpNorm (fun x ↦ g (s, x)) (.ofReal (q s)) μ))
      =ᶠ[𝓝 t] fun s ↦ Real.log (M s) / q s := by
    have hposev : ∀ᶠ s in 𝓝 t, ∀ x, 0 < g (s, x) := by
      simpa using isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
        (hg.continuousAt (prod_mem_nhds hU univ_mem)).eventually (lt_mem_nhds (hpos x))
    filter_upwards [hU, hposev, hdq.continuousAt.eventually (lt_mem_nhds hqt)] with s hs hps hqs
    have hgs : Continuous (fun x ↦ g (s, x)) :=
      hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hs, mem_univ _⟩)
    rw [log_lpNorm_eq_log_integral_norm_rpow_div hgs.aestronglyMeasurable hqs]
    simp only [Real.norm_of_nonneg (hps _).le, M]
  refine (((hM.log hMpos.ne').div hdq hqt.ne').congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hent]
  dsimp only [M, D] at hMpos ⊢
  field_simp [hMpos.ne', hqt.ne']
  ring

end MeasureTheory
