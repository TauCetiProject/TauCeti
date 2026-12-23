/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.HilbertTransform.PrincipalValue
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.InvKernel

/-!
# Existence of the Hilbert transform at points of Hölder continuity

The truncated Hilbert transform of `f` at `x` is
`π⁻¹ ∫_ε^∞ (f(x - t) - f(x + t)) / t dt`. Hence, if the odd difference quotient
`t ↦ (f(x - t) - f(x + t)) / t` is integrable on `(0, ∞)` (Dini's condition), then the principal
value exists at `x` and is `π⁻¹` times its integral. For a function in `Lᵖ`, `1 ≤ p < ∞`, the only
condition is at `t = 0`, and it holds where `f` is Hölder continuous of some positive order: there
the quotient is `O(t ^ (r - 1))`. In particular the principal value exists at every point near which
`f` is continuously differentiable, and at every point for a Schwartz function.

## Main results

* `TauCeti.hasHilbertTransformAt_of_integrableOn_Ioi`: Dini's condition.
* `TauCeti.hasHilbertTransformAt_of_holderOnWith`: points of Hölder continuity.
* `TauCeti.hasHilbertTransformAt_of_contDiffAt`: points of continuous differentiability.

## Provenance

The argument follows `SFIT/Hilbert/Pointwise.lean` of B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>).

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, Section 3.2,
  pp. 50-52.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Section 5.1.1.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Real ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ}

/-- **Dini's condition.** If the truncations at `x` converge absolutely and the odd difference
quotient of `f` at `x` is integrable on `(0, ∞)`, then the principal value exists at `x` and is
`π⁻¹` times the integral of that quotient. -/
theorem hasHilbertTransformAt_of_integrableOn_Ioi
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (h : IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioi 0)) :
    HasHilbertTransformAt f (π⁻¹ • ∫ t in Ioi (0 : ℝ), t⁻¹ • (f (x - t) - f (x + t))) x := by
  rw [hasHilbertTransformAt_iff]
  refine ((h.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).const_smul
    π⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hf] with ε hε hfε
  exact (hilbertTruncated_eq_setIntegral_Ioi (le_of_lt hε) hfε).symm

/-- A Hölder bound of order `r` near `x` bounds the odd difference quotient at `x` by a multiple of
`t ^ (r - 1)`. -/
private theorem norm_inv_smul_sub_le {δ : ℝ} {C r : ℝ≥0}
    (hH : HolderOnWith C r f (Metric.ball x δ)) {t : ℝ} (ht : t ∈ Ioo 0 δ) :
    ‖t⁻¹ • (f (x - t) - f (x + t))‖ ≤ C * 2 ^ (r : ℝ) * t ^ ((r : ℝ) - 1) := by
  have hmem₁ : x - t ∈ Metric.ball x δ := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  have hmem₂ : x + t ∈ Metric.ball x δ := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  have hdist : dist (x - t) (x + t) = 2 * t := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    ring
  have h := hH.dist_le hmem₁ hmem₂
  rw [hdist, Real.mul_rpow two_pos.le ht.1.le, dist_eq_norm] at h
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, Real.rpow_sub_one ht.1.ne']
  calc t⁻¹ * ‖f (x - t) - f (x + t)‖ ≤ t⁻¹ * (C * (2 ^ (r : ℝ) * t ^ (r : ℝ))) := by
        gcongr
        exact inv_nonneg.2 ht.1.le
    _ = C * 2 ^ (r : ℝ) * (t ^ (r : ℝ) / t) := by ring

/-- **Existence at points of Hölder continuity.** If `f` is in `Lᵖ`, `1 ≤ p < ∞`, and is Hölder
continuous of some positive order on a ball around `x`, then the principal value exists at `x` and
is `π⁻¹` times the integral of the odd difference quotient. -/
theorem hasHilbertTransformAt_of_holderOnWith {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) {δ : ℝ} (hδ : 0 < δ) {C r : ℝ≥0} (hr : 0 < r)
    (hH : HolderOnWith C r f (Metric.ball x δ)) :
    HasHilbertTransformAt f (π⁻¹ • ∫ t in Ioi (0 : ℝ), t⁻¹ • (f (x - t) - f (x + t))) x := by
  refine hasHilbertTransformAt_of_integrableOn_Ioi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integrableOn_inv_sub_smul_of_memLp hp hp' hf x hε
  have hf₁ : MemLp (fun t ↦ f (x - t)) p :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hf₂ : MemLp (fun t ↦ f (x + t)) p :=
    hf.comp_measurePreserving (measurePreserving_add_left volume x)
  have hsub : MemLp (fun t ↦ f (x - t) - f (x + t)) p := hf₁.sub hf₂
  rw [← Ioo_union_Ici_eq_Ioi hδ]
  refine IntegrableOn.union ?_ ((hsub.integrableOn_inv_smul hp hp' (half_pos hδ)).mono_set
    fun t ht ↦ (half_lt_self hδ).trans_le (le_trans ht (le_abs_self t)))
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ ((r : ℝ) - 1)) (Ioo 0 δ) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 (by linarith [NNReal.coe_pos.2 hr])
  exact (hpow.const_mul _).mono'
    (measurable_inv.aestronglyMeasurable.smul hsub.aestronglyMeasurable).restrict
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ norm_inv_smul_sub_le hH ht)

/-- **Existence at points of continuous differentiability.** If `f` is in `Lᵖ`, `1 ≤ p < ∞`, and is
continuously differentiable near `x`, then the principal value exists at `x`. -/
theorem hasHilbertTransformAt_of_contDiffAt {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (h : ContDiffAt ℝ 1 f x) :
    HasHilbertTransformAt f (π⁻¹ • ∫ t in Ioi (0 : ℝ), t⁻¹ • (f (x - t) - f (x + t))) x := by
  obtain ⟨K, s, hs, hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  exact hasHilbertTransformAt_of_holderOnWith hp hp' hf hδ zero_lt_one
    (hK.mono hball).holderOnWith

end TauCeti
