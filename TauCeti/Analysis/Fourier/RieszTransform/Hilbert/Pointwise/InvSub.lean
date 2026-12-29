/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Hilbert transform of a function divided by a linear factor

If the principal value `H f (x) = L` exists, `z ∈ ℂ` is not equal to `x` and `g(t) = f(t) / (t - z)`
is integrable, then the principal value of `g` at `x` exists and

`H g (x) = (x - z)⁻¹ (L + π⁻¹ ∫ g)`.

This inverts the moment formula `H(t g)(x) = x H g (x) - π⁻¹ ∫ g`: the existence of `H g (x)` is
part of the conclusion. It rests on the partial fraction
`1 / ((x - t) (t - z)) = (x - z)⁻¹ (1 / (x - t) + 1 / (t - z))`.

## Main results

* `MeasureTheory.IntegrableOn.hilbertTruncated_inv_sub_smul`: the identity of truncations.
* `TauCeti.HasHilbertTransformAt.inv_sub_smul`: the rule for the principal value.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (4.111), p. 160,
  for the moment formula.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {L : E} {x : ℝ} {z : ℂ}

/-- The truncations of `g(t) = f(t) / (t - z)`: for `x ≠ z`, `ε > 0` and `g` integrable on
`{y | ε < |x - y|}`, `H^{(ε)} g (x) = (x - z)⁻¹ (H^{(ε)} f (x) + π⁻¹ ∫_{|x - t| > ε} g)`. -/
theorem _root_.MeasureTheory.IntegrableOn.hilbertTruncated_inv_sub_smul {ε : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t) {y : ℝ | ε < |x - y|})
    (hz : (x : ℂ) ≠ z) (hε : 0 < ε) :
    hilbertTruncated (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t) ε x = ((x : ℂ) - z)⁻¹ •
      (hilbertTruncated f ε x +
        π⁻¹ • ∫ y : ℝ in {y : ℝ | ε < |x - y|}, ((y : ℂ) - z)⁻¹ • f y) := by
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt measurable_const (by fun_prop)
  -- On the truncation set the kernel `(x - y)⁻¹` is bounded by `ε⁻¹`.
  have hg : IntegrableOn (fun y : ℝ ↦ (x - y)⁻¹ • ((y : ℂ) - z)⁻¹ • f y) {y : ℝ | ε < |x - y|} :=
    Integrable.bdd_smul (𝕜 := ℝ) hf ε⁻¹
      (by fun_prop : Measurable fun y : ℝ ↦ (x - y)⁻¹).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun y (hy : ε < |x - y|) ↦ by
        rw [norm_inv, Real.norm_eq_abs]
        exact inv_anti₀ hε hy.le)
  have hg' : IntegrableOn (fun y : ℝ ↦ ((x : ℂ) - z) • ((x - y)⁻¹ • ((y : ℂ) - z)⁻¹ • f y))
      {y : ℝ | ε < |x - y|} := hg.smul _
  -- Only the real part of `z` can be a real `y` with `y = z`.
  have hae : ∀ᵐ y : ℝ, y ≠ z.re := (countable_singleton z.re).ae_notMem volume
  have key : ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y =
      ∫ y : ℝ in {y : ℝ | ε < |x - y|},
        (((x : ℂ) - z) • ((x - y)⁻¹ • ((y : ℂ) - z)⁻¹ • f y) - ((y : ℂ) - z)⁻¹ • f y) := by
    refine setIntegral_congr_ae hS ?_
    filter_upwards [hae] with y hyz (hy : ε < |x - y|)
    have hxy : (x : ℂ) - y ≠ 0 := by exact_mod_cast abs_pos.1 (hε.trans hy)
    have hy' : (y : ℂ) - z ≠ 0 := fun h ↦ hyz (by simp [← sub_eq_zero.1 h])
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    field_simp
    ring
  rw [hilbertTruncated_def, hilbertTruncated_def, key, integral_sub hg' hf, integral_smul,
    smul_sub, sub_add_cancel, smul_comm π⁻¹, inv_smul_smul₀ (sub_ne_zero.2 hz)]

/-- **The Hilbert transform of a function divided by a linear factor.** If `H f (x) = L`, `x ≠ z`
and `g(t) = f(t) / (t - z)` is integrable, then `H g (x) = (x - z)⁻¹ (L + π⁻¹ ∫ g)`. -/
theorem HasHilbertTransformAt.inv_sub_smul (h : HasHilbertTransformAt f L x) (hz : (x : ℂ) ≠ z)
    (hf : Integrable fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t) :
    HasHilbertTransformAt (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t)
      (((x : ℂ) - z)⁻¹ • (L + π⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • f t)) x := by
  rw [hasHilbertTransformAt_iff_tendsto] at h ⊢
  have hset (ε : ℝ) : univ \ Metric.closedBall x ε = {y : ℝ | ε < |x - y|} := by
    ext y
    simp [Real.dist_eq, abs_sub_comm y x]
  have hlim := (integrableOn_univ.2 hf).tendsto_integral_sdiff_closedBall_nhdsGT
    (measure_singleton x)
  simp only [hset, setIntegral_univ] at hlim
  refine ((h.add (hlim.const_smul π⁻¹)).const_smul ((x : ℂ) - z)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hf.integrableOn.hilbertTruncated_inv_sub_smul hz hε).symm

end TauCeti
