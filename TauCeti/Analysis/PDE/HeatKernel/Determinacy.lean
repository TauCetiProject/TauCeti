/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-!
# Determinacy from a single heat slice

In Widder's representation of a nonnegative temperature, the initial measure can have infinite
mass. Nevertheless, its Gauss–Weierstrass integral at one time strictly inside the lifespan,
known only near the spatial origin, determines it uniquely.

Weighting by an integrable Gaussian produces a finite measure. Rescaling the centres then
reduces the problem to `MeasureTheory.Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq`.

## References

* D. V. Widder, *Positive temperatures on an infinite rod*, Trans. Amer. Math. Soc. 55 (1944),
  85–95.
-/

open Filter MeasureTheory Real TauCeti Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}

/-- A measure of Gaussian growth is determined by the germ at zero of its
Gauss–Weierstrass integral at any positive time with `4ct < 1`. Here `c` is a common
integrable Gaussian exponent for the two measures. -/
public theorem Measure.ext_of_gaussWeierstrass_eq {c t : ℝ} (ht : 0 < t)
    (hct : 4 * c * t < 1)
    (hμ : Integrable (fun y ↦ exp (-c * ‖y‖ ^ 2)) μ)
    (hν : Integrable (fun y ↦ exp (-c * ‖y‖ ^ 2)) ν)
    (h : gaussWeierstrass μ t =ᶠ[𝓝 0] gaussWeierstrass ν t) : μ = ν := by
  let a := 1 - 4 * c * t
  let b := a / (4 * t)
  have ha : 0 < a := sub_pos.mpr hct
  have hb : 0 < b := div_pos ha (by positivity)
  let w := fun y : E ↦ ENNReal.ofReal (exp (-c * ‖y‖ ^ 2))
  have hw : Measurable w := by fun_prop
  have hw0 (y : E) : w y ≠ 0 := by simpa [w] using exp_pos _
  have hwtop (y : E) : w y ≠ ⊤ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (μ.withDensity w) :=
    isFiniteMeasure_withDensity_ofReal hμ.hasFiniteIntegral
  have : IsFiniteMeasure (ν.withDensity w) :=
    isFiniteMeasure_withDensity_ofReal hν.hasFiniteIntegral
  -- The cross term agrees because the new precision is a times the old one.
  have hsq (x y : E) : heatKernel t (a • x - y) =
      (heatKernel t (a • x) * exp (b * ‖x‖ ^ 2)) *
        ((w y).toReal • exp (-(b * ‖x - y‖ ^ 2))) := by
    rw [heatKernel_apply, heatKernel_apply, ENNReal.toReal_ofReal (exp_pos _).le,
      smul_eq_mul]
    simp only [mul_assoc, ← exp_add]
    congr 2
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left]
    dsimp only [b, a]
    field_simp
    ring
  have hslice (ρ : Measure E) (x : E) : gaussWeierstrass ρ t (a • x) =
      (heatKernel t (a • x) * exp (b * ‖x‖ ^ 2)) *
        ∫ y, exp (-(b * ‖x - y‖ ^ 2)) ∂ρ.withDensity w := by
    rw [gaussWeierstrass_def, integral_withDensity_eq_integral_toReal_smul hw
      (ae_of_all _ fun y ↦ (hwtop y).lt_top)]
    simp only [hsq, integral_const_mul]
  have hscale : Tendsto (fun x : E ↦ a • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul a).tendsto (0 : E)
  have heq : μ.withDensity w = ν.withDensity w := by
    apply Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq hb
    filter_upwards [hscale.eventually h] with x hx
    rw [hslice, hslice] at hx
    exact mul_left_cancel₀ (mul_pos (heatKernel_pos ht _) (exp_pos _)).ne' hx
  rw [← withDensity_inv_same hw (ae_of_all μ hw0) (ae_of_all μ hwtop), heq,
    withDensity_inv_same hw (ae_of_all ν hw0) (ae_of_all ν hwtop)]

end MeasureTheory
