/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpOrder
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Steinhaus.Projection

/-!
# The constant `π / 2` between the Taylor and lattice norms is sharp

In the real Banach lattice `L¹(ν)` of the uniform phase law `ν` on the unit circle, take the two
coordinate functions `x = Re` and `y = Im`. Their lattice `ℓ²` sum is the constant function
`(x² + y²)^(1/2) = 1`, of norm one. Every rotated real part `a x + b y` with `a² + b² = 1` is
`ζ ↦ Re (w ζ)` for a unimodular `w`, and has `L¹` norm equal to the mean absolute real projection
`2 / π` of a uniform phase. So the Taylor norm of `x + i y` is `2 / π`, and the upper bound
`TauCeti.Complexification.norm_le_pi_div_two_mul_norm_of_latticePower` is attained.

## Main results

* `TauCeti.Complexification.exists_latticePower_norm_eq_one_and_norm_eq_two_div_pi`: an element
  of the complexification of `L¹(ν; ℝ)` of Taylor norm `2 / π` whose lattice modulus has norm one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume II,
  Appendix F.
-/

public section

noncomputable section

open MeasureTheory TauCeti.Probability
open scoped Real ComplexConjugate

namespace TauCeti.Complexification

/-- A continuous real function dominated by the modulus is integrable for the uniform phase law,
which lives on the unit circle. -/
private theorem memLp_one_phaseLaw {g : ℂ → ℝ} (hg : Continuous g) (hg1 : ∀ c, |g c| ≤ ‖c‖) :
    MemLp g 1 phaseLaw :=
  MemLp.of_bound hg.aestronglyMeasurable 1 (ae_norm_eq_one_phaseLaw.mono fun c hc ↦ by
    simpa [hc] using hg1 c)

/-- The real coordinate `ζ ↦ Re ζ` as an element of `L¹(ν; ℝ)`. -/
private def reL1 : Lp ℝ 1 phaseLaw :=
  (memLp_one_phaseLaw Complex.continuous_re Complex.abs_re_le_norm).toLp

/-- The imaginary coordinate `ζ ↦ Im ζ` as an element of `L¹(ν; ℝ)`. -/
private def imL1 : Lp ℝ 1 phaseLaw :=
  (memLp_one_phaseLaw Complex.continuous_im Complex.abs_im_le_norm).toLp

/-- The combination of the coordinates with coefficient `a` is the real part of multiplication by
`conj a`. -/
private theorem coeFn_re_smul_add_im_smul (a : ℂ) :
    ⇑(a.re • reL1 + a.im • imL1) =ᵐ[phaseLaw] fun c ↦ (conj a * c).re := by
  filter_upwards [Lp.coeFn_add (a.re • reL1) (a.im • imL1), Lp.coeFn_smul a.re reL1,
    Lp.coeFn_smul a.im imL1,
    (memLp_one_phaseLaw Complex.continuous_re Complex.abs_re_le_norm).coeFn_toLp,
    (memLp_one_phaseLaw Complex.continuous_im Complex.abs_im_le_norm).coeFn_toLp]
    with c h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, reL1, imL1, h4, h5]
  simp [Complex.mul_re]

/-- The combination of the coordinates with coefficient `a` has `L¹` norm `(2 / π) ‖a‖`. -/
private theorem norm_re_smul_add_im_smul (a : ℂ) :
    ‖a.re • reL1 + a.im • imL1‖ = 2 / π * ‖a‖ := by
  rw [L1.norm_eq_integral_norm,
    integral_congr_ae ((coeFn_re_smul_add_im_smul a).mono fun c hc ↦ congrArg norm hc)]
  simpa using integral_abs_re_mul_phaseLaw (conj a)

/-- The lattice `ℓ²` sum of the two coordinates is the constant function one. -/
private theorem latticePower_reL1_imL1 :
    LatticePower 2 ![reL1, imL1] (Lp.const 1 phaseLaw (1 : ℝ)) := by
  refine latticePower_two_fin_two_iff.2 ⟨?_, fun v hv ↦ ?_⟩
  · -- every unit combination is at most one almost everywhere
    rintro _ ⟨β, hβ, rfl⟩
    rw [← Lp.coeFn_le]
    filter_upwards [coeFn_re_smul_add_im_smul β, Lp.coeFn_const (p := 1) (μ := phaseLaw) (1 : ℝ),
      ae_norm_eq_one_phaseLaw] with c h1 h2 h3
    rw [h1, h2, Function.const_apply]
    calc (conj β * c).re ≤ ‖conj β * c‖ := Complex.re_le_norm _
      _ ≤ 1 := by simpa [h3] using mem_closedBall_zero_iff.1 hβ
  · -- an upper bound of the unit combinations is at least one almost everywhere, by testing a
    -- countable dense set of coefficients and then the coefficient `ζ` itself at each point `ζ`
    obtain ⟨D, hDc, hDd⟩ :=
      TopologicalSpace.exists_countable_dense (Metric.closedBall (0 : ℂ) 1)
    have hD : ∀ᵐ c ∂phaseLaw, ∀ β ∈ D, (conj (β : ℂ) * c).re ≤ v c := by
      refine (ae_ball_iff hDc).2 fun β _ ↦ ?_
      filter_upwards [coeFn_re_smul_add_im_smul β, (Lp.coeFn_le _ _).2 (hv ⟨β, β.property, rfl⟩)]
        with c h1 h2
      rw [← h1]
      exact h2
    rw [← Lp.coeFn_le]
    filter_upwards [hD, Lp.coeFn_const (p := 1) (μ := phaseLaw) (1 : ℝ),
      ae_norm_eq_one_phaseLaw] with c h1 h2 h3
    have hclosed : IsClosed {β : Metric.closedBall (0 : ℂ) 1 | (conj (β : ℂ) * c).re ≤ v c} :=
      isClosed_le (by fun_prop) continuous_const
    have hall := hDd.closure_eq ▸ hclosed.closure_subset_iff.2 h1
    have hc := hall (Set.mem_univ ⟨c, by simp [h3]⟩)
    have hc1 : (conj c * c).re = 1 := by
      rw [Complex.conj_mul', h3]
      norm_num
    rw [h2, Function.const_apply, ← hc1]
    exact hc

/-- **Sharpness of `π / 2`.** In the complexification of the real `L¹` space of the uniform phase
law, the coordinate functions `Re + i Im` have Taylor norm `2 / π`, while their lattice `ℓ²` sum
has norm one. -/
theorem exists_latticePower_norm_eq_one_and_norm_eq_two_div_pi :
    ∃ (z : Complexification (Lp ℝ 1 phaseLaw)) (u : Lp ℝ 1 phaseLaw),
      LatticePower 2 ![z.re, z.im] u ∧ ‖u‖ = 1 ∧ ‖z‖ = 2 / π := by
  refine ⟨⟨reL1, imL1⟩, _, latticePower_reL1_imL1, ?_, le_antisymm (norm_le_iff.2 fun w ↦ ?_) ?_⟩
  · simpa using Lp.norm_const (E := ℝ) (μ := phaseLaw) (c := 1) (p := 1) one_ne_zero
  · -- every rotated real part has norm `2 / π`
    have h := norm_re_smul_add_im_smul (conj (w : ℂ))
    simp only [Complex.conj_re, Complex.conj_im, Complex.norm_conj, Circle.norm_coe,
      mul_one] at h
    rw [smul_re, ← h, neg_smul, sub_eq_add_neg]
  · have h := norm_re_smul_add_im_smul 1
    simp only [Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero, norm_one,
      mul_one] at h
    exact h ▸ norm_re_le (⟨reL1, imL1⟩ : Complexification (Lp ℝ 1 phaseLaw))

end TauCeti.Complexification
