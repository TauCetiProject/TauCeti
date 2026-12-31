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
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import TauCeti.Probability.Distributions.Steinhaus.Projection
import TauCeti.Probability.RandomSums.CoefficientLaw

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

/-- The real coordinate `ζ ↦ Re ζ` as an element of `L¹(ν; ℝ)`. -/
private def reL1 : Lp ℝ 1 phaseLaw :=
  (Measure.isUnitLaw_phaseLaw.memLp_id 1).re.toLp

/-- The imaginary coordinate `ζ ↦ Im ζ` as an element of `L¹(ν; ℝ)`. -/
private def imL1 : Lp ℝ 1 phaseLaw :=
  (Measure.isUnitLaw_phaseLaw.memLp_id 1).im.toLp

/-- The combination of the coordinates with coefficient `a` is the real part of multiplication by
`conj a`. -/
private theorem coeFn_re_smul_add_im_smul (a : ℂ) :
    ⇑(a.re • reL1 + a.im • imL1) =ᵐ[phaseLaw] fun c ↦ (conj a * c).re := by
  rw [reL1, imL1, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  exact (((Measure.isUnitLaw_phaseLaw.memLp_id 1).re.const_smul a.re).add
    ((Measure.isUnitLaw_phaseLaw.memLp_id 1).im.const_smul a.im)).coeFn_toLp.mono fun c hc ↦ by
      simpa [Pi.add_apply, Pi.smul_apply, Complex.mul_re] using hc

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
  · -- an upper bound of the unit combinations bounds `‖ζ‖ = 1` almost everywhere, since scalar
    -- tests detect a.e. norm bounds
    have hb (β : ℂ) (hβ : ‖β‖ ≤ 1) : ∀ᵐ c ∂phaseLaw, (conj β * c).re ≤ v c := by
      filter_upwards [coeFn_re_smul_add_im_smul β,
        (Lp.coeFn_le _ _).2 (hv ⟨β, mem_closedBall_zero_iff.2 hβ, rfl⟩)] with c h1 h2
      exact h1 ▸ h2
    have hn : ∀ᵐ c ∂phaseLaw, ‖c‖ ≤ v c :=
      aestronglyMeasurable_id.ae_norm_le_of_forall_ae_abs_re_le (𝕜 := ℂ) fun l hl ↦ by
        have hl1 : ‖conj (l 1)‖ ≤ 1 := by
          simpa using (l.le_opNorm 1).trans (by simpa using hl)
        filter_upwards [hb _ hl1, hb (-conj (l 1)) (by rwa [norm_neg])] with c h1 h2
        have hlc : l c = l 1 * c := by simpa [mul_comm] using l.map_smul c 1
        simp only [Complex.conj_conj, map_neg, neg_mul, Complex.neg_re] at h1 h2
        rw [id, hlc, RCLike.re_to_complex, abs_le]
        constructor <;> linarith
    rw [← Lp.coeFn_le]
    filter_upwards [hn, Lp.coeFn_const (p := 1) (μ := phaseLaw) (1 : ℝ),
      ae_norm_eq_one_phaseLaw] with c h1 h2 h3
    rw [h2, Function.const_apply, ← h3]
    exact h1

/-- **Sharpness of `π / 2`.** In the complexification of the real `L¹` space of the uniform phase
law, there exists an element with Taylor norm `2 / π` whose lattice `ℓ²` sum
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
