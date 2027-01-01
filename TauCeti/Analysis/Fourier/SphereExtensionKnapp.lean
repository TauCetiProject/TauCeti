/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Projection.NormalDilation
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The Knapp example for Fourier extension from the sphere

The Fourier extension `sphereFourierExtension g` of a function `g` on the unit sphere of a
finite-dimensional real inner product space `E` is the integral of `g` against
`exp (2 π i ⟪x, ω⟫)` with respect to the surface measure.

In dimension `d ≥ 2`, an estimate from `L²` of the sphere to `L^q(E)` for every square-integrable
function can hold only if `q ≥ 2 (d + 1) / (d - 1)`. The proof is the Knapp example: the indicator
of a spherical cap of radius `δ` has a Fourier extension bounded from below on an elongated tube.

## Main definitions

* `TauCeti.sphereFourierExtension`: the Fourier extension operator of the unit sphere.

## Main results

* `TauCeti.sphereFourierExtension_def`: the integral formula for the Fourier extension.
* `TauCeti.sphere_extension_exponent_necessary`: the necessary range of exponents.

## References

* C. Muscalu, W. Schlag, *Classical and Multilinear Harmonic Analysis*, Vol. I, 2013, Lemma 11.5.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, 1993, Chapter IX, Section 2.1.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Fourier extension `∫ ω, exp (2 π i ⟪x, ω⟫) * g ω dσ(ω)` of a function on the unit sphere,
where `σ` is the surface measure induced by Lebesgue measure. -/
def sphereFourierExtension (g : sphere (0 : E) 1 → ℂ) (x : E) : ℂ :=
  ∫ ω : sphere (0 : E) 1,
    Complex.exp ((2 * Real.pi * ⟪x, (ω : E)⟫_ℝ : ℝ) * Complex.I) * g ω
      ∂(volume : Measure E).toSphere

/-- The integral formula defining the Fourier extension from the sphere. -/
theorem sphereFourierExtension_def (g : sphere (0 : E) 1 → ℂ) (x : E) :
    sphereFourierExtension g x =
      ∫ ω : sphere (0 : E) 1,
        Complex.exp ((2 * Real.pi * ⟪x, (ω : E)⟫_ℝ : ℝ) * Complex.I) * g ω
          ∂(volume : Measure E).toSphere := (rfl)

end

/-! ### The spherical cap -/

private def knappCap (e : E) (δ : ℝ) : Set (sphere (0 : E) 1) :=
  {ω | ‖(ω : E) - e‖ < δ}

private theorem knapp_center_ball {e z : E} (he : ‖e‖ = 1)
    (hz : z ∈ ball ((1 / 2 : ℝ) • e) (1 / 8)) :
    3 / 8 < ⟪e, z⟫_ℝ ∧ ‖z - ⟪e, z⟫_ℝ • e‖ < 1 / 8 := by
  have hdist : ‖z - (1 / 2 : ℝ) • e‖ < 1 / 8 := mem_ball_iff_norm.1 hz
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [he]
  have hinner : ⟪e, z - (1 / 2 : ℝ) • e⟫_ℝ = ⟪e, z⟫_ℝ - 1 / 2 := by
    rw [inner_sub_right, real_inner_smul_right, hee, mul_one]
  constructor
  · have h := norm_inner_le_of_norm_le_one (𝕜 := ℝ) he.le (z - (1 / 2 : ℝ) • e)
    rw [Real.norm_eq_abs, hinner] at h
    linarith [(abs_lt.1 (h.trans_lt hdist)).1]
  · have h := norm_sub_inner_smul_le (z - (1 / 2 : ℝ) • e) he.le
    have hc : ⟪z - (1 / 2 : ℝ) • e, e⟫_ℝ = ⟪e, z - (1 / 2 : ℝ) • e⟫_ℝ :=
      real_inner_comm _ _
    rw [hc, hinner] at h
    have heq : z - ⟪e, z⟫_ℝ • e =
        (z - (1 / 2 : ℝ) • e) - (⟪e, z⟫_ℝ - 1 / 2) • e := by
      module
    rw [heq]
    exact h.trans_lt hdist

private theorem knapp_image_bounds {e z : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : z ∈ ball ((1 / 2 : ℝ) • e) (1 / 8)) :
    ⟪e, z⟫_ℝ ≤ ‖(ℝ ∙ e)ᗮ.normalDilation δ z‖ ∧
      ‖(ℝ ∙ e)ᗮ.normalDilation δ z‖ < 5 / 8 := by
  set y := (ℝ ∙ e)ᗮ.normalDilation δ z
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [he]
  have hiy : ⟪e, y⟫_ℝ = ⟪e, z⟫_ℝ := by
    have h0 : ⟪e, z - ⟪e, z⟫_ℝ • e⟫_ℝ = 0 := inner_sub_inner_smul_self_eq_zero he z
    simp only [y, Submodule.normalDilation_orthogonal_span_singleton_apply he,
      inner_add_right, real_inner_smul_right, hee, h0, mul_one, mul_zero, add_zero]
  constructor
  · have h := real_inner_le_norm e y
    rwa [he, one_mul, hiy] at h
  · have hsq : ‖y‖ ^ 2 = ⟪e, z⟫_ℝ ^ 2 + δ ^ 2 * ‖z - ⟪e, z⟫_ℝ • e‖ ^ 2 := by
      simpa [y] using
        Submodule.norm_normalDilation_orthogonal_span_singleton_apply_add_smul_sq he δ 0 z
    have hzsq : ⟪e, z⟫_ℝ ^ 2 + ‖z - ⟪e, z⟫_ℝ • e‖ ^ 2 = ‖z‖ ^ 2 := by
      have h := norm_sub_inner_smul_sq (𝕜 := ℝ) he z
      rw [Real.norm_eq_abs, sq_abs] at h
      linarith
    have hdist : ‖z - (1 / 2 : ℝ) • e‖ < 1 / 8 := mem_ball_iff_norm.1 hz
    have hz5 : ‖z‖ < 5 / 8 := by
      have h := norm_add_le (z - (1 / 2 : ℝ) • e) ((1 / 2 : ℝ) • e)
      rw [sub_add_cancel, norm_smul, he] at h
      norm_num at h
      linarith
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith
    have hmul : δ ^ 2 * ‖z - ⟪e, z⟫_ℝ • e‖ ^ 2 ≤ 1 * ‖z - ⟪e, z⟫_ℝ • e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hδsq (sq_nonneg _)
    nlinarith [norm_nonneg y, norm_nonneg z]

private theorem knapp_angle {e z : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : z ∈ ball ((1 / 2 : ℝ) • e) (1 / 8)) :
    ‖‖(ℝ ∙ e)ᗮ.normalDilation δ z‖⁻¹ • (ℝ ∙ e)ᗮ.normalDilation δ z - e‖ < δ := by
  obtain ⟨hu, hv⟩ := knapp_center_ball he hz
  obtain ⟨hlow, -⟩ := knapp_image_bounds he hδ hδ1 hz
  set y := (ℝ ∙ e)ᗮ.normalDilation δ z
  set u := ⟪e, z⟫_ℝ
  have hypos : 0 < ‖y‖ := by linarith
  have hy : y - u • e = δ • (z - u • e) := by
    simp only [y, u, Submodule.normalDilation_orthogonal_span_singleton_apply he,
      add_sub_cancel_left]
  have hdiff : ‖y - u • e‖ = δ * ‖z - u • e‖ := by rw [hy, norm_smul, Real.norm_of_nonneg hδ.le]
  have hue : ‖u • e‖ = u := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
  have hrev : |‖y‖ - u| ≤ ‖y - u • e‖ := by
    simpa only [hue] using abs_norm_sub_norm_le y (u • e)
  have htri : ‖y - ‖y‖ • e‖ ≤ 2 * (δ * ‖z - u • e‖) := by
    calc ‖y - ‖y‖ • e‖ = ‖(y - u • e) + (u - ‖y‖) • e‖ := by congr 1; module
      _ ≤ ‖y - u • e‖ + ‖(u - ‖y‖) • e‖ := norm_add_le _ _
      _ = ‖y - u • e‖ + |‖y‖ - u| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ 2 * (δ * ‖z - u • e‖) := by linarith
  have heq : ‖y‖⁻¹ • y - e = ‖y‖⁻¹ • (y - ‖y‖ • e) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hypos.ne', one_smul]
  rw [heq, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hypos]
  have h1 : δ * ‖z - u • e‖ < δ * (1 / 8) := mul_lt_mul_of_pos_left hv hδ
  have h2 : δ * (3 / 8) < δ * ‖y‖ := mul_lt_mul_of_pos_left (by linarith) hδ
  linarith

private theorem knapp_image_subset_cone {e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (ℝ ∙ e)ᗮ.normalDilation δ '' ball ((1 / 2 : ℝ) • e) (1 / 8) ⊆
      Ioo (0 : ℝ) 1 • ((↑) '' knappCap e δ : Set E) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hu, -⟩ := knapp_center_ball he hz
  obtain ⟨hlow, hupp⟩ := knapp_image_bounds he hδ hδ1 hz
  set y := (ℝ ∙ e)ᗮ.normalDilation δ z
  have hypos : 0 < ‖y‖ := by linarith
  have hω : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hypos.ne']
  refine ⟨‖y‖, ⟨hypos, by linarith⟩, ‖y‖⁻¹ • y, ⟨⟨‖y‖⁻¹ • y, hω⟩,
    knapp_angle he hδ hδ1 hz, rfl⟩, ?_⟩
  exact smul_inv_smul₀ hypos.ne' y

section Measures
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem measurableSet_knappCap (e : E) (δ : ℝ) : MeasurableSet (knappCap e δ) :=
  (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet

private theorem volume_image_normalDilation {e : E} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (s : Set E) :
    volume ((ℝ ∙ e)ᗮ.normalDilation δ '' s) =
      ENNReal.ofReal (δ ^ (Module.finrank ℝ E - 1)) * volume s := by
  have hdet := Submodule.det_normalDilation_orthogonal_span_singleton
    (ne_zero_of_norm_ne_zero (he.symm ▸ one_ne_zero)) δ
  have h := Measure.addHaar_image_linearMap (volume : Measure E)
    ((ℝ ∙ e)ᗮ.normalDilation δ : E →ₗ[ℝ] E) s
  rw [hdet, abs_of_pos (by positivity)] at h
  exact h

private theorem le_toSphere_knappCap {e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / 8 : ℝ) ^ Module.finrank ℝ E * δ ^ (Module.finrank ℝ E - 1) *
        (volume (ball (0 : E) 1)).toReal ≤
      ((volume : Measure E).toSphere (knappCap e δ)).toReal := by
  have hd : (1 : ℝ≥0∞) ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
    have : Nontrivial E := ⟨⟨e, 0, ne_zero_of_norm_ne_zero (he.symm ▸ one_ne_zero)⟩⟩
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hvol : volume ((ℝ ∙ e)ᗮ.normalDilation δ '' ball ((1 / 2 : ℝ) • e) (1 / 8)) =
      ENNReal.ofReal ((1 / 8 : ℝ) ^ Module.finrank ℝ E * δ ^ (Module.finrank ℝ E - 1) *
        (volume (ball (0 : E) 1)).toReal) := by
    rw [volume_image_normalDilation he hδ, Measure.addHaar_ball_of_pos _ _ (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    ring
  have hle : volume ((ℝ ∙ e)ᗮ.normalDilation δ '' ball ((1 / 2 : ℝ) • e) (1 / 8)) ≤
      (volume : Measure E).toSphere (knappCap e δ) := by
    rw [Measure.toSphere_apply' _ (measurableSet_knappCap e δ)]
    refine (measure_mono (knapp_image_subset_cone he hδ hδ1)).trans ?_
    exact le_mul_of_one_le_left (by positivity) hd
  rw [hvol] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle

/-! ### The tube and the phase -/

private def knappTube (e : E) (δ : ℝ) : Set E :=
  ((1 / 16 : ℝ) / δ ^ 2) • ((ℝ ∙ e)ᗮ.normalDilation δ '' ball (0 : E) 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isOpen_knappTube (e : E) {δ : ℝ} (hδ : 0 < δ) : IsOpen (knappTube e δ) := by
  have hD : IsOpen ((ℝ ∙ e)ᗮ.normalDilation δ '' ball (0 : E) 1) := by
    have h := ((ℝ ∙ e)ᗮ.normalDilationEquiv hδ.ne').toHomeomorph.isOpenMap
      (ball (0 : E) 1) isOpen_ball
    have hf : ⇑((ℝ ∙ e)ᗮ.normalDilationEquiv hδ.ne').toHomeomorph =
        ⇑((ℝ ∙ e)ᗮ.normalDilation δ) :=
      funext fun x ↦ (ℝ ∙ e)ᗮ.normalDilationEquiv_apply hδ.ne' x
    rwa [hf] at h
  exact (isOpenMap_smul₀ (by positivity : (1 / 16 : ℝ) / δ ^ 2 ≠ 0)) _ hD

private theorem volume_knappTube {e : E} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    volume (knappTube e δ) =
      ENNReal.ofReal (((1 / 16 : ℝ) / δ ^ 2) ^ Module.finrank ℝ E *
        δ ^ (Module.finrank ℝ E - 1) * (volume (ball (0 : E) 1)).toReal) := by
  rw [knappTube, Measure.addHaar_smul_of_nonneg _ (by positivity),
    volume_image_normalDilation he hδ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem knapp_phase_decompose {e : E} (he : ‖e‖ = 1) (c δ : ℝ) (z w : E) :
    ⟪c • (ℝ ∙ e)ᗮ.normalDilation δ z, w - e⟫_ℝ =
      (c * ⟪e, z⟫_ℝ) * (⟪e, w⟫_ℝ - 1) +
        (c * δ) * ⟪z - ⟪e, z⟫_ℝ • e, w - ⟪e, w⟫_ℝ • e⟫_ℝ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [he]
  have hve : ⟪z - ⟪e, z⟫_ℝ • e, e⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_sub_inner_smul_self_eq_zero he z
  rw [Submodule.normalDilation_orthogonal_span_singleton_apply he]
  simp only [real_inner_smul_left, inner_add_left, inner_sub_right, real_inner_smul_right,
    hee, hve]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem knapp_cap_components {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) {δ : ℝ}
    (hωδ : ‖w - e‖ < δ) :
    |⟪e, w⟫_ℝ - 1| ≤ δ ^ 2 / 2 ∧ ‖w - ⟪e, w⟫_ℝ • e‖ ≤ δ := by
  have hω1 : ‖w‖ = 1 := hw
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [he]
  have hp : |⟪e, w⟫_ℝ - 1| ≤ δ ^ 2 / 2 := by
    have hphase : 1 - ⟪e, w⟫_ℝ = ‖w - e‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real, hω1, he, real_inner_comm w e]
      ring
    have hsq : ‖w - e‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (w - e)]
    rw [abs_sub_comm, hphase, abs_of_nonneg (by positivity)]
    linarith
  have hperp : ‖w - ⟪e, w⟫_ℝ • e‖ ≤ δ := by
    have heq : (w - e) - ⟪w - e, e⟫_ℝ • e = w - ⟪e, w⟫_ℝ • e := by
      have hc' : ⟪w - e, e⟫_ℝ = ⟪e, w - e⟫_ℝ := real_inner_comm _ _
      rw [hc', inner_sub_right, hee]
      module
    rw [← heq]
    exact (norm_sub_inner_smul_le (w - e) he.le).trans hωδ.le
  exact ⟨hp, hperp⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem knapp_phase {e z : E} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hz : z ∈ ball (0 : E) 1) {ω : sphere (0 : E) 1} (hω : ω ∈ knappCap e δ) :
    |2 * Real.pi *
      ⟪((1 / 16 : ℝ) / δ ^ 2) • (ℝ ∙ e)ᗮ.normalDilation δ z, (ω : E) - e⟫_ℝ| < 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hω1 : ‖(ω : E)‖ = 1 := by simp
  have hωδ : ‖(ω : E) - e‖ < δ := hω
  set w : E := (ω : E)
  set u := ⟪e, z⟫_ℝ
  set v := z - u • e
  set c : ℝ := (1 / 16 : ℝ) / δ ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hu : |u| ≤ 1 := by
    have h := norm_inner_le_of_norm_le_one (𝕜 := ℝ) he.le z
    rw [Real.norm_eq_abs] at h
    exact h.trans hz1.le
  have hv : ‖v‖ ≤ 1 := by
    have h := norm_sub_inner_smul_le z he.le
    have hc' : ⟪z, e⟫_ℝ = ⟪e, z⟫_ℝ := real_inner_comm _ _
    rw [hc'] at h
    exact h.trans hz1.le
  obtain ⟨hp, hperp⟩ := knapp_cap_components he (w := w) hω1 hωδ
  have hdecomp := knapp_phase_decompose he c δ z w
  have h1 : |(c * u) * (⟪e, w⟫_ℝ - 1)| ≤ c * (δ ^ 2 / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hc]
    calc c * |u| * |⟪e, w⟫_ℝ - 1| ≤ c * 1 * (δ ^ 2 / 2) := by gcongr
      _ = c * (δ ^ 2 / 2) := by ring
  have h2 : |(c * δ) * ⟪v, w - ⟪e, w⟫_ℝ • e⟫_ℝ| ≤ (c * δ) * δ := by
    rw [abs_mul, abs_of_pos (mul_pos hc hδ)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hc hδ).le
    calc |⟪v, w - ⟪e, w⟫_ℝ • e⟫_ℝ| ≤ ‖v‖ * ‖w - ⟪e, w⟫_ℝ • e‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul _
  have hsum : c * (δ ^ 2 / 2) + (c * δ) * δ = 3 / 32 := by
    dsimp [c]
    field_simp
    ring
  have hbound : |⟪c • (ℝ ∙ e)ᗮ.normalDilation δ z, w - e⟫_ℝ| ≤ 3 / 32 := by
    rw [hdecomp, ← hsum]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  calc 2 * Real.pi * |⟪c • (ℝ ∙ e)ᗮ.normalDilation δ z, w - e⟫_ℝ|
      ≤ 2 * Real.pi * (3 / 32) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ < 1 := by linarith [Real.pi_lt_four]

private theorem measure_div_two_le_norm_sphereFourierExtension
    {S : Set (sphere (0 : E) 1)} (hS : MeasurableSet S) {e x : E}
    (hphase : ∀ ω ∈ S, |2 * Real.pi * ⟪x, (ω : E) - e⟫_ℝ| ≤ 1) :
    ((volume : Measure E).toSphere S).toReal / 2 ≤
      ‖sphereFourierExtension (S.indicator fun _ ↦ (1 : ℂ)) x‖ := by
  set σ := (volume : Measure E).toSphere
  have hfin : σ S ≠ ∞ := measure_ne_top _ _
  have hint : (fun ω : sphere (0 : E) 1 ↦
      Complex.exp ((2 * Real.pi * ⟪x, (ω : E)⟫_ℝ : ℝ) * Complex.I) *
        S.indicator (fun _ ↦ (1 : ℂ)) ω) =
      S.indicator fun ω : sphere (0 : E) 1 ↦
        Complex.exp ((2 * Real.pi * ⟪x, (ω : E)⟫_ℝ : ℝ) * Complex.I) := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [sphereFourierExtension_def, hint, integral_indicator hS]
  set u : ℂ := Complex.exp (((-(2 * Real.pi * ⟪x, e⟫_ℝ) : ℝ) : ℂ) * Complex.I)
  set F := fun ω : sphere (0 : E) 1 ↦
    Complex.exp ((2 * Real.pi * ⟪x, (ω : E)⟫_ℝ : ℝ) * Complex.I)
  have hG : IntegrableOn F S σ :=
    IntegrableOn.of_bound hfin.lt_top (by dsimp [F]; fun_prop) 1
      (ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hcos : IntegrableOn
      (fun ω : sphere (0 : E) 1 ↦ Real.cos (2 * Real.pi * ⟪x, (ω : E) - e⟫_ℝ)) S σ :=
    IntegrableOn.of_bound hfin.lt_top (by fun_prop) 1
      (ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one _)
  have hre : ∀ ω : sphere (0 : E) 1,
      (u * F ω).re = Real.cos (2 * Real.pi * ⟪x, (ω : E) - e⟫_ℝ) := by
    intro ω
    dsimp only [u, F]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re,
      inner_sub_right]
    ring_nf
  have hcos_ge : ∀ ω ∈ S, (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ⟪x, (ω : E) - e⟫_ℝ) := by
    intro ω hω
    have h := sq_le_sq' (abs_le.1 (hphase ω hω)).1 (abs_le.1 (hphase ω hω)).2
    linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ⟪x, (ω : E) - e⟫_ℝ)]
  calc (σ S).toReal / 2 = σ.real S • (1 / 2 : ℝ) := by
        rw [measureReal_def, smul_eq_mul]
        ring
    _ ≤ ∫ ω in S, Real.cos (2 * Real.pi * ⟪x, (ω : E) - e⟫_ℝ) ∂σ :=
        setIntegral_ge_of_const_le hS hfin hcos_ge hcos
    _ = (u * ∫ ω in S, F ω ∂σ).re := by
        rw [← integral_const_mul, ← RCLike.re_to_complex, ← integral_re (hG.const_mul u)]
        simp_rw [RCLike.re_to_complex, hre]
    _ ≤ ‖u * ∫ ω in S, F ω ∂σ‖ := Complex.re_le_norm _
    _ = ‖∫ ω in S, F ω ∂σ‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### The Lp estimates -/

private theorem knapp_eLpNorm_le {q : ℝ} (hq : 0 < q) {C : ℝ≥0}
    (h : ∀ g : sphere (0 : E) 1 → ℂ,
      MemLp g 2 (volume : Measure E).toSphere →
      eLpNorm (sphereFourierExtension g) (ENNReal.ofReal q) volume ≤
        C * eLpNorm g 2 (volume : Measure E).toSphere)
    {e : E} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ((volume : Measure E).toSphere (knappCap e δ)).toReal / 2 *
        ((((1 / 16 : ℝ) / δ ^ 2) ^ Module.finrank ℝ E *
          δ ^ (Module.finrank ℝ E - 1) * (volume (ball (0 : E) 1)).toReal) ^ (1 / q)) ≤
      C * ((volume : Measure E).toSphere (knappCap e δ)).toReal ^ (1 / 2 : ℝ) := by
  set S := knappCap e δ
  set σ := (volume : Measure E).toSphere
  set Q := knappTube e δ
  set m := (σ S).toReal
  set T := ((1 / 16 : ℝ) / δ ^ 2) ^ Module.finrank ℝ E *
    δ ^ (Module.finrank ℝ E - 1) * (volume (ball (0 : E) 1)).toReal
  have hS : MeasurableSet S := measurableSet_knappCap e δ
  have hT : 0 < T := by
    have : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
    dsimp [T]
    positivity
  have hQ : volume Q = ENNReal.ofReal T := volume_knappTube he hδ
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hmem : MemLp (S.indicator fun _ ↦ (1 : ℂ)) 2 σ :=
    memLp_indicator_const 2 hS.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))
  have hnorm : eLpNorm (S.indicator fun _ ↦ (1 : ℂ)) 2 σ =
      ENNReal.ofReal (m ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet (by norm_num) (by norm_num), eNorm_one,
      one_mul, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    norm_num
  have hlower : ENNReal.ofReal (m / 2) * volume Q ^ (1 / (ENNReal.ofReal q).toReal) ≤
      eLpNorm (sphereFourierExtension (S.indicator fun _ ↦ (1 : ℂ)))
        (ENNReal.ofReal q) volume := by
    refine mul_rpow_le_eLpNorm_of_ae_le hq0 (isOpen_knappTube e hδ).measurableSet
      (by rw [hQ]; exact (ENNReal.ofReal_pos.2 hT).ne') (ae_of_all _ fun x hx ↦ ?_)
    rw [← ofReal_norm]
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
    exact ENNReal.ofReal_le_ofReal (measure_div_two_le_norm_sphereFourierExtension hS
      fun ω hω ↦ (knapp_phase he hδ hz hω).le)
  have hall := hlower.trans (h _ hmem)
  rw [hnorm, hQ, ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hall
  have hrhs : (C : ℝ≥0∞) * ENNReal.ofReal (m ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (C * m ^ (1 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hrhs] at hall
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hall

private theorem knapp_tube_rpow {d : ℕ} {δ q V : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ)
    (hV : 0 < V) :
    (((1 / 16 : ℝ) / δ ^ 2) ^ d * δ ^ (d - 1) * V) ^ (1 / q) =
      ((1 / 16 : ℝ) ^ d * V) ^ (1 / q) * δ ^ (-(((d : ℝ) + 1) / q)) := by
  set B := (1 / 16 : ℝ) ^ d * V
  have hD : δ ^ (d - 1) = δ ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
  have htube : ((1 / 16 : ℝ) / δ ^ 2) ^ d * δ ^ (d - 1) * V =
      B * δ ^ (-((d : ℝ) + 1)) := by
    have hden : (δ ^ 2) ^ d = δ ^ (2 * (d : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      push_cast
      ring_nf
    rw [div_pow, hden, hD, div_eq_mul_inv ((1 / 16 : ℝ) ^ d), ← Real.rpow_neg hδ.le]
    have hexp : δ ^ (-(2 * (d : ℝ))) * δ ^ ((d : ℝ) - 1) = δ ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    dsimp [B]
    rw [← hexp]
    ring
  rw [htube, Real.mul_rpow (by dsimp [B]; positivity : 0 ≤ B) (by positivity),
    ← Real.rpow_mul hδ.le]
  congr 2
  ring

private theorem knapp_combine {d : ℕ} (hd : 1 ≤ d) {δ q V m C : ℝ}
    (hδ : 0 < δ) (hV : 0 < V) (hm : (1 / 8 : ℝ) ^ d * δ ^ (d - 1) * V ≤ m)
    (hineq : m / 2 * ((((1 / 16 : ℝ) / δ ^ 2) ^ d * δ ^ (d - 1) * V) ^ (1 / q)) ≤
      C * m ^ (1 / 2 : ℝ)) :
    δ ^ (((d : ℝ) - 1) / 2 - ((d : ℝ) + 1) / q) ≤
      C / ((1 / 2) * ((1 / 8 : ℝ) ^ d * V) ^ (1 / 2 : ℝ) *
        ((1 / 16 : ℝ) ^ d * V) ^ (1 / q)) := by
  set A := (1 / 8 : ℝ) ^ d * V
  set B := (1 / 16 : ℝ) ^ d * V
  have hA : 0 < A := by positivity
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hs : 0 < m ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hm0 _
  have hms : m ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) = m := by rw [← Real.rpow_add hm0]; norm_num
  have hD : δ ^ (d - 1) = δ ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
  have hlow : A ^ (1 / 2 : ℝ) * δ ^ (((d : ℝ) - 1) / 2) ≤ m ^ (1 / 2 : ℝ) := by
    have hm' : A * δ ^ ((d : ℝ) - 1) ≤ m := by
      rw [← hD]
      convert hm using 1
      dsimp [A]
      ring
    have h := Real.rpow_le_rpow (by positivity) hm' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hδ.le,
      show ((d : ℝ) - 1) * (1 / 2) = ((d : ℝ) - 1) / 2 by ring] at h
  have htube' := knapp_tube_rpow (q := q) hd hδ hV
  have hcancel : m ^ (1 / 2 : ℝ) / 2 *
      (((1 / 16 : ℝ) / δ ^ 2) ^ d * δ ^ (d - 1) * V) ^ (1 / q) ≤ C := by
    refine le_of_mul_le_mul_right ?_ hs
    calc m ^ (1 / 2 : ℝ) / 2 *
          (((1 / 16 : ℝ) / δ ^ 2) ^ d * δ ^ (d - 1) * V) ^ (1 / q) * m ^ (1 / 2 : ℝ)
        = (m ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ)) / 2 *
          (((1 / 16 : ℝ) / δ ^ 2) ^ d * δ ^ (d - 1) * V) ^ (1 / q) := by ring
      _ ≤ C * m ^ (1 / 2 : ℝ) := by rw [hms]; exact hineq
  rw [htube'] at hcancel
  rw [le_div_iff₀ (by positivity)]
  calc δ ^ (((d : ℝ) - 1) / 2 - ((d : ℝ) + 1) / q) *
        ((1 / 2) * A ^ (1 / 2 : ℝ) * B ^ (1 / q))
      = (A ^ (1 / 2 : ℝ) * δ ^ (((d : ℝ) - 1) / 2)) / 2 *
          (B ^ (1 / q) * δ ^ (-(((d : ℝ) + 1) / q))) := by
        rw [sub_eq_add_neg, Real.rpow_add hδ]
        ring
    _ ≤ m ^ (1 / 2 : ℝ) / 2 * (B ^ (1 / q) * δ ^ (-(((d : ℝ) + 1) / q))) := by gcongr
    _ ≤ C := hcancel

/-- **The Knapp example for the sphere.** In dimension `d ≥ 2`, if the Fourier extension from the
unit sphere maps `L²` of the sphere boundedly into `L^q(E)`, for some `q > 0`, then
`q ≥ 2 (d + 1) / (d - 1)`. -/
theorem sphere_extension_exponent_necessary (hd : 2 ≤ Module.finrank ℝ E)
    {q : ℝ} (hq : 0 < q) {C : ℝ≥0}
    (h : ∀ g : sphere (0 : E) 1 → ℂ,
      MemLp g 2 (volume : Measure E).toSphere →
      eLpNorm (sphereFourierExtension g) (ENNReal.ofReal q) volume ≤
        C * eLpNorm g 2 (volume : Measure E).toSphere) :
    2 * ((Module.finrank ℝ E : ℝ) + 1) / ((Module.finrank ℝ E : ℝ) - 1) ≤ q := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  have hV : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hγ : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2 - ((Module.finrank ℝ E : ℝ) + 1) / q :=
    Real.nonneg_of_forall_rpow_le fun δ hδ hδ1 ↦
      knapp_combine (by omega) hδ hV (le_toSphere_knappCap he hδ hδ1)
        (knapp_eLpNorm_le hq h he hδ)
  have hd' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have h1 : ((Module.finrank ℝ E : ℝ) + 1) / q ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2 := by linarith
  rw [div_le_div_iff₀ hq (by norm_num)] at h1
  rw [div_le_iff₀ (by linarith)]
  linarith

end Measures

end TauCeti
