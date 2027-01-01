/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Fourier.Extension

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Projection.NormalDilation
import TauCeti.Analysis.InnerProductSpace.Projection.NormalDilation.Measure
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The Knapp example for Fourier extension from the sphere

The Fourier extension from the unit sphere of a finite-dimensional real inner product space `E` is
`VectorFourier.fourierIntegral 𝐞 μ (-innerₗ E)`, where `μ` is the surface measure of the sphere
pushed forward to `E`.

In dimension `d ≥ 2`, an estimate from `L²` of the sphere to `L^q(E)` for every square-integrable
function can hold only if `q ≥ 2 (d + 1) / (d - 1)`. The proof is the Knapp example: the indicator
of a spherical cap of radius `δ` has a Fourier extension bounded from below on an elongated tube.

## Main results

* `TauCeti.ofReal_two_mul_finrank_add_one_div_le_of_eLpNorm_fourierIntegral_le`: the necessary
  range of exponents.

## References

* C. Muscalu, W. Schlag, *Classical and Multilinear Harmonic Analysis*, Vol. I, 2013, Lemma 11.5.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, 1993, Chapter IX, Section 2.1.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal NNReal Pointwise FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The spherical cap -/

private def knappCap (e : E) (δ : ℝ) : Set (sphere (0 : E) 1) :=
  {ω | ‖(ω : E) - e‖ < δ}

omit [InnerProductSpace ℝ E] in
private theorem mem_knappCap {e : E} {δ : ℝ} {ω : sphere (0 : E) 1} :
    ω ∈ knappCap e δ ↔ ‖(ω : E) - e‖ < δ := by
  rw [knappCap, Set.mem_ofPred_eq]

private theorem knapp_center_ball {e z : E} (he : ‖e‖ = 1)
    (hz : z ∈ ball ((1 / 2 : ℝ) • e) (1 / 8)) :
    3 / 8 < ⟪e, z⟫_ℝ ∧ ‖z - ⟪e, z⟫_ℝ • e‖ < 1 / 8 := by
  have hz' : (ℝ ∙ e)ᗮ.normalDilation 1 z ∈ ball (-((-1 / 2 : ℝ) • e)) (1 / 8) := by
    have hc : -((-1 / 2 : ℝ) • e) = (1 / 2 : ℝ) • e := by
      rw [← neg_smul]
      norm_num
    rw [Submodule.normalDilation_one, ContinuousLinearMap.id_apply, hc]
    exact hz
  obtain ⟨h₁, h₂⟩ :=
    Submodule.abs_inner_add_lt_of_normalDilation_orthogonal_span_singleton_apply_mem_ball he hz'
  exact ⟨by linarith [(abs_lt.1 h₁).1], by simpa using h₂⟩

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
  · have hdist : ‖z - (1 / 2 : ℝ) • e‖ < 1 / 8 := mem_ball_iff_norm.1 hz
    have hz5 : ‖z‖ < 5 / 8 := by
      have h := norm_add_le (z - (1 / 2 : ℝ) • e) ((1 / 2 : ℝ) • e)
      rw [sub_add_cancel, norm_smul, he] at h
      norm_num at h
      linarith
    exact ((ℝ ∙ e)ᗮ.norm_normalDilation_apply_le δ z).trans_lt
      (by rwa [max_eq_left (by rwa [abs_of_pos hδ]), one_mul])

private theorem knapp_angle {e z : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hz : z ∈ ball ((1 / 2 : ℝ) • e) (1 / 8)) :
    ‖‖(ℝ ∙ e)ᗮ.normalDilation δ z‖⁻¹ • (ℝ ∙ e)ᗮ.normalDilation δ z - e‖ < δ := by
  obtain ⟨hu, hv⟩ := knapp_center_ball he hz
  set y := (ℝ ∙ e)ᗮ.normalDilation δ z with hy_def
  set u := ⟪e, z⟫_ℝ with hu_def
  have hu0 : 0 < u := by linarith only [hu]
  have hy0 : y ≠ 0 := by
    intro hy0
    have hz0 := (ℝ ∙ e)ᗮ.normalDilation_inv_normalDilation hδ.ne' z
    rw [← hy_def, hy0, map_zero] at hz0
    exact hu0.ne' (by rw [hu_def, ← hz0, inner_zero_right])
  have hy : y - u • e = δ • (z - u • e) := by
    simp only [y, u, Submodule.normalDilation_orthogonal_span_singleton_apply he,
      add_sub_cancel_left]
  have hdiff : ‖y - u • e‖ = δ * ‖z - u • e‖ := by rw [hy, norm_smul, Real.norm_of_nonneg hδ.le]
  have hue : ‖u • e‖ = u := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hu0.le]
  let e₀ : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  have hdir := norm_mul_dist_sphereDirection_le e₀ y (u • (e₀ : E))
  rw [sphereDirection_smul_of_pos e₀ hu0 e₀, Subtype.dist_eq, dist_eq_norm,
    coe_sphereDirection_of_ne_zero e₀ hy0, NormedSpace.normalize] at hdir
  dsimp only [e₀] at hdir
  rw [hue, hdiff] at hdir
  have huv : 2 * ‖z - u • e‖ < u := by linarith only [hu, hv]
  have hlt : 2 * (δ * ‖z - u • e‖) < u * δ := by
    calc
      2 * (δ * ‖z - u • e‖) = (2 * ‖z - u • e‖) * δ := by ring
      _ < u * δ := mul_lt_mul_of_pos_right huv hδ
  exact lt_of_not_ge fun h =>
    (hdir.trans_lt hlt).not_ge (mul_le_mul_of_nonneg_left h hu0.le)

private theorem knapp_image_subset_cone {e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (ℝ ∙ e)ᗮ.normalDilation δ '' ball ((1 / 2 : ℝ) • e) (1 / 8) ⊆
      Ioo (0 : ℝ) 1 • ((↑) '' knappCap e δ : Set E) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hu, -⟩ := knapp_center_ball he hz
  obtain ⟨hlow, hupp⟩ := knapp_image_bounds he hδ hδ1 hz
  set y := (ℝ ∙ e)ᗮ.normalDilation δ z
  have hypos : 0 < ‖y‖ := by linarith
  let e₀ : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  refine Set.mem_smul.2 ⟨‖y‖, ⟨hypos, by linarith only [hupp]⟩, (sphereDirection e₀ y : E),
    ⟨sphereDirection e₀ y, mem_knappCap.2 ?_, rfl⟩, norm_smul_sphereDirection e₀ y⟩
  rw [coe_sphereDirection_of_ne_zero e₀ (ne_zero_of_norm_ne_zero hypos.ne'),
    NormedSpace.normalize]
  exact knapp_angle he hδ hz

section Measures
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem measurableSet_knappCap [OpensMeasurableSpace E] (e : E) (δ : ℝ) :
    MeasurableSet (knappCap e δ) := by
  rw [knappCap]
  exact (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet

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
    rw [Submodule.addHaar_image_normalDilation_orthogonal_span_singleton
      volume (ne_zero_of_norm_ne_zero (he.symm ▸ one_ne_zero)) hδ _,
    Measure.addHaar_ball_of_pos _ _ (by norm_num),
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
  rw [knappTube]
  have hD : IsOpen ((ℝ ∙ e)ᗮ.normalDilation δ '' ball (0 : E) 1) := by
    have h := ((ℝ ∙ e)ᗮ.normalDilationEquiv hδ.ne').toHomeomorph.isOpenMap
      (ball (0 : E) 1) isOpen_ball
    rwa [ContinuousLinearEquiv.coe_toHomeomorph, Submodule.coeFn_normalDilationEquiv] at h
  exact hD.smul₀ (by positivity)

private theorem volume_knappTube {e : E} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    volume (knappTube e δ) =
      ENNReal.ofReal (((1 / 16 : ℝ) / δ ^ 2) ^ Module.finrank ℝ E *
        δ ^ (Module.finrank ℝ E - 1) * (volume (ball (0 : E) 1)).toReal) := by
  rw [knappTube, Measure.addHaar_smul_of_nonneg _ (by positivity),
    Submodule.addHaar_image_normalDilation_orthogonal_span_singleton
      volume (ne_zero_of_norm_ne_zero (he.symm ▸ one_ne_zero)) hδ _,
    ENNReal.ofReal_mul (by positivity),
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
private theorem knapp_phase {e z : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hz : z ∈ ball (0 : E) 1) {ω : sphere (0 : E) 1} (hω : ω ∈ knappCap e δ) :
    |2 * Real.pi *
      ⟪((1 / 16 : ℝ) / δ ^ 2) • (ℝ ∙ e)ᗮ.normalDilation δ z, (ω : E) - e⟫_ℝ| < 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hω1 : ‖(ω : E)‖ = 1 := by simp
  have hωδ : ‖(ω : E) - e‖ < δ := mem_knappCap.1 hω
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hωδ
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
  have hp := abs_real_inner_sub_one_le_sq_div_two_of_norm_sub_le he hω1 hωδ.le
  have hperp := norm_sub_inner_smul_le_of_norm_sub_le (𝕜 := ℝ) he hωδ.le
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

/-! ### The Lp estimates -/

private theorem knapp_eLpNorm_le {q : ℝ≥0∞} (hq : q ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ g : E → ℂ,
      MemLp g 2 ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)) →
      eLpNorm (VectorFourier.fourierIntegral 𝐞
        ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)) (-innerₗ E) g)
        q volume ≤
        C * eLpNorm g 2 ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)))
    {e : E} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ((volume : Measure E).toSphere (knappCap e δ)).toReal / 2 *
        ((((1 / 16 : ℝ) / δ ^ 2) ^ Module.finrank ℝ E *
          δ ^ (Module.finrank ℝ E - 1) * (volume (ball (0 : E) 1)).toReal) ^ (1 / q.toReal)) ≤
      C.toReal * ((volume : Measure E).toSphere (knappCap e δ)).toReal ^ (1 / 2 : ℝ) := by
  have hemb : MeasurableEmbedding ((↑) : sphere (0 : E) 1 → E) :=
    isClosed_sphere.isClosedEmbedding_subtypeVal.measurableEmbedding
  set S : Set E := (↑) '' knappCap e δ
  set σ := (volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)
  set Q := knappTube e δ
  set m := ((volume : Measure E).toSphere (knappCap e δ)).toReal
  set T := ((1 / 16 : ℝ) / δ ^ 2) ^ Module.finrank ℝ E *
    δ ^ (Module.finrank ℝ E - 1) * (volume (ball (0 : E) 1)).toReal
  have hS : MeasurableSet S := hemb.measurableSet_image.2 (measurableSet_knappCap e δ)
  have hσS : σ S = (volume : Measure E).toSphere (knappCap e δ) := by
    rw [hemb.map_apply, hemb.injective.preimage_image]
  have hfin : σ S ≠ ∞ := by rw [hσS]; exact measure_ne_top _ _
  have hreal : σ.real S = m := by rw [measureReal_def, hσS]
  have hT : 0 < T := by
    have : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
    dsimp [T]
    positivity
  have hQ : volume Q = ENNReal.ofReal T := volume_knappTube he hδ
  have hmem : MemLp (S.indicator fun _ ↦ (1 : ℂ)) 2 σ :=
    memLp_indicator_const 2 hS.nullMeasurableSet _ (Or.inr hfin)
  have hnorm : eLpNorm (S.indicator fun _ ↦ (1 : ℂ)) 2 σ =
      ENNReal.ofReal (m ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet (by norm_num) (by norm_num), eNorm_one,
      one_mul, hσS, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    norm_num
  have hlower : ENNReal.ofReal (m / 2) * volume Q ^ (1 / q.toReal) ≤
      eLpNorm (VectorFourier.fourierIntegral 𝐞 σ (-innerₗ E)
          (S.indicator fun _ ↦ (1 : ℂ))) q volume := by
    refine mul_rpow_le_eLpNorm_of_ae_le hq (isOpen_knappTube e hδ).measurableSet
      (by rw [hQ]; exact (ENNReal.ofReal_pos.2 hT).ne') (ae_of_all _ fun x hx ↦ ?_)
    rw [← ofReal_norm]; rw [knappTube, Set.mem_smul_set] at hx
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hreal]
    refine σ.measureReal_div_two_le_norm_fourierIntegral_indicator hS.nullMeasurableSet
      (φ₀ := 2 * Real.pi * ⟪((1 / 16 : ℝ) / δ ^ 2) • (ℝ ∙ e)ᗮ.normalDilation δ z, e⟫_ℝ) ?_
    rintro _ ⟨ω, hω, rfl⟩
    rw [← mul_sub, ← inner_sub_right]
    have := knapp_phase he hz hω
    linarith [Real.pi_gt_three]
  have hall := hlower.trans (h _ hmem)
  rw [hnorm, hQ, ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hall
  have hrhs : C * ENNReal.ofReal (m ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (C.toReal * m ^ (1 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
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

/-- **The Knapp example for the sphere.** Let `E` be a finite-dimensional real inner product
space with its Borel measurable structure, and let `σ` be the sphere's surface measure pushed
forward to `E`. For `q ≠ 0` and finite `C`, suppose the output `L^q` seminorm with respect to volume
is at most `C` times the input `L²(σ)` seminorm for every `g` with `MemLp g 2 σ`. Then
`q ≥ 2 (d + 1) / (d - 1)` in dimension `d ≥ 2`. The `ℝ≥0∞` lower bound is zero for `d ≤ 1`. -/
theorem ofReal_two_mul_finrank_add_one_div_le_of_eLpNorm_fourierIntegral_le
    {q : ℝ≥0∞} (hq : q ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ g : E → ℂ,
      MemLp g 2 ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)) →
      eLpNorm (VectorFourier.fourierIntegral 𝐞
        ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)) (-innerₗ E) g)
        q volume ≤
        C * eLpNorm g 2 ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E))) :
    ENNReal.ofReal
      (2 * ((Module.finrank ℝ E : ℝ) + 1) / ((Module.finrank ℝ E : ℝ) - 1)) ≤ q := by
  by_cases hd : 2 ≤ Module.finrank ℝ E
  case neg =>
    have hdim : Module.finrank ℝ E = 0 ∨ Module.finrank ℝ E = 1 := by omega
    rcases hdim with hd₀ | hd₁
    · norm_num [hd₀, ENNReal.ofReal_eq_zero.mpr (by norm_num : (-2 : ℝ) ≤ 0)]
    · simp [hd₁]
  rcases eq_or_ne q ∞ with rfl | hqt
  · exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hqt]
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq hqt
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  have hV : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hγ : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2 -
      ((Module.finrank ℝ E : ℝ) + 1) / q.toReal :=
    Real.nonneg_of_forall_rpow_le fun δ hδ hδ1 ↦
      knapp_combine (C := C.toReal) (by omega) hδ hV (le_toSphere_knappCap he hδ hδ1)
        (knapp_eLpNorm_le hq hC h he hδ)
  set p := q.toReal
  have hd' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have h1 : ((Module.finrank ℝ E : ℝ) + 1) / p ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    linarith
  rw [div_le_div_iff₀ hp (by norm_num)] at h1
  rw [div_le_iff₀ (by linarith)]
  linarith

end Measures

end TauCeti
