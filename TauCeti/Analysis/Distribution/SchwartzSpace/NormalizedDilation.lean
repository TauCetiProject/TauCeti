/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Algebra.Order.Field.InvOneAddPow
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The normalized dilation of a Schwartz function

For a Schwartz function `f` on a real normed space `E` of dimension `n` and `c ≠ 0`, the normalized
dilate is `x ↦ |c ^ n| • f (c • x)`.

## Main results

* `SchwartzMap.integral_abs_pow_finrank_smul_dilate`: it has the same integral as `f`, for every
  additive Haar measure on `E`.
* `SchwartzMap.integral_norm_abs_pow_finrank_smul_dilate`: it has the same integral of the norm
  as `f`, for every additive Haar measure on `E`.
* `SchwartzMap.fourier_abs_pow_finrank_smul_dilate_apply`: if `E` is an inner product space, its
  Fourier transform is `y ↦ 𝓕 f (c⁻¹ • y)`.
* `SchwartzMap.support_abs_pow_finrank_smul_dilate_subset`: if `φ` has its support in
  `ball 0 R`, then `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, has its support in `ball 0 (|c|⁻¹ * R)`.
* `SchwartzMap.exists_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate_le`,
  `SchwartzMap.exists_norm_abs_pow_finrank_smul_dilate_sub_le`: its size `|c| ^ n` and its
  smoothness at the scale `|c|⁻¹`, with decay of every order and constants that do not depend on
  `c`.
* `SchwartzMap.exists_norm_abs_pow_finrank_smul_dilate_comp_sub_le`: the same bounds for its
  translates, with decay in the distance to any point.
* `SchwartzMap.integrable_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate`:
  `(1 + |c| * ‖x‖) ^ N` times its norm is integrable, for every measure of temperate growth.
* `SchwartzMap.integral_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate`: the integral of
  `(1 + |c| * ‖x‖) ^ N` times its norm does not depend on `c`.
* `SchwartzMap.tsupport_compSubConstCLM_abs_pow_finrank_smul_dilate_subset`,
  `SchwartzMap.integral_compSubConstCLM_abs_pow_finrank_smul_dilate`,
  `SchwartzMap.eLpNorm_compSubConstCLM_abs_pow_finrank_smul_dilate`: the support, the integral and
  the `Lᵖ` seminorms of its translates.
* `SchwartzMap.inner_toLp_dilateLp`: the `L²` pairing of `φ` with the normalized dilation of
  `f ∈ L²` by `r > 0` (`MeasureTheory.Measure.dilateLp`) is `r ^ (n / 2)` times the pairing of
  the dilate `φ (r • ·)` with `f`.
-/

public section

open MeasureTheory Metric Module
open scoped FourierTransform NNReal Pointwise SchwartzMap

namespace SchwartzMap

/-- For `c ≠ 0`, the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same integral as `f`
for every additive Haar measure. -/
theorem integral_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, (|c ^ finrank ℝ E| • f.dilate hc) x ∂μ = ∫ x, f x ∂μ := by
  simp only [smul_apply, dilate_apply]
  rw [integral_smul, Measure.integral_comp_smul μ f c, abs_inv,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- For `c ≠ 0`, the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same integral of
the norm as `f` for every additive Haar measure. -/
theorem integral_norm_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ ∂μ = ∫ x, ‖f x‖ ∂μ := by
  simpa only [inv_pow, inv_inv, smul_apply, dilate_apply, norm_smul, Real.norm_eq_abs,
    abs_abs] using
    TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul (μ := μ) (⇑f) (inv_ne_zero hc)

/-- For `c ≠ 0`, the Fourier transform of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` is
`y ↦ 𝓕 f (c⁻¹ • y)`. -/
theorem fourier_abs_pow_finrank_smul_dilate_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (y : E) :
    𝓕 (|c ^ finrank ℝ E| • f.dilate hc) y = 𝓕 f (c⁻¹ • y) := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- The norm of the normalized dilate at `x`, weighted at the scale `|c|⁻¹`, is `|c ^ dim E|` times
that of `f` at `c • x`, weighted at the scale `1`. -/
private theorem one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (N : ℕ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ =
      |c ^ finrank ℝ E| * ((1 + ‖c • x‖) ^ N * ‖f (c • x)‖) := by
  rw [smul_apply, dilate_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    mul_left_comm]

/-- **Size of the normalized dilates, with decay.** For every `N` there is a constant `S` such that
the normalized dilates `f_c x = |c ^ dim E| • f (c • x)` satisfy
`(1 + |c| * ‖x‖) ^ N * ‖f_c x‖ ≤ S * |c| ^ dim E` for all `c ≠ 0` and all `x`. -/
theorem exists_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (N : ℕ) :
    ∃ S : ℝ≥0, ∀ {c : ℝ} (hc : c ≠ 0) (x : E),
      (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ ≤ S * |c| ^ finrank ℝ E := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, ∀ u, (1 + ‖u‖) ^ N * ‖iteratedFDeriv ℝ 0 f u‖ ≤ S :=
    ⟨_, fun u ↦ (one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl f u).trans
      (Real.le_coe_toNNReal _)⟩
  simp only [norm_iteratedFDeriv_zero] at hS
  refine ⟨S, fun {c} hc x ↦ ?_⟩
  rw [one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate, abs_pow]
  exact (mul_le_mul_of_nonneg_left (hS (c • x)) (by positivity)).trans_eq (mul_comm _ _)

/-- **Smoothness of the normalized dilates, with decay.** For every `N` there is a constant `S` such
that the normalized dilates `f_c x = |c ^ dim E| • f (c • x)` satisfy
`‖f_c x - f_c y‖ ≤ S * ‖x - y‖ * |c| ^ (dim E + 1) * (1 + |c| * r) ^ (-N)` for all `c ≠ 0` and all
`x`, `y`, if the segment from `x` to `y` has distance at least `r ≥ 0` from the origin. -/
theorem exists_norm_abs_pow_finrank_smul_dilate_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E, F)) (N : ℕ) :
    ∃ S : ℝ≥0, ∀ {c : ℝ} (hc : c ≠ 0) {x y : E} {r : ℝ}, 0 ≤ r →
      (∀ z ∈ segment ℝ x y, r ≤ ‖z‖) →
      ‖(|c ^ finrank ℝ E| • f.dilate hc) x - (|c ^ finrank ℝ E| • f.dilate hc) y‖ ≤
        S * ‖x - y‖ * |c| ^ (finrank ℝ E + 1) * ((1 + |c| * r) ^ N)⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, ∀ u, (1 + ‖u‖) ^ N * ‖iteratedFDeriv ℝ 1 f u‖ ≤ S :=
    ⟨_, fun u ↦ (one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 1)) le_rfl le_rfl f u).trans
      (Real.le_coe_toNNReal _)⟩
  simp only [norm_iteratedFDeriv_one] at hS
  refine ⟨S, fun {c} hc {x y r} hr h ↦ ?_⟩
  -- The derivative of `f` decays on the segment from `c • x` to `c • y`.
  have hd : ∀ q ∈ segment ℝ (c • x) (c • y), ‖fderiv ℝ f q‖ ≤ S * ((1 + |c| * r) ^ N)⁻¹ := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hu := hS (c • (a • x + b • y))
    rw [norm_smul, Real.norm_eq_abs] at hu
    rw [show a • c • x + b • c • y = c • (a • x + b • y) by module, ← div_eq_mul_inv,
      le_div_iff₀' (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ N)
      (norm_nonneg _)) hu
    gcongr
    exact h _ ⟨a, b, ha, hb, hab, rfl⟩
  have hf := (convex_segment (𝕜 := ℝ) (c • x) (c • y)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun q _ ↦ f.differentiableAt) hd (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs] at hf
  simp only [smul_apply, dilate_apply]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_abs, abs_pow]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  ring

/-- **Bounds of the translated normalized dilates.** For every `N` there is a constant `S` such that
the normalized dilates `f_c x = |c ^ dim E| • f (c • x)` satisfy, for all `c ≠ 0` and all `x`, `y`,
`z`, the size bound
`‖f_c (x - y)‖ ≤ S * |c| ^ dim E * (1 + |c| * dist z y) ^ (-N) * (1 + |c| * dist x z) ^ N` and, if
`2 * dist y y' < dist z y`, the same bound for `‖f_c (x - y) - f_c (x - y')‖` with the additional
factor `|c| * dist y y'`. So they decay in the distance of `y` to any point `z`, with a factor
growing in the distance of `x` to `z`. -/
theorem exists_norm_abs_pow_finrank_smul_dilate_comp_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E, F)) (N : ℕ) :
    ∃ S : ℝ≥0, ∀ {c : ℝ} (hc : c ≠ 0) (x y z : E),
      letI φ : 𝓢(E, F) := |c ^ finrank ℝ E| • f.dilate hc
      ‖φ (x - y)‖ ≤
          S * |c| ^ finrank ℝ E * ((1 + |c| * dist z y) ^ N)⁻¹ * (1 + |c| * dist x z) ^ N ∧
        ∀ y', 2 * dist y y' < dist z y → ‖φ (x - y) - φ (x - y')‖ ≤ S * dist y y' *
          |c| ^ (finrank ℝ E + 1) * ((1 + |c| * dist z y) ^ N)⁻¹ * (1 + |c| * dist x z) ^ N := by
  obtain ⟨S₁, h₁⟩ := f.exists_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate_le N
  obtain ⟨S₂, h₂⟩ := f.exists_norm_abs_pow_finrank_smul_dilate_sub_le N
  have hS₁ : (S₁ : ℝ) ≤ (max S₁ S₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left _ _)
  have hS₂ : (S₂ : ℝ) ≤ (max S₁ S₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right _ _)
  refine ⟨2 ^ N * max S₁ S₂, fun {c} hc x y z ↦ ?_⟩
  have hc₀ : 0 ≤ |c| := abs_nonneg c
  have key {r : ℝ} (hr : 0 ≤ r) (h : dist z y ≤ 2 * (r + dist x z)) : ((1 + |c| * r) ^ N)⁻¹ ≤
      2 ^ N * ((1 + |c| * dist z y) ^ N)⁻¹ * (1 + |c| * dist x z) ^ N :=
    TauCeti.inv_one_add_pow_le_pow_mul_inv_one_add_pow_mul N one_le_two
      (mul_nonneg hc₀ dist_nonneg) (mul_nonneg hc₀ hr) (mul_nonneg hc₀ dist_nonneg)
      (by linarith [mul_le_mul_of_nonneg_left h hc₀, mul_add |c| r (dist x z)])
  have htri := dist_triangle_left z y x
  refine ⟨?_, fun y' hy ↦ ?_⟩
  · have h := (le_div_iff₀' (by positivity)).2 (h₁ hc (x - y))
    rw [div_eq_mul_inv, ← dist_eq_norm x y] at h
    have hk := key (r := dist x y) dist_nonneg
      (by linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := z)])
    refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hS₁ (by positivity)) hk (by positivity)
      (by positivity)).trans_eq ?_)
    push_cast
    ring
  -- The segment from `x - y` to `x - y'` has at least this distance from the origin.
  obtain ⟨r, hr⟩ : ∃ r, r = max 0 (dist z y / 2 - dist x z) := ⟨_, rfl⟩
  have hr₀ : 0 ≤ r := hr ▸ le_max_left _ _
  have hr₁ : dist z y / 2 - dist x z ≤ r := hr ▸ le_max_right _ _
  have hw : ∀ w ∈ segment ℝ (x - y) (x - y'), r ≤ ‖w‖ := fun w hw ↦ by
    have hb : w ∈ closedBall (x - y) (dist y y') := (convex_closedBall _ _).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall'.2 (dist_sub_left x y y').le) hw
    have h := norm_le_norm_add_norm_sub' (x - y) w
    rw [mem_closedBall_iff_norm'] at hb
    rw [← dist_eq_norm x y] at h
    exact hr.trans_le (max_le (norm_nonneg w) (by linarith))
  have h := h₂ hc hr₀ hw
  rw [← dist_eq_norm (x - y) (x - y'), dist_sub_left] at h
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS₂
    dist_nonneg) (by positivity)) (key hr₀ (by linarith)) (by positivity)
    (by positivity)).trans_eq ?_)
  push_cast
  ring

/-- For `c ≠ 0`, the norm of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` times
`(1 + |c| * ‖x‖) ^ N` is integrable for every measure of temperate growth. -/
theorem integrable_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    [μ.HasTemperateGrowth] (f : 𝓢(E, F)) (N : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x ↦ (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖) μ := by
  set φ : 𝓢(E, F) := |c ^ finrank ℝ E| • f.dilate hc
  refine (((φ.integrable (μ := μ)).norm.add ((φ.integrable_pow_mul μ N).const_mul
    (|c| ^ N))).const_mul (2 ^ (N - 1))).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (by positivity) N)
    (norm_nonneg (φ x))).trans_eq ?_
  simp only [Pi.add_apply, one_pow, mul_pow]
  ring

/-- For `c ≠ 0`, the integral of `(1 + |c| * ‖x‖) ^ N` times the norm of the normalized dilate
`x ↦ |c ^ dim E| • f (c • x)` does not depend on `c`, for every additive Haar measure. -/
theorem integral_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (f : 𝓢(E, F)) (N : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ ∂μ =
      ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ ∂μ := by
  simp only [one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate]
  rw [integral_const_mul, Measure.integral_comp_smul μ (fun x ↦ (1 + ‖x‖) ^ N * ‖f x‖) c,
    smul_eq_mul, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- If `φ` has its support in `ball 0 R`, then `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, has its
support in `ball 0 (|c|⁻¹ * R)`. -/
theorem support_abs_pow_finrank_smul_dilate_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : 𝓢(E, F)} {R : ℝ}
    (hφ : Function.support φ ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) :
    Function.support (|c ^ finrank ℝ E| • φ.dilate hc) ⊆ ball 0 (|c|⁻¹ * R) := by
  rw [FunLike.coe_smul,
    Function.support_const_smul_of_ne_zero _ _ (abs_ne_zero.2 (pow_ne_zero _ hc)),
    support_dilate]
  refine (Set.smul_set_mono hφ).trans_eq ?_
  rw [smul_ball (inv_ne_zero hc), smul_zero, norm_inv, Real.norm_eq_abs]

/-! ### Translates of the normalized dilate -/

/-- If `f` has topological support in `ball 0 R` and `c ≠ 0`, the translate
`u ↦ |c ^ dim E| • f (c • (u - x))` of the normalized dilate has topological support in
`ball x (|c|⁻¹ * R)`. -/
theorem tsupport_compSubConstCLM_abs_pow_finrank_smul_dilate_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] {f : 𝓢(E, F)} {R : ℝ}
    (hf : tsupport f ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) (x : E) :
    tsupport ((|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 x) ⊆
      ball x (|c|⁻¹ * R) := fun u hu ↦ by
  have hs : Function.support ((|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 x) ⊆
      Function.support fun y : E ↦ f (c • (y - x)) := fun y hy ↦
    Function.mem_support.2 fun h0 ↦ Function.mem_support.1 hy (by
      rw [compSubConstCLM_apply, smul_apply, dilate_apply, h0, smul_zero])
  have h := mem_ball_zero_iff.1 (hf (tsupport_comp_subset_preimage f
    (f := fun y : E ↦ c • (y - x)) (by fun_prop) (closure_mono hs hu)))
  rw [norm_smul, Real.norm_eq_abs] at h
  rwa [mem_ball_iff_norm, lt_inv_mul_iff₀ (abs_pos.2 hc)]

/-- For `c ≠ 0`, the translate `u ↦ |c ^ dim E| • f (c • (u - x))` of the normalized dilate has the
same integral as `f` for every additive Haar measure. -/
theorem integral_compSubConstCLM_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (x : E) :
    ∫ u, (|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 x u ∂μ = ∫ u, f u ∂μ := by
  simp only [compSubConstCLM_apply]
  rw [integral_sub_right_eq_self (⇑(|c ^ finrank ℝ E| • f.dilate hc)) x,
    integral_abs_pow_finrank_smul_dilate]

/-- For `c ≠ 0`, the translate `u ↦ |c ^ n| • f (c • (u - x))` of the normalized dilate, where
`n = dim E`, has the `Lᵖ` seminorm `|c| ^ (n - n / p) * ‖f‖_p` for every additive Haar measure. -/
theorem eLpNorm_compSubConstCLM_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (x : E)
    (p : ENNReal) :
    eLpNorm ((|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 x) p μ =
      ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) - finrank ℝ E / p.toReal)) * eLpNorm f p μ := by
  have he : ⇑((|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 x) =
      |c ^ finrank ℝ E| • fun u : E ↦ f (-(c • x) + c • u) := by
    ext u
    simp only [compSubConstCLM_apply, smul_apply, dilate_apply, Pi.smul_apply]
    rw [smul_sub, sub_eq_neg_add]
  have hscale : |c ^ finrank ℝ E| * |c⁻¹| ^ ((finrank ℝ E : ℝ) / p.toReal) =
      |c| ^ ((finrank ℝ E : ℝ) - finrank ℝ E / p.toReal) := by
    rw [Real.rpow_sub (abs_pos.2 hc), Real.rpow_natCast]
    simp only [abs_pow, abs_inv, Real.inv_rpow (abs_nonneg c), div_eq_mul_inv]
  calc
    _ = ENNReal.ofReal |c ^ finrank ℝ E| *
        (ENNReal.ofReal (|c⁻¹| ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm f p μ) := by
      rw [he, eLpNorm_const_smul, Measure.eLpNorm_comp_add_smul μ f _ hc,
        Real.eNorm_eq_ofReal (abs_nonneg _)]
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hscale]

/-- **Pairing a test function with a normalized dilation.** For `r > 0`, the `L²` pairing of a
Schwartz function `φ` with the normalized dilation `r ^ (-n / 2) • f (r⁻¹ • ·)` of `f ∈ L²`, where
`n = dim E`, is `r ^ (n / 2)` times the pairing of the dilate `φ (r • ·)` with `f`. -/
theorem inner_toLp_dilateLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {μ : Measure E} [μ.IsAddHaarMeasure] (φ : 𝓢(E, F)) {r : ℝ}
    (hr : 0 < r) (f : Lp F 2 μ) :
    inner ℂ (φ.toLp 2 μ) (Measure.dilateLp μ ℝ 2 r hr f) =
      ((r ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * inner ℂ ((φ.dilate hr.ne').toLp 2 μ) f := by
  rw [← integral_inner_eq_inner_toLp, ← integral_inner_eq_inner_toLp,
    integral_congr_ae (g := fun x ↦ ((r ^ (-((finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
      inner ℂ (φ (r • r⁻¹ • x)) (f (r⁻¹ • x))) (by
        filter_upwards [Measure.coeFn_dilateLp (𝕜 := ℝ) hr f] with x hx
        rw [hx, ENNReal.toReal_ofNat, smul_inv_smul₀ hr.ne', ← Complex.coe_smul, inner_smul_right]),
    integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ (fun y ↦ inner ℂ (φ (r • y)) (f y)) hr.le,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
    ← Real.rpow_add hr]
  simp_rw [dilate_apply]
  congr 3
  ring

end SchwartzMap
