/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.LogConcave
import TauCeti.Analysis.Sobolev.Wkp.StarConvex
import TauCeti.Geometry.Euclidean.Needle
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Payne–Weinberger inequality

Let `Ω` be a bounded convex open subset of a Euclidean space. This file proves

`‖u - ⨍_Ω u‖_{L²(Ω)} ≤ (diam Ω / π) ‖∇u‖_{L²(Ω)}`

for every `u ∈ W^{1,2}(Ω)`. The constant depends only on the diameter, neither on the dimension
nor on the shape of `Ω`, and it is explicit; in dimension one it is the best constant. In
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex`, which holds for every exponent, the
constant grows with the dimension and with the ratio of `diam Ω ^ n` to the volume of `Ω`. The
explicit constant is what turns estimates for the mean-free part of the data into guaranteed error
bounds in a posteriori analysis.

## Proof

Suppose that a `C¹` function `u` of mean zero on a compact convex set `K` violates the inequality,
by a margin `ε μ(K)`. By the localization theorem `TauCeti.exists_needle` there is a compact convex
`T ⊆ K` on which `u` has mean zero and still violates the inequality by the margin `ε μ(T)`, and
which is as thin as wanted around a line. On `T` the function `u` and its derivative are uniformly
close to those of a function `v` of the coordinate along the line. The distribution of this
coordinate has a log-concave density by the Prékopa–Leindler inequality, so that `v` satisfies the
inequality by `MeasureTheory.Measure.HasLogConcaveDensity.integral_sub_average_sq_le`. For a thin
enough `T` this is a contradiction. The Sobolev case follows by density.

## Main results

* `TauCeti.setIntegral_sub_setAverage_sq_le_of_convex`: the inequality for `C¹` functions on a
  bounded convex set.
* `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_diam_div_pi`: the inequality on `W^{1,2}(Ω)`.
* `TauCeti.W1p.abs_setIntegral_mul_value_le_of_setIntegral_eq_zero`: the resulting bound for the
  integral of `u ∈ W^{1,2}(Ω)` against a function of mean zero.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* M. Bebendorf, *A note on the Poincaré inequality for convex domains*, Z. Anal. Anwendungen 22
  (2003), 751–756.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Functions of one coordinate -/

/-- The inequality on a compact convex set `T` for a function of one coordinate. -/
private theorem setIntegral_comp_inner_sub_setAverage_sq_le {T : Set E} (hT : IsCompact T)
    (hTc : Convex ℝ T) {e : E} (he : ‖e‖ = 1) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ x in T, (v ⟪e, x⟫_ℝ - ⨍ y in T, v ⟪e, y⟫_ℝ ∂μ) ^ 2 ∂μ ≤
      (diam T / Real.pi) ^ 2 * ∫ x in T, deriv v ⟪e, x⟫_ℝ ^ 2 ∂μ := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have hTm := hT.isClosed.measurableSet
  set L : E →ₗ[ℝ] ℝ := innerₛₗ ℝ e
  have hL (x : E) : L x = ⟪e, x⟫_ℝ := rfl
  have hLm : Measurable L := (by fun_prop : Continuous fun x ↦ ⟪e, x⟫_ℝ).measurable
  have hsurj : Function.Surjective L := fun t ↦
    ⟨t • e, by rw [hL, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; simp⟩
  -- The distribution of the coordinate has a log-concave density.
  set ν := (μ.restrict T).map L
  have hν : ν.HasLogConcaveDensity volume := by
    refine Measure.HasLogConcaveDensity.map_linearMap (ρ := μ) ?_ L hsurj volume
    rw [← withDensity_indicator_one hTm]
    exact .of_withDensity (measurable_one.indicator hTm) (hTc.logConcave_indicator 1)
  -- The coordinate ranges over an interval of length at most the diameter.
  have hLc : ContinuousOn L T := (by fun_prop : Continuous fun x ↦ ⟪e, x⟫_ℝ).continuousOn
  obtain ⟨x, hx, hmin⟩ := hT.exists_isMinOn hne hLc
  obtain ⟨y, hy, hmax⟩ := hT.exists_isMaxOn hne hLc
  have hsupp : ∀ᵐ t ∂ν, t ∈ Icc (L x) (L y) :=
    (ae_map_iff (p := (· ∈ Icc (L x) (L y))) hLm.aemeasurable measurableSet_Icc).2 <|
      (ae_restrict_iff' hTm).2 (.of_forall fun z hz ↦ ⟨hmin hz, hmax hz⟩)
  have hlen : L y - L x ≤ diam T := by
    rw [← map_sub, hL]
    calc ⟪e, y - x⟫_ℝ ≤ ‖e‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ = dist y x := by rw [he, one_mul, dist_eq_norm]
      _ ≤ diam T := dist_le_diam_of_mem hT.isBounded hy hx
  have hlen0 : 0 ≤ L y - L x := sub_nonneg.2 (hmin hy)
  have hmap {w : ℝ → ℝ} (hw : Continuous w) : ∫ t, w t ∂ν = ∫ z in T, w ⟪e, z⟫_ℝ ∂μ :=
    integral_map hLm.aemeasurable hw.aestronglyMeasurable
  have havg : ⨍ t, v t ∂ν = ⨍ z in T, v ⟪e, z⟫_ℝ ∂μ := by
    rw [average_eq, average_eq, hmap hv.continuous, map_measureReal_apply hLm .univ, preimage_univ]
  have h := hν.integral_sub_average_sq_le hsupp hv
  rw [havg, hmap (w := fun t ↦ (v t - _) ^ 2) ((hv.continuous.sub continuous_const).pow 2),
    hmap (w := fun t ↦ deriv v t ^ 2) ((hv.continuous_deriv le_rfl).pow 2)] at h
  refine h.trans ?_
  gcongr

/-! ### Thin convex sets -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `u` has mean zero on `T` and `w` is within `η ≤ 1` of `u` there, then the integral of `u ^ 2`
exceeds that of the squared deviation of `w` from its mean at most by a multiple of `η`. -/
private theorem setIntegral_sq_le_setIntegral_sub_setAverage_sq_add {T : Set E} (hT : IsCompact T)
    {u w : E → ℝ} (hu : Continuous u) (hw : Continuous w) (hu0 : ∫ x in T, u x ∂μ = 0) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hη1 : η ≤ 1) (huB : ∀ x ∈ T, |u x| ≤ B)
    (huη : ∀ x ∈ T, |u x - w x| ≤ η) :
    ∫ x in T, u x ^ 2 ∂μ ≤
      ∫ x in T, (w x - ⨍ y in T, w y ∂μ) ^ 2 ∂μ + η * (4 * B + 5) * μ.real T := by
  have hint {w : E → ℝ} (hw : Continuous w) : IntegrableOn w T μ :=
    hw.continuousOn.integrableOn_compact hT
  set m := ⨍ y in T, w y ∂μ
  have hwB (x : E) (hx : x ∈ T) : |w x| ≤ B + 1 := by
    have h1 := abs_le.1 (huB x hx)
    have h2 := abs_le.1 (huη x hx)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmB : |m| ≤ B + 1 := by
    rw [← Real.norm_eq_abs]
    exact norm_setAverage_le_of_norm_le_const (add_nonneg hB zero_le_one) hwB
  calc ∫ x in T, u x ^ 2 ∂μ
      ≤ ∫ x in T, ((w x - m) ^ 2 + η * (4 * B + 5) + 2 * m * u x) ∂μ := by
        refine setIntegral_mono_on (hint (by fun_prop)) (hint (by fun_prop))
          hT.isClosed.measurableSet fun x hx ↦ ?_
        have h1 := abs_le.1 (huη x hx)
        have h2 := abs_le.1 (hwB x hx)
        have h3 := abs_le.1 hmB
        have h4 : (u x - w x) ^ 2 ≤ η * 1 := by nlinarith [h1.1, h1.2]
        have h5 : (u x - w x) * (w x - m) ≤ η * (2 * B + 2) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul (huη x hx) ?_ (abs_nonneg _) hη
          rw [abs_le]
          constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
        nlinarith [sq_nonneg m]
    _ = _ := by
        rw [integral_add (hint (by fun_prop)) (hint (by fun_prop)),
          integral_add (hint (by fun_prop)) (hint continuous_const),
          integral_const_mul (2 * m), hu0, mul_zero, add_zero, setIntegral_const, smul_eq_mul,
          mul_comm (μ.real T)]

/-- On a thin convex set on which `u` has mean zero, the inequality holds up to an error
proportional to the volume and to the oscillation `η` of `u` and its derivative across the set. -/
private theorem setIntegral_sq_le_of_needle {T : Set E} (hT : IsCompact T) (hTc : Convex ℝ T)
    {e : E} (he : ‖e‖ = 1) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu0 : ∫ x in T, u x ∂μ = 0)
    {x₀ : E} {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (huB : ∀ x ∈ T, |u x| ≤ B) (hdB : ∀ x ∈ T, ‖fderiv ℝ u x‖ ≤ B)
    (huη : ∀ x ∈ T, |u x - u (x₀ + ⟪e, x - x₀⟫_ℝ • e)| ≤ η)
    (hdη : ∀ x ∈ T, ‖fderiv ℝ u x - fderiv ℝ u (x₀ + ⟪e, x - x₀⟫_ℝ • e)‖ ≤ η) :
    ∫ x in T, u x ^ 2 ∂μ ≤ (diam T / Real.pi) ^ 2 * ∫ x in T, ‖fderiv ℝ u x‖ ^ 2 ∂μ +
      η * (4 * B + 5 + (diam T / Real.pi) ^ 2 * (2 * B + 1)) * μ.real T := by
  have hint {w : E → ℝ} (hw : Continuous w) : IntegrableOn w T μ :=
    hw.continuousOn.integrableOn_compact hT
  -- The restriction of `u` to the line through `x₀` in the direction `e`.
  set v : ℝ → ℝ := fun t ↦ u (x₀ + (t - ⟪e, x₀⟫_ℝ) • e) with hv_def
  have hv : ContDiff ℝ 1 v := hu.comp (by fun_prop)
  have hvx (x : E) : v ⟪e, x⟫_ℝ = u (x₀ + ⟪e, x - x₀⟫_ℝ • e) := by
    rw [hv_def, inner_sub_right]
  have hv' (x : E) : deriv v ⟪e, x⟫_ℝ = fderiv ℝ u (x₀ + ⟪e, x - x₀⟫_ℝ • e) e := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x₀ + (t - ⟪e, x₀⟫_ℝ) • e) e ⟪e, x⟫_ℝ := by
      simpa using (((hasDerivAt_id ⟪e, x⟫_ℝ).sub_const ⟪e, x₀⟫_ℝ).smul_const e).const_add x₀
    rw [inner_sub_right]
    exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ h1).deriv
  have hinner : Continuous fun x : E ↦ ⟪e, x⟫_ℝ := by fun_prop
  have hdu : Continuous fun x ↦ ‖fderiv ℝ u x‖ ^ 2 := (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hdv : ∫ x in T, deriv v ⟪e, x⟫_ℝ ^ 2 ∂μ ≤
      ∫ x in T, ‖fderiv ℝ u x‖ ^ 2 ∂μ + η * (2 * B + 1) * μ.real T := by
    rw [mul_comm _ (μ.real T), ← smul_eq_mul (μ.real T), ← setIntegral_const,
      ← integral_add (hint hdu) (hint continuous_const)]
    refine setIntegral_mono_on (hint (((hv.continuous_deriv le_rfl).comp hinner).pow 2))
      (hint (hdu.add continuous_const)) hT.isClosed.measurableSet fun x hx ↦ ?_
    have h1 : |deriv v ⟪e, x⟫_ℝ| ≤ ‖fderiv ℝ u x‖ + η := by
      rw [hv', ← Real.norm_eq_abs]
      refine ((fderiv ℝ u _).le_opNorm e).trans ?_
      rw [he, mul_one]
      linarith [norm_le_norm_add_norm_sub (fderiv ℝ u x)
        (fderiv ℝ u (x₀ + ⟪e, x - x₀⟫_ℝ • e)), hdη x hx]
    rw [← sq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 2, hdB x hx, norm_nonneg (fderiv ℝ u x)]
  have h1 := setIntegral_sq_le_setIntegral_sub_setAverage_sq_add (μ := μ) hT hu.continuous
    (hv.continuous.comp hinner) hu0 hB hη hη1 huB fun x hx ↦ by simpa [hvx] using huη x hx
  have h2 := setIntegral_comp_inner_sub_setAverage_sq_le (μ := μ) hT hTc he hv
  have h3 := mul_le_mul_of_nonneg_left hdv (sq_nonneg (diam T / Real.pi))
  simp only [Function.comp_apply] at h1
  linarith

/-! ### The inequality on compact convex sets -/

/-- A continuous function is uniformly close to its value at nearby points, near a compact set. -/
private theorem exists_pos_forall_norm_sub_le {G F : Type*} [SeminormedAddCommGroup G]
    [SeminormedAddCommGroup F] {K : Set G}
    (hK : IsCompact K) {w : G → F} (hw : Continuous w) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, ‖x - y‖ ≤ δ → ‖w x - w y‖ ≤ η := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt w (fun a _ ↦ hw.continuousAt) (dist_mem_uniformity hη))
  refine ⟨δ / 2, half_pos hδ, fun x hx y hxy ↦ ?_⟩
  rw [← dist_eq_norm] at hxy ⊢
  exact (h (show dist x y < δ by linarith) hx).le

/-- Localization to a needle across which a `C¹` function and its derivative oscillate by at most
a prescribed amount. -/
private theorem exists_needle_oscillation_le [Nontrivial E] {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) {u g : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : ∫ x in K, u x ∂μ = 0) (hg0 : 0 < ∫ x in K, g x ∂μ) {η : ℝ} (hη : 0 < η) :
    ∃ T ⊆ K, IsCompact T ∧ Convex ℝ T ∧ ∫ x in T, u x ∂μ = 0 ∧ 0 < ∫ x in T, g x ∂μ ∧
      ∃ e : E, ‖e‖ = 1 ∧ ∃ x₀ : E, ∀ x ∈ T, |u x - u (x₀ + ⟪e, x - x₀⟫_ℝ • e)| ≤ η ∧
        ‖fderiv ℝ u x - fderiv ℝ u (x₀ + ⟪e, x - x₀⟫_ℝ • e)‖ ≤ η := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_norm_sub_le hK hu.continuous hη
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    exists_pos_forall_norm_sub_le hK (hu.continuous_fderiv one_ne_zero) hη
  obtain ⟨T, hTK, hT, hTc, hTu, hTg, e, he, hthin⟩ := exists_needle (μ := μ)
    (fun a ha b ↦ by simpa only [real_inner_comm] using Measure.addHaar_setOf_inner_eq μ ha b)
    hK hKc (hu.continuous.continuousOn.integrableOn_compact hK) hu0 hg0 (lt_min hδ₁ hδ₂)
  obtain ⟨x₀, hx₀⟩ : T.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.1 hemp] at hTg
    simp at hTg
  refine ⟨T, hTK, hT, hTc, hTu, hTg, e, he, x₀, fun x hx ↦ ?_⟩
  have hdist : ‖x - (x₀ + ⟪e, x - x₀⟫_ℝ • e)‖ ≤ min δ₁ δ₂ := by
    rw [← sub_sub]
    exact hthin x hx x₀ hx₀
  exact ⟨h₁ x (hTK hx) _ (hdist.trans (min_le_left _ _)),
    h₂ x (hTK hx) _ (hdist.trans (min_le_right _ _))⟩

/-- The inequality for a `C¹` function of mean zero on a compact convex set, with an arbitrarily
small error proportional to the volume. -/
private theorem setIntegral_sq_le_add_mul_measureReal [Nontrivial E] {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : ∫ x in K, u x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in K, u x ^ 2 ∂μ ≤
      (diam K / Real.pi) ^ 2 * ∫ x in K, ‖fderiv ℝ u x‖ ^ 2 ∂μ + ε * μ.real K := by
  have huc := hu.continuous
  have hduc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hsplit {S : Set E} (hS : IsCompact S) :
      ∫ x in S, (u x ^ 2 - (diam K / Real.pi) ^ 2 * ‖fderiv ℝ u x‖ ^ 2 - ε) ∂μ =
        ∫ x in S, u x ^ 2 ∂μ - (diam K / Real.pi) ^ 2 * ∫ x in S, ‖fderiv ℝ u x‖ ^ 2 ∂μ -
          ε * μ.real S := by
    have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
      hw.continuousOn.integrableOn_compact hS
    rw [integral_sub (hi (by fun_prop)) (hi continuous_const),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, setIntegral_const,
      smul_eq_mul, mul_comm ε]
  by_contra! hlt
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn huc.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hduc.continuousOn
  set B := max 0 (max B₁ B₂)
  have hB : 0 ≤ B := le_max_left _ _
  have hC : 0 < 4 * B + 5 + (diam K / Real.pi) ^ 2 * (2 * B + 1) := by positivity
  -- On a sufficiently thin needle where the inequality fails, `u` is too close to a function of
  -- one coordinate, for which the inequality holds.
  obtain ⟨T, hTK, hT, hTc, hTu, hTg, e, he, x₀, hosc⟩ := exists_needle_oscillation_le hK hKc hu
    (g := fun x ↦ u x ^ 2 - (diam K / Real.pi) ^ 2 * ‖fderiv ℝ u x‖ ^ 2 - ε)
    hu0 (by rw [hsplit hK]; linarith) (lt_min one_pos (div_pos hε hC))
  have hmain := setIntegral_sq_le_of_needle (μ := μ) hT hTc he hu hTu hB
    (lt_min one_pos (div_pos hε hC)).le (min_le_left _ _) (B := B) (x₀ := x₀)
    (fun x hx ↦ (hB₁ x (hTK hx)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun x hx ↦ (hB₂ x (hTK hx)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun x hx ↦ (hosc x hx).1) fun x hx ↦ (hosc x hx).2
  rw [hsplit hT, sub_sub, sub_pos] at hTg
  refine hTg.not_ge (hmain.trans ?_)
  have hdiam := diam_mono hTK hK.isBounded
  gcongr
  rw [← le_div_iff₀ (by positivity)]
  exact (min_le_right _ _).trans (by gcongr)

/-- The inequality for a `C¹` function of mean zero on a compact convex set. -/
private theorem setIntegral_sq_le_of_setIntegral_eq_zero {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu0 : ∫ x in K, u x ∂μ = 0) :
    ∫ x in K, u x ^ 2 ∂μ ≤ (diam K / Real.pi) ^ 2 * ∫ x in K, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hsq : ∫ x in K, u x ^ 2 ∂μ = 0 := by
      have (x : E) : u x ^ 2 = u 0 * u x := by rw [Subsingleton.elim x 0, sq]
      simp only [this]
      rw [integral_const_mul, hu0, mul_zero]
    rw [hsq]
    positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine (setIntegral_sq_le_add_mul_measureReal hK hKc hu hu0
    (show 0 < ε / (μ.real K + 1) by positivity)).trans ?_
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **The Payne–Weinberger inequality** for `C¹` functions. On a bounded convex set `s`, the
integral of the squared deviation of `u` from its mean is at most `(diam s / π)²` times the integral
of `‖Du‖²`. -/
theorem setIntegral_sub_setAverage_sq_le_of_convex {s : Set E} (hs : Convex ℝ s)
    (hb : Bornology.IsBounded s) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in s, (u x - ⨍ y in s, u y ∂μ) ^ 2 ∂μ ≤
      (diam s / Real.pi) ^ 2 * ∫ x in s, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  have hK := hb.isCompact_closure
  have hfin : IsFiniteMeasure (μ.restrict (closure s)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  rw [← Measure.restrict_congr_set (closure_ae_eq_of_null_frontier (hs.addHaar_frontier μ)),
    ← diam_closure s]
  simpa only [fderiv_sub_const] using setIntegral_sq_le_of_setIntegral_eq_zero (μ := μ) hK
    hs.closure (hu.sub contDiff_const) (integral_sub_average (μ.restrict (closure s)) u)

/-! ### The inequality on `W^{1,2}(Ω)` -/

/-- **The Payne–Weinberger inequality.** On a bounded convex open subset `Ω` of a Euclidean space,
the `L²` distance of `u ∈ W^{1,2}(Ω)` from its mean is at most `diam Ω / π` times the `L²` norm of
its weak gradient. -/
theorem W1p.eLpNorm_value_sub_setAverage_le_diam_div_pi {Ω : Opens E} (hΩ : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (u : W1p μ Ω 2) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in Ω, W1p.value u y ∂μ) 2 (μ.restrict Ω) ≤
      ENNReal.ofReal (diam (Ω : Set E) / Real.pi) * ‖W1p.gradient u‖ₑ := by
  have hfin : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hC : 0 ≤ diam (Ω : Set E) / Real.pi := by positivity
  suffices h : ‖W1p.value u - Lp.const 2 (μ.restrict (Ω : Set E)) (⨍ y in Ω, W1p.value u y ∂μ)‖ ≤
      diam (Ω : Set E) / Real.pi * ‖W1p.gradient u‖ by
    rw [eLpNorm_sub_const_eq_enorm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h
  -- Both sides are continuous in `u`, so test functions of the whole space suffice.
  have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_convex (mu := μ) (p := 2)
    ENNReal.ofNat_ne_top 1 hΩ
  simp only [Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one] at hdense
  refine hdense.induction_on (p := fun w : W1p μ Ω 2 ↦
    ‖W1p.value w - Lp.const 2 (μ.restrict (Ω : Set E)) (⨍ y in Ω, W1p.value w y ∂μ)‖ ≤
      diam (Ω : Set E) / Real.pi * ‖W1p.gradient w‖) u (isClosed_le ?_ ?_) fun φ ↦ ?_
  · exact (W1p.value.continuous.sub ((Lp.constL 2 (μ.restrict (Ω : Set E)) ℝ).continuous.comp
      (W1p.continuous_setAverage_value subset_rfl))).norm
  · exact continuous_const.mul W1p.gradient.continuous.norm
  · set w := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ μ ⊤ 2 φ)
    have hval : W1p.value w =ᵐ[μ.restrict Ω] φ := W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
    have hgrad : W1p.gradient w =ᵐ[μ.restrict Ω] ∇ (φ : E → ℝ) :=
      W1p.gradient_restrictL_ofTestFunctionₗ_ae le_top φ
    have havg : ⨍ y in Ω, W1p.value w y ∂μ = ⨍ y in Ω, φ y ∂μ := average_congr hval
    have hsq := setIntegral_sub_setAverage_sq_le_of_convex (μ := μ) hΩ hb
      (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 (φ : E → ℝ))
    change ‖W1p.value w - Lp.const 2 (μ.restrict (Ω : Set E)) (⨍ y in Ω, W1p.value w y ∂μ)‖ ≤
      diam (Ω : Set E) / Real.pi * ‖W1p.gradient w‖
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
      ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, havg]
    refine (integral_congr_ae ?_).trans_le (hsq.trans_eq (congrArg _ (integral_congr_ae ?_)))
    · filter_upwards [Lp.coeFn_sub_const (W1p.value w) (⨍ y in Ω, φ y ∂μ), hval] with x h1 h2
      rw [h1, h2, Real.norm_eq_abs, sq_abs]
    · filter_upwards [hgrad] with x hx
      rw [hx, norm_gradient_eq_norm_fderiv]

/-- On a bounded convex open subset `Ω` of a Euclidean space, the integral of the product of
`u ∈ W^{1,2}(Ω)` and a square-integrable function `r` of mean zero is at most `diam Ω / π` times
the product of the `L²` norms of `r` and of the weak gradient of `u`. -/
theorem W1p.abs_setIntegral_mul_value_le_of_setIntegral_eq_zero {Ω : Opens E}
    (hΩ : Convex ℝ (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (u : W1p μ Ω 2) {r : E → ℝ}
    (hr : MemLp r 2 (μ.restrict Ω)) (hr0 : ∫ x in Ω, r x ∂μ = 0) :
    |∫ x in Ω, r x * W1p.value u x ∂μ| ≤
      diam (Ω : Set E) / Real.pi * √(∫ x in Ω, r x ^ 2 ∂μ) * ‖W1p.gradient u‖ := by
  have hfin : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hC : 0 ≤ diam (Ω : Set E) / Real.pi := by positivity
  set c := ⨍ y in Ω, W1p.value u y ∂μ
  have hPW : ‖W1p.value u - Lp.const 2 (μ.restrict (Ω : Set E)) c‖ ≤
      diam (Ω : Set E) / Real.pi * ‖W1p.gradient u‖ := by
    have h := W1p.eLpNorm_value_sub_setAverage_le_diam_div_pi hΩ hb u
    rwa [eLpNorm_sub_const_eq_enorm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hrn : ‖hr.toLp r‖ = √(∫ x in Ω, r x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hr.norm_toLp_sq]
    simp only [Real.norm_eq_abs, sq_abs]
  -- Since `r` has mean zero, subtracting the mean of `u` does not change the integral.
  have hinner : ∫ x in Ω, r x * W1p.value u x ∂μ =
      ⟪hr.toLp r, W1p.value u - Lp.const 2 (μ.restrict (Ω : Set E)) c⟫_ℝ := by
    have hprod : Integrable (fun x ↦ r x * W1p.value u x) (μ.restrict Ω) :=
      hr.integrable_mul (Lp.memLp _)
    calc ∫ x in Ω, r x * W1p.value u x ∂μ
        = ∫ x in Ω, (r x * W1p.value u x - r x * c) ∂μ := by
          rw [integral_sub hprod ((hr.integrable one_le_two).mul_const c), integral_mul_const, hr0,
            zero_mul, sub_zero]
      _ = _ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hr.coeFn_toLp, Lp.coeFn_sub_const (W1p.value u) c] with x h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial]
          ring
  rw [hinner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hrn, mul_right_comm, mul_comm (_ * _)]
  gcongr

end TauCeti
