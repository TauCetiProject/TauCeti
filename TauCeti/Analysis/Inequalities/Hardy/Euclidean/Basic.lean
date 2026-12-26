/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Hardy's inequality with power weights in a finite-dimensional space

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure,
`p ≥ 1` and `s` real. For a `C¹` function `u` on `E`, valued in a real normed space, which
either has compact support, when `p < n + s`, or vanishes at the origin, when `p > n + s`,

`∫ ‖u(x)‖^p ‖x‖^(s - p) dx ≤ (p / |n + s - p|)^p ∫ ‖Du(x)‖^p ‖x‖^s dx`,

as extended integrals. For `s = 0` and `1 < p < n` this is the classical Hardy inequality
`∫ ‖u‖^p / ‖x‖^p ≤ (p / (n - p))^p ∫ ‖Du‖^p`. For `p = 2` and `n ≥ 3`, we also give the
real-valued inequality with the constant on the left. In dimension at most two the inverse-square
integral diverges whenever the function is continuous and nonzero at the origin.

## Main results

* `TauCeti.hardy_fderiv_rpow_weight_le`: Hardy's inequality with power weights. Its constant is
  best possible in an inner product space (`TauCeti.hardy_fderiv_rpow_weight_sharp`, in the
  module `TauCeti.Analysis.Inequalities.Hardy.Euclidean.Sharp`).
* `TauCeti.ofReal_mul_lintegral_inv_enorm_sq_mul_sq_le`: Hardy's inequality in dimension `n ≥ 3`.
* `TauCeti.lintegral_inv_enorm_sq_mul_sq_eq_top`: `∫ |x|⁻² ζ² = ∞` in dimension at most two
  when `ζ(0) ≠ 0`.

## Method

In polar coordinates `x = r ω` (`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`) the two
sides become integrals over the unit sphere of the radial integrals
`∫₀^∞ g^p r^(n - 1 + s - p) dr` and `∫₀^∞ f^p r^(n - 1 + s) dr`, with `g(r) = ‖u(r ω)‖` and
`f(r) = ‖Du(r ω)‖`. The fundamental theorem of calculus along the ray bounds `g(r)` by
`∫ᵣ^∞ f` in the first case and by `∫₀ʳ f` in the second, and the one-dimensional weighted Hardy
inequalities with `ε = (n - 1 + s)/p` (`TauCeti.hardy_tail_rpow_weight_le` and
`TauCeti.hardy_rpow_weight_le`) bound each ray. In dimension `0` the left side vanishes.

## References

* A. Bazan and W. Neves, *The Hardy and Caffarelli–Kohn–Nirenberg inequalities revisited*,
  arXiv:1007.2005v1, 2010, Theorems 2.1 and 2.2 and Lemma 3.1.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 330.
* O. Chodosh, *Introduction to minimal surfaces*, Proposition 26.1.
-/

public section

noncomputable section

open MeasureTheory Set Metric Module
open scoped ENNReal Topology

namespace TauCeti

section PowerWeights

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : E → F}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The reduction to rays: a bound on every ray, with the radial weights of polar coordinates,
gives Hardy's inequality. -/
private theorem hardy_of_forall_ray [Nontrivial E] {p s C : ℝ} (hu : ContDiff ℝ 1 u)
    (hray : ∀ ω : E, ‖ω‖ = 1 →
      ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s - p)) ≤
        ENNReal.ofReal C * ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ ^ p *
          ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s))) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ ≤
      ENNReal.ofReal C * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  have hcast : ((finrank ℝ E - 1 : ℕ) : ℝ) = finrank ℝ E - 1 := by
    rw [Nat.cast_sub finrank_pos, Nat.cast_one]
  have hL : Measurable fun x : E ↦ ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) :=
    (hu.continuous.eNorm.measurable.pow_const p).mul
      (measurable_norm.pow_const _).ennreal_ofReal
  have hR : Measurable fun x : E ↦ ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) :=
    ((hu.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const p).mul
      (measurable_norm.pow_const _).ennreal_ofReal
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi hL,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi hR,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  have hω := norm_eq_of_mem_sphere ω
  have hweight {r : ℝ} (hr : 0 < r) (A : ℝ≥0∞) (a : ℝ) :
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * (A * ENNReal.ofReal (‖r • (ω : E)‖ ^ a)) =
        A * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + a)) := by
    have hnorm : ‖r • (ω : E)‖ = r := by simp [norm_smul, hω, Real.norm_of_nonneg hr.le]
    rw [hnorm, mul_left_comm, ← Real.rpow_natCast, ← ENNReal.ofReal_rpow_add hr, hcast]
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
    ((hray ω hω).trans_eq (congrArg _ (setLIntegral_congr_fun measurableSet_Ioi
      fun r (hr : 0 < r) ↦ ?_)))
  · rw [hweight hr, ← add_sub_assoc]
  · exact (hweight hr _ s).symm

/-- **Hardy's inequality with power weights.** Let `E` be a finite-dimensional real normed space
of dimension `n` with an additive Haar measure, `p ≥ 1` and `s` real. For a `C¹` function `u`,
either compactly supported with `p < n + s`, or vanishing at the origin with `p > n + s`,
`∫ ‖u‖^p ‖x‖^(s - p) ≤ (p / |n + s - p|)^p ∫ ‖Du‖^p ‖x‖^s`, as extended integrals. -/
theorem hardy_fderiv_rpow_weight_le {p s : ℝ} (hp : 1 ≤ p) (hu : ContDiff ℝ 1 u)
    (h : (p < finrank ℝ E + s ∧ HasCompactSupport u) ∨ (finrank ℝ E + s < p ∧ u 0 = 0)) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ ≤
      ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension `0` the left side vanishes
    refine le_of_eq_of_le ((lintegral_congr fun x ↦ ?_).trans lintegral_zero) zero_le
    rw [Subsingleton.elim x 0, norm_zero]
    rcases h with ⟨hps, -⟩ | ⟨-, h0⟩
    · rw [finrank_zero_of_subsingleton, Nat.cast_zero, zero_add] at hps
      rw [Real.zero_rpow (sub_pos.2 hps).ne', ENNReal.ofReal_zero, mul_zero]
    · rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, zero_mul]
  have hfm (ω : E) : AEMeasurable (fun t : ℝ ↦ ‖fderiv ℝ u (t • ω)‖ₑ) (volume.restrict (Ioi 0)) :=
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).eNorm
      |>.measurable.aemeasurable
  refine hardy_of_forall_ray hu fun ω hω ↦ ?_
  set ε := ((finrank ℝ E : ℝ) - 1 + s) / p with hε_def
  have he1 : p * (ε - 1) = (finrank ℝ E : ℝ) - 1 + s - p := by
    rw [hε_def]; field_simp
  have he2 : ε * p = (finrank ℝ E : ℝ) - 1 + s := by
    rw [hε_def]; field_simp
  rw [← he1, ← he2]
  rcases h with ⟨hps, hc⟩ | ⟨hps, h0⟩
  · have hε : ε - 1 + p⁻¹ = |finrank ℝ E + s - p| / p := by
      rw [abs_of_pos (by linarith), hε_def]
      field_simp
      ring
    have hg : ∀ r, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        (∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω)‖ₑ) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      fun r ↦ by gcongr; exact enorm_apply_smul_le_lintegral_Ici hu hc hω r
    have hpos : 1 - p⁻¹ < ε := by
      have : 0 < |finrank ℝ E + s - p| / p := div_pos (abs_pos.2 (by linarith)) hp0
      linarith
    refine (lintegral_mono hg).trans ((hardy_tail_rpow_weight_le hp hpos (hfm ω)).trans_eq ?_)
    rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]
  · have hε : 1 - p⁻¹ - ε = |finrank ℝ E + s - p| / p := by
      rw [abs_of_neg (by linarith), hε_def]
      field_simp
      ring
    have hg : ∀ r ∈ Ioi (0 : ℝ), ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        (∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      fun r hr ↦ by gcongr; exact enorm_apply_smul_le_lintegral_Ioc hu h0 hω (le_of_lt hr)
    have hpos : ε < 1 - p⁻¹ := by
      have : 0 < |finrank ℝ E + s - p| / p := div_pos (abs_pos.2 (by linarith)) hp0
      linarith
    refine (setLIntegral_mono' measurableSet_Ioi hg).trans
      ((hardy_rpow_weight_le hp hpos (hfm ω)).trans_eq ?_)
    rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]

end PowerWeights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Hardy's inequality in `ℝⁿ`, `n ≥ 3`.** For a compactly supported `C¹` function `ζ` on a
finite-dimensional real normed space of dimension `n ≥ 3` and an additive Haar measure,
`((n - 2) / 2)² ∫ |x|⁻² ζ² ≤ ∫ |Dζ|²`, as extended integrals. -/
theorem ofReal_mul_lintegral_inv_enorm_sq_mul_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 3 ≤ finrank ℝ E) {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) :
    ENNReal.ofReal ((((finrank ℝ E : ℝ) - 2) / 2) ^ 2) *
        ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ζ x‖ ^ 2) ∂μ := by
  have hd : 0 < finrank ℝ E := by omega
  have : FiniteDimensional ℝ E := .of_finrank_pos hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have h := hardy_fderiv_rpow_weight_le (μ := μ) (p := 2) (s := 0) one_le_two hζ
    (.inl ⟨by linarith, hc⟩)
  have hL : ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ =
      ∫⁻ x, ‖ζ x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ ((0 : ℝ) - 2)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    have hweight : ENNReal.ofReal (‖x‖ ^ (-2 : ℝ)) = ‖x‖ₑ⁻¹ ^ 2 := by
      rw [← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx), ofReal_norm, ENNReal.rpow_neg,
        ENNReal.rpow_two, ENNReal.inv_pow]
    have hsquare : ‖ζ x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (ζ x ^ 2) := by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
    rw [zero_sub, hweight, hsquare, mul_comm]
  have hR : ∫⁻ x, ‖fderiv ℝ ζ x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ζ x‖ ^ 2) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.rpow_two, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  have hC : (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * (2 / |(finrank ℝ E : ℝ) + 0 - 2|) ^ (2 : ℝ) =
      1 := by
    have h2 : (0 : ℝ) < finrank ℝ E - 2 := by linarith
    rw [add_zero, abs_of_pos h2, Real.rpow_two]
    field_simp
  rw [hL, ← hR]
  calc _ ≤ ENNReal.ofReal ((((finrank ℝ E : ℝ) - 2) / 2) ^ 2) *
        (ENNReal.ofReal ((2 / |(finrank ℝ E : ℝ) + 0 - 2|) ^ (2 : ℝ)) *
          ∫⁻ x, ‖fderiv ℝ ζ x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) ∂μ) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hC, ENNReal.ofReal_one,
      one_mul]

private theorem lintegral_inv_enorm_sq_mul_sq_eq_top_of_nontrivial
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ E ≤ 2) {ζ : E → ℝ} (hζ : ContinuousAt ζ 0) (h0 : ζ 0 ≠ 0) :
    ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ = ∞ := by
  set c : ℝ := ζ 0 ^ 2 / 4 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ x ∈ ball (0 : E) δ, c ≤ ζ x ^ 2 := by
    have hlim : Filter.Tendsto (fun x ↦ ζ x ^ 2) (𝓝 0) (𝓝 (ζ 0 ^ 2)) := (hζ.pow 2).tendsto
    have hlt : c < ζ 0 ^ 2 := by rw [hc_def]; linarith [pow_pos (abs_pos.2 h0) 2, sq_abs (ζ 0)]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hlim.eventually (lt_mem_nhds hlt))
    exact ⟨δ, hδ, fun x hx ↦ (h x hx).le⟩
  have hkernel : ∫⁻ x in ball (0 : E) δ, ‖x‖ₑ⁻¹ ^ 2 ∂μ = ∞ := by
    have hs : (-2 : ℝ) ≤ -(finrank ℝ E : ℝ) := by
      have : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hn
      linarith
    have h := setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (mu := μ)
      (Ω := ball (0 : E) δ) (x := 0) hs (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hδ)
    simpa only [zero_sub, eNorm_neg, ENNReal.rpow_neg, ENNReal.rpow_two, ENNReal.inv_pow] using h
  have htop : ∫⁻ x in ball (0 : E) δ, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal c ∂μ = ∞ := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hkernel,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hc).ne']
  refine eq_top_mono ?_ htop
  exact (setLIntegral_mono' measurableSet_ball fun x hx ↦
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hball x hx))).trans
      (setLIntegral_le_lintegral _ _)

omit [Nontrivial E] in
/-- **Divergence of the inverse-square integral in dimension at most two.** If `ζ` is
continuous at the origin with `ζ 0 ≠ 0`, then `∫ |x|⁻² ζ² = ∞` in a space of dimension
at most two. -/
theorem lintegral_inv_enorm_sq_mul_sq_eq_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ E ≤ 2) {ζ : E → ℝ} (hζ : ContinuousAt ζ 0) (h0 : ζ 0 ≠ 0) :
    ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ = ∞ := by
  by_cases hE : Nontrivial E
  · exact lintegral_inv_enorm_sq_mul_sq_eq_top_of_nontrivial μ hn hζ h0
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hpos : 0 < ENNReal.ofReal (ζ 0 ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero h0)
    have heq : ∀ x : E, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) = ∞ := by
      intro x
      rw [Subsingleton.elim x 0]
      simp [hpos.ne']
    simpa only [heq, lintegral_const] using
      ENNReal.top_mul (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))

end TauCeti
