/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.Analysis.Inequalities.Hardy.Strict
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Hardy's inequality with power weights in a finite-dimensional space

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure,
`p ≥ 1` and `s` real. For a `C¹` function `u` on `E`, valued in a real normed space, which
either has compact support, when `p < n + s`, or vanishes at the origin, when `p > n + s`,

`∫ ‖u(x)‖^p ‖x‖^(s - p) dx ≤ (p / |n + s - p|)^p ∫ ‖Du(x)‖^p ‖x‖^s dx`,

as extended integrals. For `s = 0` and `1 < p < n` this is the classical Hardy inequality
`∫ ‖u‖^p / ‖x‖^p ≤ (p / (n - p))^p ∫ ‖Du‖^p`. For `p > 1`, `n ≥ 1` and nonzero compactly
supported `u` (vanishing near the origin when `p > n + s`) the inequality is strict, so the best
constant is never attained. For `p = 2` and `n ≥ 3`, we also give the
real-valued inequality with the constant on the left. In dimension at most two the inverse-square
integral diverges whenever the function is continuous and nonzero at the origin.

## Main results

* `TauCeti.hardy_fderiv_rpow_weight_le`: Hardy's inequality with power weights. Its constant is
  best possible in an inner product space (`TauCeti.hardy_fderiv_rpow_weight_sharp`, in the
  module `TauCeti.Analysis.Inequalities.Hardy.Euclidean.Sharp`).
* `TauCeti.hardy_fderiv_rpow_weight_lt`: for `p > 1` the inequality is strict for every nonzero
  compactly supported `u`.
* `TauCeti.ofReal_mul_lintegral_inv_enorm_sq_mul_sq_le`: Hardy's inequality in dimension `n ≥ 3`.
* `TauCeti.lintegral_inv_enorm_sq_mul_sq_eq_top`: `∫ |x|⁻² ζ² = ∞` in dimension at most two
  when `ζ(0) ≠ 0`.

## Method

In polar coordinates `x = r ω`
(`TauCeti.lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi`) the two
sides become integrals over the unit sphere of the radial integrals
`∫₀^∞ g^p r^(n - 1 + s - p) dr` and `∫₀^∞ f^p r^(n - 1 + s) dr`, with `g(r) = ‖u(r ω)‖` and
`f(r) = ‖Du(r ω)‖`. The fundamental theorem of calculus along the ray bounds `g(r)` by
`∫ᵣ^∞ f` in the first case and by `∫₀ʳ f` in the second, and the one-dimensional weighted Hardy
inequalities with `ε = (n - 1 + s)/p` (`TauCeti.hardy_tail_rpow_weight_le` and
`TauCeti.hardy_rpow_weight_le`) bound each ray. In dimension `0` the left side vanishes.

For strictness, the directions `ω` along which `u` does not vanish identically form a nonempty
open subset of the sphere, which has positive surface measure. On each such ray `f` is not almost
everywhere zero, and its weighted integral is finite because `Du` is bounded with compact support
and either `n - 1 + s > 0` or `Du` vanishes near the origin, so the strict one-dimensional
inequalities (`TauCeti.hardy_tail_rpow_weight_lt` and `TauCeti.hardy_rpow_weight_lt`) apply.
Integrating over the sphere, `MeasureTheory.lintegral_strict_mono_of_ae_le_of_ae_lt_on` gives a
strict inequality.

## References

* A. Bazan and W. Neves, *The Hardy and Caffarelli–Kohn–Nirenberg inequalities revisited*,
  arXiv:1007.2005v1, 2010, Theorems 2.1 and 2.2 and Lemma 3.1.
* R. L. Frank, *Sobolev inequalities and uncertainty principles in mathematical physics, part I*,
  lecture notes, LMU Munich, 2011, Theorem 1.4, where strictness is stated for `p = 2` and
  `s = 0`.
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

/-- If `f` has nonzero integral over some subset of `(0, ∞)`, then for `p > 0` the
power-weighted integral `∫_{(0, ∞)} f^p t^b` is nonzero. -/
private theorem lintegral_Ioi_rpow_mul_ofReal_rpow_ne_zero {f : ℝ → ℝ≥0∞} {p b : ℝ} (hp : 0 < p)
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) {S : Set ℝ} (hS : S ⊆ Ioi 0)
    (hS0 : ∫⁻ t in S, f t ≠ 0) :
    ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ b) ≠ 0 := by
  intro h
  refine hS0 ?_
  have hm : AEMeasurable (fun t ↦ f t ^ p * ENNReal.ofReal (t ^ b)) (volume.restrict (Ioi 0)) :=
    (hf.pow_const p).mul (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
  have h0 : f =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hm).1 h, ae_restrict_mem measurableSet_Ioi]
      with t ht (htpos : 0 < t)
    have hw : ENNReal.ofReal (t ^ b) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos htpos _)).ne'
    exact (ENNReal.rpow_eq_zero_iff_of_pos hp).1 ((mul_eq_zero.1 ht).resolve_right hw)
  rw [lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hS h0)]
  simp

/-- **Hardy's inequality on a ray.** With the radial weights of polar coordinates, the bound on
the ray through a unit vector `ω`; for `p > 1` it is strict when the right side is finite and `u`
does not vanish on the whole open ray. -/
private theorem hardy_ray {p s : ℝ} (hp : 1 ≤ p) (hu : ContDiff ℝ 1 u) {ω : E} (hω : ‖ω‖ = 1)
    (h : (p < finrank ℝ E + s ∧ HasCompactSupport u) ∨ (finrank ℝ E + s < p ∧ u 0 = 0)) :
    (∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + (s - p))) ≤
      ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) *
        ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ ^ p *
          ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s))) ∧
    (1 < p → (∃ r > (0 : ℝ), u (r • ω) ≠ 0) →
      ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ ^ p *
          ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s)) ≠ ⊤ →
      ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + (s - p))) <
        ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) *
          ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ ^ p *
            ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f : ℝ → ℝ≥0∞ := fun t ↦ ‖fderiv ℝ u (t • ω)‖ₑ
  have hfm : AEMeasurable f (volume.restrict (Ioi 0)) :=
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).eNorm
      |>.measurable.aemeasurable
  set ε := ((finrank ℝ E : ℝ) - 1 + s) / p with hε_def
  have he1 : p * (ε - 1) = (finrank ℝ E : ℝ) - 1 + (s - p) := by rw [hε_def]; field_simp; ring
  have he2 : ε * p = (finrank ℝ E : ℝ) - 1 + s := by rw [hε_def]; field_simp
  rw [← he1, ← he2]
  rcases h with ⟨hps, hc⟩ | ⟨hps, h0⟩
  · have hε : ε - 1 + p⁻¹ = |finrank ℝ E + s - p| / p := by
      rw [abs_of_pos (by linarith), hε_def]; field_simp; ring
    have hpos : 1 - p⁻¹ < ε := by
      linarith [div_pos (abs_pos.2 (by linarith : finrank ℝ E + s - p ≠ 0)) hp0]
    have hC : ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) =
        ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) := by
      rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]
    have hg (r : ℝ) : ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ici r, f t :=
      enorm_apply_smul_le_lintegral_Ici hu hc hω r
    have hL : ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        ∫⁻ r in Ioi 0, (∫⁻ t in Ici r, f t) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      lintegral_mono fun r ↦ by gcongr; exact hg r
    rw [← hC]
    refine ⟨hL.trans (hardy_tail_rpow_weight_le hp hpos hfm), fun hp1 ⟨r, hr, hr0⟩ hfin ↦
      hL.trans_lt (hardy_tail_rpow_weight_lt hp1 hpos hfm
        (lintegral_Ioi_rpow_mul_ofReal_rpow_ne_zero hp0 hfm (Ici_subset_Ioi.2 hr) ?_) hfin)⟩
    exact ((pos_iff_ne_zero.2 (eNorm_ne_zero.2 hr0)).trans_le (hg r)).ne'
  · have hε : 1 - p⁻¹ - ε = |finrank ℝ E + s - p| / p := by
      rw [abs_of_neg (by linarith), hε_def]; field_simp; ring
    have hpos : ε < 1 - p⁻¹ := by
      linarith [div_pos (abs_pos.2 (by linarith : finrank ℝ E + s - p ≠ 0)) hp0]
    have hC : ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) =
        ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) := by
      rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]
    have hg {r : ℝ} (hr : 0 < r) : ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ioc 0 r, f t :=
      enorm_apply_smul_le_lintegral_Ioc hu h0 hω hr.le
    have hL : ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        ∫⁻ r in Ioi 0, (∫⁻ t in Ioc 0 r, f t) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ by gcongr; exact hg hr
    rw [← hC]
    refine ⟨hL.trans (hardy_rpow_weight_le hp hpos hfm), fun hp1 ⟨r, hr, hr0⟩ hfin ↦
      hL.trans_lt (hardy_rpow_weight_lt hp1 hpos hfm
        (lintegral_Ioi_rpow_mul_ofReal_rpow_ne_zero hp0 hfm (S := Ioc 0 r) Ioc_subset_Ioi_self ?_)
        hfin)⟩
    exact ((pos_iff_ne_zero.2 (eNorm_ne_zero.2 hr0)).trans_le (hg hr)).ne'

/-- Along the rays from the origin, the weighted integrals of `‖Du‖^p` are bounded uniformly in
the direction, when `u` is compactly supported and either the radial exponent is nonnegative or
`u` vanishes near the origin. -/
private theorem exists_forall_lintegral_ray_fderiv_le {p a : ℝ} (hp : 0 < p)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (h : 0 ≤ a ∨ (0 : E) ∉ tsupport u) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ ω : E, ‖ω‖ = 1 →
      ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ a) ≤ K := by
  obtain ⟨M, hM⟩ := (hu.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  -- the radii along which `Du` may be nonzero lie in `[δ, R]`, where `r ^ a` is continuous
  obtain ⟨δ, hδ, hδa⟩ : ∃ δ : ℝ, (∀ x : E, ‖x‖ < δ → x ∉ tsupport u) ∧
      ∀ r ∈ Icc δ R, r ≠ 0 ∨ 0 ≤ a := by
    rcases h with ha | h0
    · exact ⟨0, fun x hx ↦ absurd hx (norm_nonneg x).not_gt, fun _ _ ↦ Or.inr ha⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport u).isOpen_compl 0 h0
      exact ⟨δ, fun x hx ↦ hball (mem_ball_zero_iff.2 hx),
        fun r hr ↦ Or.inl (hδ.trans_le hr.1).ne'⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_id.rpow_const hδa)
  refine ⟨ENNReal.ofReal M ^ p * ENNReal.ofReal B * volume (Icc δ R),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) measure_Icc_lt_top.ne, fun ω hω ↦ ?_⟩
  set c := ENNReal.ofReal M ^ p * ENNReal.ofReal B with hcdef
  calc _ ≤ ∫⁻ r in Ioi 0, (Icc δ R).indicator (fun _ ↦ c) r :=
        setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    _ ≤ ∫⁻ r, (Icc δ R).indicator (fun _ ↦ c) r := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_indicator_const measurableSet_Icc _
  have hnorm : ‖r • ω‖ = r := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
  by_cases hrs : r ∈ Icc δ R
  · rw [indicator_of_mem hrs, hcdef]
    gcongr
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM _)
    · exact (Real.le_norm_self _).trans (hB r hrs)
  · have hzero : fderiv ℝ u (r • ω) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hrs <| by
      have hm' := tsupport_fderiv_subset ℝ hm
      refine ⟨not_lt.1 fun hlt ↦ hδ _ (by rwa [hnorm]) hm', ?_⟩
      simpa [hnorm] using mem_closedBall_zero_iff.1 (hR hm')
    rw [indicator_of_notMem hrs, hzero, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hp, zero_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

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
  rw [lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
      (hu.continuous.eNorm.measurable.pow_const p),
    lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
      ((hu.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const p),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω ↦ (hardy_ray hp hu (norm_eq_of_mem_sphere ω) h).1

/-- **Hardy's inequality with power weights is strict.** Let `E` be a nontrivial
finite-dimensional real normed space of dimension `n` with an additive Haar measure, `p > 1` and
`s` real. For a nonzero compactly supported `C¹` function `u`, with `p < n + s`, or with
`p > n + s` and `u` vanishing near the origin,
`∫ ‖u‖^p ‖x‖^(s - p) < (p / |n + s - p|)^p ∫ ‖Du‖^p ‖x‖^s`. -/
theorem hardy_fderiv_rpow_weight_lt [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hu0 : u ≠ 0)
    (h : p < finrank ℝ E + s ∨ (finrank ℝ E + s < p ∧ (0 : E) ∉ tsupport u)) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ <
      ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hray (ω : sphere (0 : E) 1) := hardy_ray hp.le hu (norm_eq_of_mem_sphere ω)
    (h.imp (⟨·, hc⟩) fun h ↦ ⟨h.1, image_eq_zero_of_notMem_tsupport h.2⟩)
  -- the integrals of `‖Du‖^p` along the rays are bounded uniformly in the direction
  obtain ⟨K, hK, hRK⟩ := exists_forall_lintegral_ray_fderiv_le
    (a := (finrank ℝ E : ℝ) - 1 + s) hp0 hu hc (h.imp (fun h ↦ by linarith) And.right)
  -- the directions along which `u` does not vanish identically form a nonempty open set
  set U : Set (sphere (0 : E) 1) := ⋃ r ∈ Ioi (0 : ℝ), {ω | u (r • (ω : E)) ≠ 0}
  have hUo : IsOpen U := isOpen_biUnion fun r _ ↦ isOpen_ne_fun
    (hu.continuous.comp (continuous_const.smul continuous_subtypeVal)) continuous_const
  have hUne : U.Nonempty := by
    obtain ⟨y, hy, hy0⟩ : ∃ y : E, u y ≠ 0 ∧ y ≠ 0 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hu0
      by_cases hx0 : x = 0
      · -- `u` does not vanish at the origin, hence at nearby nonzero points
        subst hx0
        exact ((((hu.continuous.tendsto 0).eventually_ne hx).filter_mono
          (nhdsWithin_le_nhds (s := {(0 : E)}ᶜ))).and
          self_mem_nhdsWithin).exists
      · exact ⟨x, hx, hx0⟩
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
    refine ⟨⟨‖y‖⁻¹ • y, ?_⟩, mem_iUnion₂.2 ⟨‖y‖, norm_pos_iff.2 hy0, ?_⟩⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy']
    · simpa [smul_smul, mul_inv_cancel₀ hy'] using hy
  rw [lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
      (hu.continuous.eNorm.measurable.pow_const p),
    lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
      ((hu.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const p),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on ?_ ?_ (ae_of_all _ fun ω ↦ (hray ω).1)
    (hUo.measure_ne_zero _ hUne) (ae_of_all _ fun ω hω ↦ (hray ω).2 hp (by simpa [U] using hω)
      (ne_top_of_le_ne_top hK (hRK _ (norm_eq_of_mem_sphere ω))))
  · refine (Measurable.const_mul ?_ _).aemeasurable
    refine Measurable.lintegral_prod_right (f := fun (ω : sphere (0 : E) 1) (r : ℝ) ↦
      ‖fderiv ℝ u (r • (ω : E))‖ₑ ^ p * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s))) ?_
    have hm : Measurable fun q : sphere (0 : E) 1 × ℝ ↦ q.2 • (q.1 : E) := by fun_prop
    exact ((hu.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const p |>.comp hm).mul
      (measurable_snd.pow_const _).ennreal_ofReal
  · -- the left side is finite, since the ray integrals on the right are bounded
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦
      (hray ω).1.trans
        (mul_le_mul_of_nonneg_left (hRK _ (norm_eq_of_mem_sphere ω)) zero_le))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) (measure_ne_top _ _)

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
  refine LowerSemicontinuousAt.lintegral_mul_eq_top (b := (0 : E))
    (ENNReal.continuous_ofReal.continuousAt.comp (hζ.pow 2)).lowerSemicontinuousAt
    (ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero h0)).ne' fun S hS ↦ ?_
  have hs : (-2 : ℝ) ≤ -(finrank ℝ E : ℝ) := by
    have : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hn
    linarith
  have h := setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (mu := μ) hs
    (mem_interior_iff_mem_nhds.2 hS)
  simpa only [zero_sub, eNorm_neg, ENNReal.rpow_neg, ENNReal.rpow_two, ENNReal.inv_pow] using h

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
