/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Lebesgue.Periodic
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Regular.Image

/-!
# Projections of positive length

Almost every projection of a set `A` in the Euclidean plane that is large enough, of nonzero
`1`-capacity or, for σ-compact `A`, of Hausdorff dimension greater than `1`, has positive length.
The quantitative form is **Mattila's inequality**: if `μ` is a probability measure carried by `A`,
then

`∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' A))⁻¹ ≤ energy 1 μ`.

By the Cauchy–Schwarz inequality it bounds the **Favard length** of `A`, the integral of the lengths
of its projections over the directions `θ ∈ [0, π)`, from below by `π ^ 2` times the `1`-capacity.

The constants are sharp: the closed unit disk carries a probability measure of `1`-energy `π / 2`,
of density `(2 π √(1 - |x| ^ 2))⁻¹`, and all its projections have length `2`, so that both
inequalities are equalities.

## The proof of Mattila's inequality

By inner regularity of the capacity, `A` may be taken to be compact. Fix a direction `θ` and a width
`w > 0`, and let `ν` be the projection of `μ`. The function `t ↦ ν [t, t + w]` has integral `w` and
vanishes outside the closed `w`-neighbourhood of `planeLineProj θ '' A`; the integral of its square
is `∫∫ (w - |s - t|)₊ dν dν`, the length of `[s - w, s] ∩ [t - w, t]` being `(w - |s - t|)₊`. By the
Cauchy–Schwarz inequality the reciprocal of the length of that neighbourhood is at most
`w ^ (-2) ∫∫ (w - |s - t|)₊ dν dν`. As `w → 0` the lengths of the neighbourhoods tend to the length
of the compact set `planeLineProj θ '' A`.

Integrate over `θ`, using Fatou's lemma and Tonelli's theorem. For points `x` and `y` at distance
`r > 0`, the integral of the kernel over the directions is
`w ^ (-2) ∫ (w - r |sin u|)₊ du` over `|u| ≤ π / 2`. The bound `(2 / π) |u| ≤ |sin u|` shows that it
is at most `(π / 2) / r` for every `w`, and `cos u ≤ (sin u) / u` that its upper limit as `w → 0` is
at most `1 / r`. If `μ` has finite `1`-energy, the reverse Fatou lemma gives the inequality.

Bishop and Peres instead bound the `L²` norm of the density of the projected measures, which exists
because their lower derivatives are integrable. The argument above needs neither the density nor a
differentiation theorem.

## Main results

* `TauCeti.setLIntegral_inv_volume_image_planeLineProj_le`: Mattila's inequality.
* `TauCeti.ae_volume_image_planeLineProj_pos`: a set of nonzero `1`-capacity has projections of
  positive length in almost every direction (Kaufman).
* `IsSigmaCompact.ae_volume_image_planeLineProj_pos`: so does a σ-compact set of Hausdorff dimension
  greater than `1` (Marstrand).
* `TauCeti.pi_sq_mul_capacity_le_setLIntegral_volume_image_planeLineProj`: Mattila's lower bound for
  the Favard length.
* `IsCompact.upperSemicontinuous_volume_image_planeLineProj` and
  `IsSigmaCompact.measurable_volume_image_planeLineProj`: the length of the projection as a function
  of the direction.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorems 3.5.3 and 3.5.4 and Lemma 3.5.5.
* M. Hochman, *Lectures on fractal geometry and dynamics*, notes of 27 June 2012, Theorem 7.6.
* R. Kaufman, *On Hausdorff dimension of projections*, Mathematika 15 (1968), 153–155.
* J. M. Marstrand, *Some fundamental geometrical properties of plane sets of fractional
  dimensions*, Proc. London Math. Soc. (3) 4 (1954), 257–302.
* P. Mattila, *Orthogonal projections, Riesz capacities, and Minkowski content*, Indiana Univ.
  Math. J. 39 (1990), 185–198.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Real Topology

namespace TauCeti

/-- The area under the tent `u ↦ (w - c |u|)₊` is `w ^ 2 / c`. -/
private theorem lintegral_ofReal_sub_mul_abs {w c : ℝ} (hw : 0 ≤ w) (hc : 0 < c) :
    ∫⁻ u, ENNReal.ofReal (w - c * |u|) = ENNReal.ofReal (w ^ 2 / c) := by
  have hwc : 0 ≤ w / c := by positivity
  have hcont : Continuous fun u : ℝ => w - c * |u| := by fun_prop
  have hmem (u : ℝ) : u ∈ Icc (-(w / c)) (w / c) ↔ 0 ≤ w - c * |u| := by
    rw [mem_Icc, ← abs_le, le_div_iff₀ hc, sub_nonneg, mul_comm]
  have hright : ∫ u in 0..(w / c), (w - c * |u|) = w ^ 2 / (2 * c) := by
    rw [intervalIntegral.integral_congr (g := fun u => w - c * u) fun u hu => by
      rw [uIcc_of_le hwc] at hu
      simp [abs_of_nonneg hu.1]]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hleft : ∫ u in (-(w / c))..0, (w - c * |u|) = ∫ u in 0..(w / c), (w - c * |u|) := by
    simpa using (intervalIntegral.integral_comp_neg (fun u => w - c * |u|) (a := 0)
      (b := w / c)).symm
  rw [← setLIntegral_eq_of_support_subset (s := Icc (-(w / c)) (w / c)) fun u hu =>
      (hmem u).2 (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hu)).le,
    ← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => (hmem u).1 hu)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), hleft, hright]
  congr 1
  field_simp
  norm_num

/-- If the graph of `u ↦ r |sin u|` lies above that of `c |u|` wherever it is below the height `w`,
then the integral of `(w - r |cos (θ - φ)|)₊` over the directions is at most the area `w ^ 2 / c` of
a tent. -/
private theorem setLIntegral_ofReal_sub_mul_abs_cos_le {w r c : ℝ} (φ : ℝ) (hw : 0 ≤ w)
    (hc : 0 < c)
    (h : ∀ u, |u| ≤ π / 2 → r * |Real.sin u| < w → c * |u| ≤ r * |Real.sin u|) :
    ∫⁻ θ in Ico 0 π, ENNReal.ofReal (w - r * |Real.cos (θ - φ)|) ≤
      ENNReal.ofReal (w ^ 2 / c) := by
  have hper : Periodic (fun θ => ENNReal.ofReal (w - r * |Real.cos (θ - φ)|)) π := fun θ => by
    simp [add_sub_right_comm, Real.cos_add_pi]
  have htr := (measurePreserving_add_right volume (φ + π / 2)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight (φ + π / 2))
    (fun θ => ENNReal.ofReal (w - r * |Real.cos (θ - φ)|)) (Ioc φ (φ + π))
  rw [setLIntegral_congr Ico_ae_eq_Ioc, ← zero_add π, hper.setLIntegral_Ioc_add_eq 0 φ, ← htr,
    ← lintegral_ofReal_sub_mul_abs hw hc]
  refine (setLIntegral_mono' (measurableSet_Ioc.preimage (measurable_add_const _))
    fun u hu => ENNReal.ofReal_le_ofReal_iff'.2 ?_).trans (setLIntegral_le_lintegral _ _)
  have hu' : |u| ≤ π / 2 := by
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  rw [show u + (φ + π / 2) - φ = u + π / 2 by ring, Real.cos_add_pi_div_two, abs_neg]
  rcases lt_or_ge (r * |Real.sin u|) w with hlt | hge
  · exact .inl (by linarith [h u hu' hlt])
  · exact .inr (by linarith)

/-- For a probability measure `ν` on the line carried by `J`, smoothing `ν` at scale `w` and the
Cauchy–Schwarz inequality bound the length of the `w`-neighbourhood of `J` from below by the
correlation integral of `ν` at scale `w`. -/
private theorem sq_ofReal_le_volume_cthickening_mul (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {J : Set ℝ} (hJ : ν Jᶜ = 0) {w : ℝ} (hw : 0 < w) :
    ENNReal.ofReal w ^ 2 ≤ volume (Metric.cthickening w J) *
      ∫⁻ p, ENNReal.ofReal (w - |p.1 - p.2|) ∂(ν.prod ν) := by
  set F : ℝ → ℝ → ℝ≥0∞ := fun t a => (Icc (a - w) a).indicator 1 t with hF
  have hFm : Measurable (uncurry F) := by
    have hs : MeasurableSet {q : ℝ × ℝ | q.2 - w ≤ q.1 ∧ q.1 ≤ q.2} :=
      (measurableSet_le (measurable_snd.sub_const w) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
    exact measurable_one.indicator hs
  have hFa (t : ℝ) : Measurable (F t) := hFm.comp measurable_prodMk_left
  -- the smoothed measure `∫⁻ a, F t a ∂ν = ν [t, t + w]` has total mass `w`
  have h1 : ∫⁻ t, ∫⁻ a, F t a ∂ν = ENNReal.ofReal w := by
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    simp [hF, lintegral_indicator_one measurableSet_Icc]
  -- and is supported in the `w`-neighbourhood of `J`
  have h2 (t : ℝ) (ht : ∫⁻ a, F t a ∂ν ≠ 0) : t ∈ Metric.cthickening w J := by
    by_contra hmem
    refine ht (lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hJ] with a ha
    refine indicator_of_notMem (fun hta => hmem ?_) _
    refine Metric.mem_cthickening_of_dist_le t a w J (not_notMem.1 ha) ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hta.1, hta.2]
  -- its square is a double integral of overlaps
  have h3 : ∫⁻ t, (∫⁻ a, F t a ∂ν) ^ 2 =
      ∫⁻ p, ENNReal.ofReal (w - |p.1 - p.2|) ∂(ν.prod ν) := by
    have hprod (t : ℝ) : (∫⁻ a, F t a ∂ν) ^ 2 = ∫⁻ p, F t p.1 * F t p.2 ∂(ν.prod ν) := by
      rw [lintegral_prod_mul (hFa t).aemeasurable (hFa t).aemeasurable, sq]
    simp_rw [hprod]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      have hoverlap : (fun t => F t p.1 * F t p.2) =
          (Icc (max (p.1 - w) (p.2 - w)) (min p.1 p.2)).indicator 1 := by
        rw [← Icc_inter_Icc, inter_indicator_one]
        rfl
      have := volume_Icc_max_min_add_add (p.1 - w) (p.2 - w) w
      rw [sub_add_cancel, sub_add_cancel, sub_sub_sub_cancel_right] at this
      rw [hoverlap, lintegral_indicator_one measurableSet_Icc, this]
    · exact ((hFm.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop)).mul
        (hFm.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop))).aemeasurable
  rw [← h1, ← h3]
  exact sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset (.of_forall h2) le_rfl

/-- A lower bound `c |u|` for `‖x - y‖ |sin u|` below height `w` bounds the overlap kernel of width
`w`, normalised and integrated over the directions, by `c⁻¹`. -/
private theorem setLIntegral_kernel_le_inv (x y : EuclideanSpace ℝ (Fin 2)) {w c : ℝ} (hw : 0 < w)
    (hc : 0 < c)
    (h : ∀ u, |u| ≤ π / 2 → ‖x - y‖ * |Real.sin u| < w → c * |u| ≤ ‖x - y‖ * |Real.sin u|) :
    (ENNReal.ofReal w ^ 2)⁻¹ * ∫⁻ θ in Ico 0 π,
      ENNReal.ofReal (w - |planeLineProj θ x - planeLineProj θ y|) ≤ (ENNReal.ofReal c)⁻¹ := by
  obtain ⟨φ, hφ⟩ := exists_planeLineProj_eq_norm_mul_cos (x - y)
  simp_rw [← map_sub, hφ, abs_mul, abs_norm]
  rw [mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ((setLIntegral_ofReal_sub_mul_abs_cos_le φ hw.le hc h).trans ?_)
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_pow hw.le, div_eq_mul_inv, mul_comm]

/-- The overlap kernel of width `w`, normalised and integrated over the directions, is at most
`(π / 2) |x - y|⁻¹`. -/
private theorem setLIntegral_kernel_le (x y : EuclideanSpace ℝ (Fin 2)) {w : ℝ} (hw : 0 < w) :
    (ENNReal.ofReal w ^ 2)⁻¹ * ∫⁻ θ in Ico 0 π,
      ENNReal.ofReal (w - |planeLineProj θ x - planeLineProj θ y|) ≤
      ENNReal.ofReal (π / 2) * edist x y ^ (-1 : ℝ) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [ENNReal.mul_top, Real.pi_pos]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  refine (setLIntegral_kernel_le_inv x y hw (c := (π / 2)⁻¹ * ‖x - y‖) (by positivity)
    fun u hu _ => ?_).trans_eq ?_
  · have := Real.mul_abs_le_abs_sin hu
    rw [inv_div, mul_right_comm, mul_comm]
    gcongr
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl (by simp [Real.pi_pos])),
      inv_inv, edist_dist, dist_eq_norm, ENNReal.rpow_neg_one]

/-- As the width tends to `0`, the upper limit of the normalised overlap kernels, integrated over
the directions, is at most `|x - y|⁻¹`. -/
private theorem limsup_setLIntegral_kernel_le (x y : EuclideanSpace ℝ (Fin 2)) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0)) :
    limsup (fun n => (ENNReal.ofReal (w n) ^ 2)⁻¹ * ∫⁻ θ in Ico 0 π,
      ENNReal.ofReal (w n - |planeLineProj θ x - planeLineProj θ y|)) atTop ≤
      edist x y ^ (-1 : ℝ) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  -- where the kernel is nonzero, `|u|` is at most `η n`, which tends to `0`
  set η : ℕ → ℝ := fun n => π / 2 * (w n / ‖x - y‖)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa using (hw0.div_const ‖x - y‖).const_mul (π / 2)
  have hc : Tendsto (fun n => ‖x - y‖ * Real.cos (η n)) atTop (𝓝 ‖x - y‖) := by
    simpa using ((Real.continuous_cos.tendsto 0).comp hη).const_mul ‖x - y‖
  have hlim : Tendsto (fun n => (ENNReal.ofReal (‖x - y‖ * Real.cos (η n)))⁻¹) atTop
      (𝓝 (edist x y ^ (-1 : ℝ))) := by
    rw [ENNReal.rpow_neg_one, edist_dist, dist_eq_norm]
    exact (ENNReal.tendsto_ofReal hc).inv
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hc.eventually (lt_mem_nhds hr),
    hη.eventually (gt_mem_nhds (by positivity : 0 < π / 2))] with n hcn hηn
  refine setLIntegral_kernel_le_inv x y (hw n) hcn fun u hu hlt => ?_
  have huη : |u| ≤ η n := by
    have h1 := (Real.mul_abs_le_abs_sin hu).trans ((lt_div_iff₀' hr).2 hlt).le
    calc |u| = π / 2 * (2 / π * |u|) := by field_simp
      _ ≤ η n := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcos : Real.cos (η n) ≤ Real.cos u := by
    rw [← Real.cos_abs u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [Real.pi_pos]) huη
  calc ‖x - y‖ * Real.cos (η n) * |u| ≤ ‖x - y‖ * (|u| * Real.cos u) := by
        rw [mul_assoc, mul_comm (Real.cos _)]
        gcongr
    _ ≤ ‖x - y‖ * (|u| * |Real.sinc u|) := by
        gcongr
        exact (Real.cos_le_sinc (huη.trans_lt hηn)).trans (le_abs_self _)
    _ = ‖x - y‖ * |Real.sin u| := by
        rcases eq_or_ne u 0 with rfl | hu0
        · simp
        · rw [← abs_mul, Real.sinc_of_ne_zero hu0, mul_div_cancel₀ _ hu0]

/-- For a compact set `K`, the length of the projection of `K` is an upper semicontinuous function
of the direction. -/
theorem _root_.IsCompact.upperSemicontinuous_volume_image_planeLineProj
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    UpperSemicontinuous fun θ => volume (planeLineProj θ '' K) :=
  hK.upperSemicontinuous_measure_image continuous_planeLineProj volume

/-- For a σ-compact set `A`, the length of the projection of `A` is a measurable function of the
direction. -/
theorem _root_.IsSigmaCompact.measurable_volume_image_planeLineProj
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsSigmaCompact A) :
    Measurable fun θ => volume (planeLineProj θ '' A) :=
  hA.measurable_measure_image continuous_planeLineProj volume

/-- For compact `K` and every `w > 0`, the reciprocal of the length of the `w`-neighbourhood of the
projection of `K` is at most the integral of the normalised overlap kernel of width `w`. -/
private theorem inv_volume_cthickening_image_planeLineProj_le
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) (θ : ℝ)
    {w : ℝ} (hw : 0 < w) :
    (volume (Metric.cthickening w (planeLineProj θ '' K)))⁻¹ ≤
      (ENNReal.ofReal w ^ 2)⁻¹ *
        ∫⁻ p, ENNReal.ofReal (w - |planeLineProj θ p.1 - planeLineProj θ p.2|) ∂(μ.prod μ) := by
  have hm : Measurable (planeLineProj θ) := (planeLineProj θ).measurable
  have hJ : μ.map (planeLineProj θ) (planeLineProj θ '' K)ᶜ = 0 := by
    rw [Measure.map_apply hm (hK.image (planeLineProj θ).continuous).measurableSet.compl]
    exact measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ _)) hμ
  have h := sq_ofReal_le_volume_cthickening_mul _ hJ hw
  rw [Measure.map_prod_map _ _ hm hm, lintegral_map (by fun_prop) (by fun_prop)] at h
  have hW : ENNReal.ofReal w ^ 2 ≠ 0 := by simp [hw]
  have hW' : ENNReal.ofReal w ^ 2 ≠ ∞ := by simp
  rw [mul_comm (ENNReal.ofReal w ^ 2)⁻¹, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hW)
    (.inl hW'), mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul' h

/-- Mattila's inequality for compact sets. -/
private theorem setLIntegral_inv_volume_image_planeLineProj_le_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) :
    ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' K))⁻¹ ≤ energy 1 μ := by
  rcases eq_or_ne (energy 1 μ) ∞ with hE | hE
  · simp [hE]
  have henergy : ∫⁻ p, edist p.1 p.2 ^ (-1 : ℝ) ∂(μ.prod μ) = energy 1 μ := by
    rw [energy_def, lintegral_prod _ (measurable_edist.pow_const _).aemeasurable]
  obtain ⟨w, -, hw, hw0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  set k : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun n θ p =>
    ENNReal.ofReal (w n - |planeLineProj θ p.1 - planeLineProj θ p.2|)
  have hk (n : ℕ) : Measurable (uncurry (k n)) := by
    have : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        w n - |planeLineProj q.1 q.2.1 - planeLineProj q.1 q.2.2| := by fun_prop
    exact this.measurable.ennreal_ofReal
  calc ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' K))⁻¹
      ≤ ∫⁻ θ in Ico 0 π, liminf (fun n => (ENNReal.ofReal (w n) ^ 2)⁻¹ *
          ∫⁻ p, k n θ p ∂(μ.prod μ)) atTop := by
        refine lintegral_mono fun θ => ?_
        have hKθ : IsCompact (planeLineProj θ '' K) := hK.image (planeLineProj θ).continuous
        have hlim := ((tendsto_measure_cthickening_of_isCompact (μ := volume) hKθ).comp hw0).inv
        rw [← hlim.liminf_eq]
        exact liminf_le_liminf (.of_forall fun n =>
          inv_volume_cthickening_image_planeLineProj_le hK μ hμ θ (hw n))
    _ ≤ liminf (fun n => ∫⁻ θ in Ico 0 π, (ENNReal.ofReal (w n) ^ 2)⁻¹ *
          ∫⁻ p, k n θ p ∂(μ.prod μ)) atTop :=
        lintegral_liminf_le fun n => (hk n).lintegral_prod_right'.const_mul _
    _ = liminf (fun n => ∫⁻ p, ((ENNReal.ofReal (w n) ^ 2)⁻¹ *
          ∫⁻ θ in Ico 0 π, k n θ p) ∂(μ.prod μ)) atTop := by
        congr 1 with n
        have hW : (ENNReal.ofReal (w n) ^ 2)⁻¹ ≠ ∞ := by simp [hw n]
        rw [lintegral_const_mul' _ _ hW, lintegral_const_mul' _ _ hW,
          lintegral_lintegral_swap (hk n).aemeasurable]
    _ ≤ limsup (fun n => ∫⁻ p, ((ENNReal.ofReal (w n) ^ 2)⁻¹ *
          ∫⁻ θ in Ico 0 π, k n θ p) ∂(μ.prod μ)) atTop := liminf_le_limsup
    _ ≤ ∫⁻ p, limsup (fun n => (ENNReal.ofReal (w n) ^ 2)⁻¹ *
          ∫⁻ θ in Ico 0 π, k n θ p) atTop ∂(μ.prod μ) := by
        refine limsup_lintegral_le (fun p => ENNReal.ofReal (π / 2) * edist p.1 p.2 ^ (-1 : ℝ))
          (fun n => (hk n).lintegral_prod_left'.const_mul _)
          (fun n => .of_forall fun p => setLIntegral_kernel_le p.1 p.2 (hw n)) ?_
        rw [lintegral_const_mul _ (measurable_edist.pow_const _), henergy]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE
    _ ≤ energy 1 μ := by
        rw [← henergy]
        exact lintegral_mono fun p => limsup_setLIntegral_kernel_le p.1 p.2 hw hw0

/-- **Mattila's inequality.** If a probability measure `μ` on the plane is carried by `A`, then the
integral over the directions `θ ∈ [0, π)` of the reciprocal of the length of the projection of `A`
is at most the `1`-energy of `μ`. For σ-compact `A` the integrand is measurable
(`IsSigmaCompact.measurable_volume_image_planeLineProj`); in general `volume` is the outer measure
and the integral is the lower one. -/
theorem setLIntegral_inv_volume_image_planeLineProj_le {A : Set (EuclideanSpace ℝ (Fin 2))}
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] (hμ : μ Aᶜ = 0) :
    ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' A))⁻¹ ≤ energy 1 μ := by
  refine le_of_forall_gt fun c hc => ?_
  -- by inner regularity of the capacity, a compact subset of `A` carries a measure of energy `< c`
  have hcap : c⁻¹ < capacity 1 A :=
    (ENNReal.inv_lt_inv.2 hc).trans_le (inv_energy_le_capacity μ hμ)
  rw [capacity_eq_iSup_isCompact] at hcap
  simp only [lt_iSup_iff] at hcap
  obtain ⟨K, hKA, hK, hcK⟩ := hcap
  have hν := mt capacity_le_iff.2 hcK.not_ge
  push Not at hν
  obtain ⟨ν, _, hνK, hνc⟩ := hν
  calc ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' A))⁻¹
      ≤ ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' K))⁻¹ :=
        lintegral_mono fun θ => ENNReal.inv_le_inv.2 (measure_mono (image_mono hKA))
    _ ≤ energy 1 ν := setLIntegral_inv_volume_image_planeLineProj_le_of_isCompact hK ν hνK
    _ < c := ENNReal.inv_lt_inv.1 hνc

/-- **Kaufman's projection theorem for length.** A set in the plane of nonzero `1`-capacity has
projections of positive length in almost every direction. -/
theorem ae_volume_image_planeLineProj_pos {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : capacity 1 A ≠ 0) : ∀ᵐ θ, 0 < volume (planeLineProj θ '' A) := by
  obtain ⟨K, hKA, hK, hcap⟩ := exists_isCompact_subset_capacity_ne_zero hA
  obtain ⟨μ, _, hμK, hμE⟩ := capacity_ne_zero_iff.1 hcap
  have h : ∀ᵐ θ, (volume (planeLineProj θ '' K))⁻¹ < ∞ := by
    refine Periodic.ae_lt_top
      (fun θ => congrArg _ (volume_image_planeLineProj_add_pi θ K)) Real.pi_pos
      hK.isSigmaCompact.measurable_volume_image_planeLineProj.inv.aemeasurable (t := 0) ?_
    rw [zero_add, ← setLIntegral_congr Ico_ae_eq_Ioc]
    exact ((setLIntegral_inv_volume_image_planeLineProj_le μ hμK).trans_lt hμE).ne
  filter_upwards [h] with θ hθ
  exact (ENNReal.inv_lt_top.1 hθ).trans_le (measure_mono (image_mono hKA))

/-- **Marstrand's projection theorem for length.** A σ-compact set in the plane of Hausdorff
dimension greater than `1` has projections of positive length in almost every direction. -/
theorem _root_.IsSigmaCompact.ae_volume_image_planeLineProj_pos
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsSigmaCompact A) (h : 1 < dimH A) :
    ∀ᵐ θ, 0 < volume (planeLineProj θ '' A) :=
  TauCeti.ae_volume_image_planeLineProj_pos (hA.capacity_ne_zero_of_lt_dimH (by simpa using h))

/-- **Mattila's lower bound for the Favard length.** The integral over the directions `θ ∈ [0, π)`
of the length of the projection of `A` is at least `π ^ 2` times the `1`-capacity of `A`. For
σ-compact `A` the integrand is measurable (`IsSigmaCompact.measurable_volume_image_planeLineProj`);
in general the integral is the lower one. -/
theorem pi_sq_mul_capacity_le_setLIntegral_volume_image_planeLineProj
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    ENNReal.ofReal (π ^ 2) * capacity 1 A ≤ ∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' A) := by
  rw [capacity_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup, iSup_le_iff]
  intro K hKA hK
  refine le_trans ?_ (lintegral_mono fun θ => measure_mono (image_mono hKA))
  have hπ : ENNReal.ofReal (π ^ 2) ≠ 0 := by simp
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hπ) (.inl ENNReal.ofReal_ne_top),
    capacity_le_iff]
  intro μ _ hμ
  rcases eq_or_ne (energy 1 μ) ∞ with hE | hE
  · simp [hE]
  have hpos : ∀ᵐ θ, 0 < volume (planeLineProj θ '' K) :=
    ae_volume_image_planeLineProj_pos (capacity_ne_zero_iff.2 ⟨μ, ‹_›, hμ, hE.lt_top⟩)
  have hmeas := hK.isSigmaCompact.measurable_volume_image_planeLineProj
  have hCS := sq_lintegral_le (μ := volume.restrict (Ico 0 π)) (h := 1) hmeas.aemeasurable
    hmeas.inv.aemeasurable (ae_restrict_of_ae (hpos.mono fun θ hθ => by
      rw [Pi.one_apply, one_pow, Pi.inv_apply, ENNReal.mul_inv_cancel hθ.ne'
        (hK.image (planeLineProj θ).continuous).measure_lt_top.ne]))
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_pow Real.pi_pos.le] at hCS
  rw [ENNReal.le_div_iff_mul_le (.inl hπ) (.inl ENNReal.ofReal_ne_top), mul_comm,
    ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul
    (hCS.trans (by gcongr; exact setLIntegral_inv_volume_image_planeLineProj_le μ hμ))

end TauCeti
