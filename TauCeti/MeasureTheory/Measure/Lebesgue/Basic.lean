/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Order.Interval.Set.UnorderedInterval

/-!
# Lebesgue measure of intervals and centered interval differences

Replacing two subsets of the real line by open intervals about a common center of the same
respective volumes can only decrease the volume of their one-sided difference. The inequality uses
Mathlib's extended-radius balls and `Real.volume_eball`, and allows zero and infinite volumes.
It supplies the sectionwise contraction inequality for Steiner symmetrization. The annulus
between two concentric open intervals of radii `0 ≤ r ≤ R` has length `2 (R - r)`
(`TauCeti.volume_ball_sdiff_ball`), so that between radii `r` and `2r` has length `2r`
(`TauCeti.volume_ball_two_mul_sdiff_ball`).

An order-connected subset of the real line agrees almost everywhere with a nonempty bounded open
interval exactly when its volume is positive and finite (`Set.OrdConnected.exists_ae_eq_Ioo_iff`):
finite volume bounds it, and it lies between the open and the closed interval spanned by its
infimum and supremum.

On finite coordinate spaces, reindexing the coordinates and rescaling them by factors whose product
has absolute value one, for instance changing their signs, preserves Lebesgue measure
(`TauCeti.volume_preserving_mul_comp`).

The Lebesgue measure of a finite union of pairwise disjoint intervals `Ι (a i) (b i)` is the sum of
their lengths (`TauCeti.volume_biUnion_uIoc_eq_ofReal_sum`). Intervals contained in `[u, v]` with
pairwise disjoint interiors have total length at most `v - u`
(`TauCeti.sum_sub_le_of_pairwiseDisjoint_Ioo`).

Lebesgue measure on `[0, 1]`, on `(0, 1]` and on `(0, 1)` is a probability measure
(`TauCeti.isProbabilityMeasure_restrict_Icc_zero_one`,
`TauCeti.isProbabilityMeasure_volume_restrict_Ioc_zero_one`,
`TauCeti.isProbabilityMeasure_volume_restrict_Ioo_zero_one`).
Every subset of the line with positive outer measure contains a non-Lebesgue-measurable
subset (`TauCeti.exists_subset_not_nullMeasurableSet`).

A rectangle in `ℝ × ℝ` whose sides have lengths at least `ℓ ≤ r` and `ℓ' ≤ r` meets the ball of
radius `r` about each of its points, a square for the sup norm, in a set of area at least `ℓ ℓ'`
(`TauCeti.ofReal_mul_ofReal_le_volume_Ioo_prod_Ioo_inter_ball`), however long the rectangle is.
This is the uniform lower bound on the local measure of a domain under which Sobolev estimates on
rectangles of unbounded length have uniform constants. In the other direction, the part of
`[a, b]` in the interval of radius `r` about `y` has length `min b (y + r) - max a (y - r)`
(`TauCeti.volume_Icc_inter_ball`). Two closed intervals `[s, s + y]` and `[t, t + y]` of the same
length overlap in an interval of length `(y - |s - t|)⁺` (`TauCeti.volume_Icc_max_min_add_add`).
The closure of `(a, b)` has length `b - a`, and `0` if `b ≤ a` (`Real.volume_closure_Ioo`).
For `a < b`, the half-strip `[b, ∞) × [c, d)` lies in the open half-band `(a, ∞) × (c, d)` up to a
null set (`TauCeti.Ici_prod_Ico_ae_le_Ioi_prod_Ioo`).
For `a ≤ b`, the open interval `(a, b)` and its translate `(a - t, b - t)` differ on a set of length
`2 min |t| (b - a)`, and on a null set if `b ≤ a` (`TauCeti.volume_Ioo_sub_sub_symmDiff_Ioo`).
The rays `(-∞, a]` and `(-∞, b]` differ on a set of length `|b - a|`
(`TauCeti.volume_Iic_symmDiff_Iic`).
Multiplication by `c > 0` sends Lebesgue measure on the ray `[a, ∞)` to `c⁻¹` times Lebesgue
measure on the ray `[a c, ∞)` (`TauCeti.map_volume_restrict_Ici_mul_right`).

A set in `atTop` contains a ray `[a, ∞)`, and a set in `atBot` a ray `(-∞, a]`, so both have
infinite Lebesgue measure (`TauCeti.volume_eq_top_of_mem_atTop`,
`TauCeti.volume_eq_top_of_mem_atBot`). This is the hypothesis on the filter in Mathlib's
`MeasureTheory.IntegrableAtFilter.eq_zero_of_tendsto` and similar statements that a limit of an
integrable function at `±∞` vanishes.
-/

public section

open MeasureTheory Set
open scoped ENNReal Interval symmDiff

namespace TauCeti

open scoped Pointwise in
/-- **Vitali's theorem.** A set of positive Lebesgue outer measure on the line contains a
subset that is not Lebesgue measurable. -/
theorem exists_subset_not_nullMeasurableSet {s : Set ℝ} (hs : volume s ≠ 0) :
    ∃ t ⊆ s, ¬ NullMeasurableSet t := by
  -- Choose one point of each rational coset meeting s.
  let H := (Rat.castHom ℝ).toAddMonoidHom.range
  obtain ⟨t, hts, hinj, him⟩ :=
    (surjOn_image (fun x : ℝ ↦ (x : ℝ ⧸ H)) s).exists_subset_injOn_image_eq
  have ht : volume t ≠ 0 := by
    intro h0
    apply hs
    have : Countable H := (Set.countable_range (Rat.castHom ℝ)).to_subtype
    refine measure_mono_null (image_subset_iff.mp him.ge) ?_
    rw [QuotientAddGroup.preimage_image_mk]
    exact measure_iUnion_null fun q ↦
      (measure_preimage_add_right volume (q : ℝ) t).trans h0
  refine ⟨t, hts, fun hm ↦ ?_⟩
  -- Steinhaus would give two representatives whose difference is a positive rational.
  obtain ⟨u, hut, hu, hue⟩ := hm.exists_measurable_subset_ae_eq
  obtain ⟨_, _, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume u hu
      (pos_iff_ne_zero.mpr ((measure_congr hue).trans_ne ht)))
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.mp (hsub ⟨hl.trans hq, hqr⟩)
  have he := hinj (hut hx) (hut hy) (QuotientAddGroup.eq_iff_sub_mem.mpr ⟨q, hxy.symm⟩)
  exact hq.ne (by rwa [he, sub_self] at hxy)

/-- Lebesgue measure on `[0, 1]` is a probability measure. -/
instance isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- Lebesgue measure on `(0, 1]` is a probability measure. -/
instance isProbabilityMeasure_volume_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

/-- Lebesgue measure on `(0, 1)`, the uniform law of inverse transform sampling, is a probability
measure. -/
instance isProbabilityMeasure_volume_restrict_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- Replacing two sets by open intervals of the same lengths about a common center can only
decrease the length of their one-sided difference. -/
theorem volume_eball_sdiff_le (s u : Set ℝ) (x : ℝ) :
    volume (Metric.eball x (volume s / 2) \ Metric.eball x (volume u / 2)) ≤
      volume (s \ u) := by
  have hlength (a : ℝ≥0∞) : volume (Metric.eball x (a / 2)) = a := by
    rw [Real.volume_eball]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  rcases le_total (volume s) (volume u) with h | h
  · rw [sdiff_eq_empty.mpr (Metric.eball_subset_eball (ENNReal.div_le_div_right h 2)),
      measure_empty]
    exact bot_le
  · by_cases hu : volume u = ∞
    · have hs : volume s = ∞ := top_le_iff.mp (hu ▸ h)
      simp [hu, hs]
    · rw [measure_sdiff (Metric.eball_subset_eball (ENNReal.div_le_div_right h 2))
        Metric.isOpen_eball.measurableSet.nullMeasurableSet (by rwa [hlength]), hlength, hlength]
      exact le_measure_sdiff

/-- The annulus between two concentric open intervals of radii `0 ≤ r ≤ R` has length
`2 (R - r)`. -/
theorem volume_ball_sdiff_ball {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (x : ℝ) :
    volume (Metric.ball x R \ Metric.ball x r) = ENNReal.ofReal (2 * (R - r)) := by
  rw [measure_sdiff (Metric.ball_subset_ball hrR) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, Real.volume_ball, Real.volume_ball,
    ← ENNReal.ofReal_sub _ (by positivity), mul_sub]

/-- The annulus between the open intervals of radii `r` and `2r` about a point has length `2r`. -/
theorem volume_ball_two_mul_sdiff_ball (r x : ℝ) :
    volume (Metric.ball x (2 * r) \ Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [volume_ball_sdiff_ball hr (by linarith)]
    ring_nf
  · rw [Metric.ball_eq_empty.2 (by linarith), empty_sdiff, measure_empty,
      ENNReal.ofReal_of_nonpos (by linarith)]

/-- A reindexing of the coordinates followed by rescaling them, `x ↦ fun i => c i * x (e i)`,
preserves Lebesgue measure when the scale factors satisfy `|∏ i, c i| = 1`. Signed permutations of
the coordinates, with `|c i| = 1`, are the main example. -/
theorem volume_preserving_mul_comp {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (c : ι' → ℝ) (hc : |∏ i, c i| = 1) :
    MeasurePreserving (fun (x : ι → ℝ) i => c i * x (e i)) := by
  classical
  have hmul : MeasurePreserving (fun (y : ι' → ℝ) i => c i * y i) := by
    have hdet : (Matrix.diagonal c).det = ∏ i, c i := Matrix.det_diagonal
    have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := Matrix.diagonal c)
      (by rw [hdet]; rintro h; simp [h] at hc)
    rw [hdet, abs_inv, hc, inv_one, ENNReal.ofReal_one, one_smul] at hmap
    refine ⟨by fun_prop, ?_⟩
    convert hmap using 2
    ext y i
    simp [Matrix.mulVec_diagonal]
  exact hmul.comp
    (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _))

/-- The measure of a finite union of pairwise disjoint intervals `Ι (a i) (b i)` is the sum of their
lengths `max (a i) (b i) - min (a i) (b i)`. -/
theorem volume_biUnion_uIoc_eq_ofReal_sum {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (h : (I : Set ι).PairwiseDisjoint fun i ↦ Ι (a i) (b i)) :
    volume (⋃ i ∈ I, Ι (a i) (b i)) =
      ENNReal.ofReal (∑ i ∈ I, (max (a i) (b i) - min (a i) (b i))) := by
  rw [measure_biUnion_finset h fun _ _ ↦ measurableSet_uIoc,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.2 min_le_max]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.volume_uIoc, ← max_sub_min_eq_abs', max_comm, min_comm]

/-- Intervals `[cᵢ, dᵢ] ⊆ [u, v]` with pairwise disjoint interiors have total length at most
`v - u`. -/
theorem sum_sub_le_of_pairwiseDisjoint_Ioo {ι : Type*} {s : Finset ι} {I : ι → ℝ × ℝ}
    {u v : ℝ} (huv : u ≤ v) (hI : ∀ i ∈ s, u ≤ (I i).1 ∧ (I i).1 ≤ (I i).2 ∧ (I i).2 ≤ v)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (I i).1 (I i).2) :
    ∑ i ∈ s, ((I i).2 - (I i).1) ≤ v - u := by
  have h := measure_biUnion_finset (μ := volume) hdisj fun i _ ↦ measurableSet_Ioo
  simp only [Real.volume_Ioo] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ sub_nonneg.2 (hI i hi).2.1] at h
  have hsub : (⋃ i ∈ s, Ioo (I i).1 (I i).2) ⊆ Icc u v :=
    iUnion₂_subset fun i hi ↦ Ioo_subset_Icc_self.trans (Icc_subset_Icc (hI i hi).1 (hI i hi).2.2)
  have h2 := measure_mono (μ := volume) hsub
  rw [h, Real.volume_Icc] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 huv)).1 h2

open Metric in
/-- If `ℓ ≤ r` and `ℓ ≤ b - a`, then the open interval `(a, b)` meets the interval of radius `r`
about each point of `[a, b]` in a set of length at least `ℓ`. -/
theorem ofReal_le_volume_Ioo_inter_ball {a b x r ℓ : ℝ} (hℓr : ℓ ≤ r) (hℓ : ℓ ≤ b - a)
    (hx : x ∈ Icc a b) : ENNReal.ofReal ℓ ≤ volume (Ioo a b ∩ ball x r) := by
  rcases le_or_gt ℓ 0 with h | h
  · simp [ENNReal.ofReal_of_nonpos h]
  rw [Real.ball_eq_Ioo, Ioo_inter_Ioo, Real.volume_Ioo]
  refine ENNReal.ofReal_le_ofReal (le_sub_iff_add_le'.2 (le_inf ?_ ?_))
  · exact (le_sub_iff_add_le.1 (sup_le (by linarith) (by linarith [hx.2])))
  · exact (le_sub_iff_add_le.1 (sup_le (by linarith [hx.1]) (by linarith)))

open Metric in
/-- The part of `[a, b]` in the interval `ball y r = (y - r, y + r)` agrees almost everywhere with
the interval `(max a (y - r), min b (y + r))`, so its length is `min b (y + r) - max a (y - r)`,
or zero if that is negative. -/
theorem volume_Icc_inter_ball {a b y r : ℝ} :
    volume (Icc a b ∩ ball y r) = ENNReal.ofReal (min b (y + r) - max a (y - r)) := by
  have h : Icc a b ∩ ball y r =ᵐ[volume] Ioo a b ∩ ball y r := Ioo_ae_eq_Icc.symm.inter .rfl
  rw [measure_congr h, Real.ball_eq_Ioo, Ioo_inter_Ioo, Real.volume_Ioo]

/-- The intervals `[s, s + y]` and `[t, t + y]` of the same length `y` overlap in a closed interval
of length `y - |s - t|`, or in the empty set when `y < |s - t|`. -/
theorem volume_Icc_max_min_add_add (s t y : ℝ) :
    volume (Icc (max s t) (min (s + y) (t + y))) = ENNReal.ofReal (y - |s - t|) := by
  rw [Real.volume_Icc, min_add_add_right]
  congr 1
  linarith [max_sub_min_eq_abs s t, max_sub_min_eq_abs' s t]

/-- For `a ≤ b`, the open interval `(a, b)` and its translate `(a - t, b - t)` differ on a set of
length `2 min |t| (b - a)`. If `b ≤ a`, both intervals are empty and the right-hand side is `0`. -/
theorem volume_Ioo_sub_sub_symmDiff_Ioo (a b t : ℝ) :
    volume (Ioo (a - t) (b - t) ∆ Ioo a b) = ENNReal.ofReal (2 * min |t| (b - a)) := by
  rcases le_total b a with hba | hab
  · rw [ENNReal.ofReal_of_nonpos (by linarith [min_le_right |t| (b - a)]),
      Ioo_eq_empty_of_le hba, Ioo_eq_empty_of_le (by linarith)]
    simp
  -- The two intervals overlap in an interval of length `b - a - |t|`, when this is positive.
  have hinter : volume (Ioo (a - t) (b - t) ∩ Ioo a b) = ENNReal.ofReal (b - a - |t|) := by
    rw [Ioo_inter_Ioo, Real.volume_Ioo]
    congr 1
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos ht, max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
  -- Each one-sided difference has length `min |t| (b - a)`.
  have hdiff : ∀ {s u : Set ℝ}, NullMeasurableSet u volume → volume s = ENNReal.ofReal (b - a) →
      volume (s ∩ u) = ENNReal.ofReal (b - a - |t|) →
      volume (s \ u) = ENNReal.ofReal (min |t| (b - a)) := by
    intro s u hu hs hsu
    have hsplit : ENNReal.ofReal (min |t| (b - a)) + ENNReal.ofReal (b - a - |t|) =
        ENNReal.ofReal (b - a) := by
      rcases le_total |t| (b - a) with h | h
      · rw [min_eq_left h, ← ENNReal.ofReal_add (abs_nonneg t) (by linarith)]
        ring_nf
      · have hneg : b - a - |t| ≤ 0 := by linarith
        rw [min_eq_right h, ENNReal.ofReal_of_nonpos hneg, add_zero]
    refine (ENNReal.add_left_inj (a := ENNReal.ofReal (b - a - |t|)) ENNReal.ofReal_ne_top).1 ?_
    rw [hsplit, ← hs, ← hsu, add_comm]
    exact measure_inter_add_sdiff₀ s hu
  rw [measure_symmDiff_eq nullMeasurableSet_Ioo nullMeasurableSet_Ioo,
    hdiff nullMeasurableSet_Ioo (by rw [Real.volume_Ioo]; ring_nf) hinter,
    hdiff nullMeasurableSet_Ioo Real.volume_Ioo (by rw [inter_comm, hinter]),
    ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/-- The rays `(-∞, a]` and `(-∞, b]` differ on a set of length `|b - a|`. -/
theorem volume_Iic_symmDiff_Iic (a b : ℝ) :
    volume (Iic a ∆ Iic b) = ENNReal.ofReal |b - a| := by
  rw [Iic_symmDiff_Iic, Real.volume_uIoc]

open Metric in
/-- If `ℓ, ℓ' ≤ r`, then a rectangle in `ℝ × ℝ` with sides of lengths at least `ℓ` and `ℓ'` meets
the ball of radius `r` about each point of its closure in a set of area at least `ℓ ℓ'`, whatever
the lengths of its sides. For the sup norm of `ℝ × ℝ` this ball is the square
`(x - r, x + r) × (y - r, y + r)`. -/
theorem ofReal_mul_ofReal_le_volume_Ioo_prod_Ioo_inter_ball {a b c d r ℓ ℓ' : ℝ} (hℓr : ℓ ≤ r)
    (hℓ : ℓ ≤ b - a) (hℓ'r : ℓ' ≤ r) (hℓ' : ℓ' ≤ d - c) {z : ℝ × ℝ}
    (hz : z ∈ Icc a b ×ˢ Icc c d) :
    ENNReal.ofReal ℓ * ENNReal.ofReal ℓ' ≤ volume (Ioo a b ×ˢ Ioo c d ∩ ball z r) := by
  obtain ⟨x, y⟩ := z
  rw [← ball_prod_same, prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
  exact mul_le_mul' (ofReal_le_volume_Ioo_inter_ball hℓr hℓ hz.1)
    (ofReal_le_volume_Ioo_inter_ball hℓ'r hℓ' hz.2)

/-- For `a < b`, the half-strip `[b, ∞) × [c, d)` lies in the open half-band `(a, ∞) × (c, d)` up
to a null set. -/
theorem Ici_prod_Ico_ae_le_Ioi_prod_Ioo {a b : ℝ} (hab : a < b) (c d : ℝ) :
    Ici b ×ˢ Ico c d ≤ᵐ[volume] Ioi a ×ˢ Ioo c d := by
  have h : Ici b ×ˢ Ico c d ≤ᵐ[volume] Ioi a ×ˢ Ico c d :=
    Filter.Eventually.of_forall fun y (hy : y ∈ Ici b ×ˢ Ico c d) ↦
      ⟨hab.trans_le (mem_Ici.1 hy.1), hy.2⟩
  exact h.trans (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico.symm).subset

/-- Multiplication by `c > 0` sends Lebesgue measure on the ray `[a, ∞)` to `c⁻¹` times Lebesgue
measure on the ray `[a c, ∞)`. -/
theorem map_volume_restrict_Ici_mul_right {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (volume.restrict (Ici a)).map (· * c) = ENNReal.ofReal c⁻¹ • volume.restrict (Ici (a * c)) := by
  have hpre : (· * c) ⁻¹' Ici (a * c) = Ici a := by
    ext x
    simp [mul_le_mul_iff_left₀ hc]
  rw [← hpre, ← (measurableEmbedding_mulRight₀ hc.ne').restrict_map,
    Real.map_volume_mul_right hc.ne', abs_of_pos (inv_pos.2 hc), Measure.restrict_smul]

open Filter in
/-- A set in `atTop` contains a ray `[a, ∞)`, so it has infinite volume. -/
theorem volume_eq_top_of_mem_atTop {S : Set ℝ} (hS : S ∈ atTop) : volume S = ∞ := by
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hS
  exact measure_mono_top (fun s hs ↦ ha s hs) Real.volume_Ici

open Filter in
/-- A set in `atBot` contains a ray `(-∞, a]`, so it has infinite volume. -/
theorem volume_eq_top_of_mem_atBot {S : Set ℝ} (hS : S ∈ atBot) : volume S = ∞ := by
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hS
  exact measure_mono_top (fun s hs ↦ ha s hs) Real.volume_Iic

end TauCeti

/-- The closure of `(a, b)` has length `b - a` (and `0` when `b ≤ a`). -/
@[simp]
theorem Real.volume_closure_Ioo (a b : ℝ) :
    volume (closure (Ioo a b)) = ENNReal.ofReal (b - a) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  rw [closure_Ioo hab, Real.volume_Icc]

/-- An order-connected subset of `ℝ` agrees almost everywhere with a nonempty bounded open interval
if and only if its volume is positive and finite. -/
theorem Set.OrdConnected.exists_ae_eq_Ioo_iff {I : Set ℝ} (hI : I.OrdConnected) :
    (∃ a b, a < b ∧ I =ᵐ[volume] Ioo a b) ↔ volume I ≠ 0 ∧ volume I ≠ ∞ := by
  refine ⟨fun ⟨a, b, hab, h⟩ => ?_, fun ⟨h0, hfin⟩ => ?_⟩
  · rw [measure_congr h, Real.volume_Ioo]
    exact ⟨by simpa using hab, ENNReal.ofReal_ne_top⟩
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero h0
  -- An unbounded order-connected set contains a ray, of infinite volume.
  have hbdd : BddBelow I ∧ BddAbove I := by
    refine ⟨by_contra fun h => hfin ?_, by_contra fun h => hfin ?_⟩
    · refine measure_mono_top (s₁ := Iic y) (fun z hz => ?_) Real.volume_Iic
      obtain ⟨w, hwI, hwz⟩ := not_bddBelow_iff.1 h z
      exact hI.out hwI hy ⟨hwz.le, hz⟩
    · refine measure_mono_top (s₁ := Ici y) (fun z hz => ?_) Real.volume_Ici
      obtain ⟨w, hwI, hwz⟩ := not_bddAbove_iff.1 h z
      exact hI.out hy hwI ⟨hz, hwz.le⟩
  have hsub := IsConnected.Ioo_csInf_csSup_subset ⟨⟨y, hy⟩, hI.isPreconnected⟩ hbdd.1 hbdd.2
  have hae : I =ᵐ[volume] Ioo (sInf I) (sSup I) :=
    ((subset_Icc_csInf_csSup hbdd.1 hbdd.2).eventuallySubset.trans
        Ioo_ae_eq_Icc.symm.subset).antisymm
      hsub.eventuallySubset
  refine ⟨sInf I, sSup I, lt_of_not_ge fun hle => h0 ?_, hae⟩
  rw [measure_congr hae, Ioo_eq_empty_of_le hle, measure_empty]
