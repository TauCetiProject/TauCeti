/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod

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

Pulling real Lebesgue measure on `(0,T]` back to `ℝ≥0` commutes with restriction,
and the resulting finite-horizon measure has total mass `T`.

On finite coordinate spaces, reindexing the coordinates and rescaling them by factors whose product
has absolute value one, for instance changing their signs, preserves Lebesgue measure
(`TauCeti.volume_preserving_mul_comp`). The reflection `(x, y) ↦ (-x, y)` of `E × F` preserves
every product measure `μ.prod ν` with `μ` invariant under negation and `ν` s-finite, such as
Lebesgue measure on the plane (`LinearIsometryEquiv.measurePreserving_negFst`).

The Lebesgue measure of a finite union of pairwise disjoint intervals `Ι (a i) (b i)` is the sum of
their lengths (`TauCeti.volume_biUnion_uIoc_eq_ofReal_sum`).

Cutting a closed box `Set.Icc a b` in a product of partial orders along coordinate `k` at `t`
produces two sub-boxes that are almost-everywhere disjoint for any product measure whose `k`-th
factor has no atoms (`TauCeti.aeDisjoint_Icc_update`), as their intersection lies in a coordinate
hyperplane of measure zero.

Lebesgue measure on `[0, 1]` is a probability measure
(`TauCeti.isProbabilityMeasure_restrict_Icc_zero_one`).

A rectangle in `ℝ × ℝ` whose sides have lengths at least `ℓ ≤ r` and `ℓ' ≤ r` meets the ball of
radius `r` about each of its points, a square for the sup norm, in a set of area at least `ℓ ℓ'`
(`TauCeti.ofReal_mul_ofReal_le_volume_Ioo_prod_Ioo_inter_ball`), however long the rectangle is.
This is the uniform lower bound on the local measure of a domain under which Sobolev estimates on
rectangles of unbounded length have uniform constants. In the other direction, the part of
`[a, b]` in the interval of radius `r` about `y` has length `min b (y + r) - max a (y - r)`
(`TauCeti.volume_Icc_inter_ball`). Two closed intervals `[s, s + y]` and `[t, t + y]` of the same
length overlap in an interval of length `(y - |s - t|)⁺` (`TauCeti.volume_Icc_max_min_add_add`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Interval

namespace NNReal

/-- Pulling Lebesgue measure on `(0,T]` back to `ℝ≥0` is the restriction of its pullback. -/
theorem comap_volume_restrict_Ioc (T : ℝ≥0) :
    (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) =
      (volume.comap ((↑) : ℝ≥0 → ℝ)).restrict (Ioc 0 T) := by
  rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_restrict]
  -- The preimage is definitionally `Ioc 0 T`: the order on `ℝ≥0` is inherited from `ℝ`.
  congr 1

/-- The pullback of Lebesgue measure on `(0,T]` to `ℝ≥0` has total mass `T`. -/
theorem comap_volume_restrict_Ioc_univ (T : ℝ≥0) :
    (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) univ = T := by
  rw [comap_volume_restrict_Ioc, Measure.restrict_apply_univ,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  simp

end NNReal

namespace TauCeti

/-- Lebesgue measure on `[0, 1]` is a probability measure. -/
instance isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- Lebesgue measure on `(0, 1]` is a probability measure. -/
instance isProbabilityMeasure_volume_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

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

/-- The reflection `(x, y) ↦ (-x, y)` of `E × F` preserves a product measure `μ.prod ν` whose first
factor is invariant under negation and whose second factor is s-finite. In particular it preserves
Lebesgue measure on the plane. -/
theorem _root_.LinearIsometryEquiv.measurePreserving_negFst {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F]
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableNeg E] (μ : Measure E) (ν : Measure F)
    [μ.IsNegInvariant] [SFinite ν] :
    MeasurePreserving (LinearIsometryEquiv.negFst R E F) (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (Prod.map (Neg.neg : E → E) (id : F → F)) :=
    measurable_neg.prodMap measurable_id
  rw [LinearIsometryEquiv.coe_negFst]
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  -- Sectionwise, `ν` measures the section of the reflected set at `x` as that of `s` at `-x`,
  -- and integrating over `x` against the negation-invariant `μ` removes the sign.
  rw [Measure.map_apply hm hs, Measure.prod_apply hs, Measure.prod_apply (hm hs)]
  exact (Measure.measurePreserving_neg μ).lintegral_comp_emb
    (MeasurableEquiv.neg E).measurableEmbedding fun x => ν (Prod.mk x ⁻¹' s)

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

/-- The two sub-boxes obtained by splitting `Set.Icc a b` along coordinate `k` at `t` meet in the
hyperplane slice `x k = t`, which is null for a product measure whose `k`-th factor has no atoms;
hence they are almost-everywhere disjoint. -/
theorem aeDisjoint_Icc_update {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, PartialOrder (α i)] [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] (a b : ∀ i, α i) (k : ι) [NullSingletonClass (μ k)] (t : α k) :
    AEDisjoint (Measure.pi μ) (Icc a (Function.update b k t)) (Icc (Function.update a k t) b) :=
  measure_mono_null (fun x ⟨⟨_, hx₁⟩, ⟨hx₂, _⟩⟩ =>
    le_antisymm (by simpa using hx₁ k) (by simpa using hx₂ k)) (Measure.pi_hyperplane μ k t)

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

end TauCeti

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
