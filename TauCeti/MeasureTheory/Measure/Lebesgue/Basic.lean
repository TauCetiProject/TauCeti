/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Lebesgue measure of intervals and centered interval differences

Replacing two subsets of the real line by open centered intervals of the same respective
volumes can only decrease the volume of their one-sided difference. The inequality uses
Mathlib's extended-radius balls and `Real.volume_eball`, and allows zero and infinite volumes.
It supplies the sectionwise contraction inequality for Steiner symmetrization. The annulus
between two concentric open intervals of radii `0 ≤ r ≤ R` has length `2 (R - r)`
(`TauCeti.volume_ball_sdiff_ball`), so that between radii `r` and `2r` has length `2r`
(`TauCeti.volume_ball_two_mul_sdiff_ball`), and the symmetric strip
`{t : ℝ | 0 < R - |t| ∧ R - |t| < δ}` has length at most `2 δ`
(`TauCeti.volume_setOf_pos_sub_abs_lt_le`).

An order-connected subset of the real line of positive finite volume agrees almost everywhere
with a nonempty bounded open interval (`Set.OrdConnected.exists_ae_eq_Ioo`): finite volume
bounds it, and it lies between the open and the closed interval spanned by its infimum and
supremum.

Pulling real Lebesgue measure on `(0,T]` back to `ℝ≥0` commutes with restriction,
and the resulting finite-horizon measure has total mass `T`.

On a finite coordinate space `ι → ℝ`, permuting the coordinates and changing their signs
preserves Lebesgue measure (`TauCeti.volume_preserving_signedPerm`). In particular the reflection
`(s, t) ↦ (-s, t)` of the plane preserves Lebesgue measure
(`LinearIsometryEquiv.measurePreserving_negFst`).

The Lebesgue measure of a finite union of pairwise disjoint intervals `Ι (a i) (b i)` is the sum of
their lengths (`TauCeti.volume_biUnion_uIoc_eq_ofReal_sum`).

Cutting a closed box `Set.Icc a b` in `ι → ℝ` along coordinate `k` at `t` produces two almost-
everywhere disjoint sub-boxes (`TauCeti.aeDisjoint_Icc_update`), as their intersection lies in a
coordinate hyperplane of measure zero.

Lebesgue measure on `[0, 1]` is a probability measure
(`TauCeti.isProbabilityMeasure_restrict_Icc_zero_one`).

A rectangle in `ℝ × ℝ` whose sides have lengths at least `ℓ ≤ r` and `ℓ' ≤ r` meets the ball of
radius `r` about each of its points, a square for the sup norm, in a set of area at least `ℓ ℓ'`
(`TauCeti.ofReal_mul_ofReal_le_volume_Ioo_prod_Ioo_inter_ball`), however long the rectangle is.
This is the uniform lower bound on the local measure of a domain under which Sobolev estimates on
rectangles of unbounded length have uniform constants. In the other direction, the part of
`[a, b]` in the interval of radius `r` about `y` has length at most `b - max a (y - r)`
(`TauCeti.volume_Icc_inter_ball_le`).

Chebyshev-style point selection on `(0, δ)` shows that if `∫⁻ r in Ioo 0 δ, f r ≤ δ * B`
with `B ≠ ∞` and `δ > 0`, then `f r ≤ B + ENNReal.ofReal δ` for some `r ∈ Ioo 0 δ`
(`TauCeti.exists_mem_Ioo_le_add_of_setLIntegral_le`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Interval symmDiff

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

/-- Centering intervals can only decrease the length of a one-sided difference. -/
theorem volume_eball_sdiff_le (s u : Set ℝ) :
    volume (Metric.eball (0 : ℝ) (volume s / 2) \ Metric.eball 0 (volume u / 2)) ≤
      volume (s \ u) := by
  have hlength (a : ℝ≥0∞) : volume (Metric.eball (0 : ℝ) (a / 2)) = a := by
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

/-- The symmetric difference of centered real `eball`s of lengths `ENNReal.ofReal a` and
`ENNReal.ofReal b` has Lebesgue measure at most `ENNReal.ofReal |a - b|`. -/
theorem volume_eball_ofReal_symmDiff_le (a b : ℝ) :
    volume (Metric.eball (0 : ℝ) (ENNReal.ofReal a / 2) ∆
        Metric.eball (0 : ℝ) (ENNReal.ofReal b / 2)) ≤ ENNReal.ofReal |a - b| := by
  have hvol (r : ℝ) : volume (Metric.eball (0 : ℝ) (ENNReal.ofReal r / 2)) = ENNReal.ofReal r := by
    rw [Real.volume_eball, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hofmax (r : ℝ) : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
    simp [ENNReal.ofReal_max]
  have hle {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      volume (Metric.eball (0 : ℝ) (ENNReal.ofReal x / 2) ∆
          Metric.eball (0 : ℝ) (ENNReal.ofReal y / 2)) ≤ ENNReal.ofReal |x - y| := by
    have hsub : Metric.eball (0 : ℝ) (ENNReal.ofReal x / 2) ⊆
        Metric.eball (0 : ℝ) (ENNReal.ofReal y / 2) :=
      Metric.eball_subset_eball (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hxy) 2)
    rw [symmDiff_def, Set.sdiff_eq_empty.2 hsub, empty_union,
      measure_sdiff hsub Metric.isOpen_eball.measurableSet.nullMeasurableSet
        (by rw [hvol]; exact ENNReal.ofReal_ne_top),
      hvol, hvol, ← ENNReal.ofReal_sub _ hx, abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
  rw [hofmax a, hofmax b]
  refine (le_total (max a 0) (max b 0) |>.elim (hle (le_max_right _ _)) fun hba ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_abs a b 0))
  rw [symmDiff_comm, abs_sub_comm]
  exact hle (le_max_right _ _) hba

/-- The annulus between two concentric open intervals of radii `0 ≤ r ≤ R` has length
`2 (R - r)`. -/
theorem volume_ball_sdiff_ball {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (x : ℝ) :
    volume (Metric.ball x R \ Metric.ball x r) = ENNReal.ofReal (2 * (R - r)) := by
  rw [measure_sdiff (Metric.ball_subset_ball hrR) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, Real.volume_ball, Real.volume_ball,
    ← ENNReal.ofReal_sub _ (by positivity), mul_sub]

/-- One-dimensional strip-length bound: `{t : ℝ | 0 < R - |t| ∧ R - |t| < δ}` consists of two
symmetric open intervals of total length at most `2 * δ`. -/
theorem volume_setOf_pos_sub_abs_lt_le (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    volume {t : ℝ | 0 < R - |t| ∧ R - |t| < δ} ≤ ENNReal.ofReal (2 * δ) := by
  have hTsub : {t : ℝ | 0 < R - |t| ∧ R - |t| < δ} ⊆
      Ioo (R - δ) R ∪ Ioo (-R) (-(R - δ)) := by
    intro t ht
    simp only [mem_ofPred_eq] at ht
    rcases ht with ⟨h1, h2⟩
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at h1 h2
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_neg ht0] at h1 h2
      exact Or.inr ⟨by linarith, by linarith⟩
  refine ((measure_mono hTsub).trans (measure_union_le _ _)).trans_eq ?_
  rw [Real.volume_Ioo, Real.volume_Ioo]
  have hlen1 : R - (R - δ) = δ := by ring
  have hlen2 : -(R - δ) - -R = δ := by ring
  rw [hlen1, hlen2, ← ENNReal.ofReal_add hδ.le hδ.le, two_mul]

/-- The annulus between the open intervals of radii `r` and `2r` about a point has length `2r`. -/
theorem volume_ball_two_mul_sdiff_ball (r x : ℝ) :
    volume (Metric.ball x (2 * r) \ Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [volume_ball_sdiff_ball hr (by linarith)]
    ring_nf
  · rw [Metric.ball_eq_empty.2 (by linarith), empty_sdiff, measure_empty,
      ENNReal.ofReal_of_nonpos (by linarith)]

/-- A permutation of the coordinates combined with sign changes, `x ↦ fun i => c i * x (e i)`
with `|c i| = 1`, preserves Lebesgue measure on `ι → ℝ`. -/
theorem volume_preserving_signedPerm {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (c : ι → ℝ)
    (hc : ∀ i, |c i| = 1) :
    MeasurePreserving (fun (x : ι → ℝ) i => c i * x (e i)) := by
  have hmul : MeasurePreserving (fun (y : ι → ℝ) i => c i * y i) :=
    volume_preserving_pi fun i => ⟨measurable_const_mul _, by
      rw [Real.map_volume_mul_left fun h0 => by simpa [h0] using hc i,
        abs_inv, hc i, inv_one, ENNReal.ofReal_one, one_smul]⟩
  exact hmul.comp
    (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _))

/-- The reflection `(s, t) ↦ (-s, t)` of the plane preserves Lebesgue measure. -/
theorem _root_.LinearIsometryEquiv.measurePreserving_negFst :
    MeasurePreserving (LinearIsometryEquiv.negFst ℝ ℝ ℝ) := by
  rw [LinearIsometryEquiv.coe_negFst, Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))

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
hyperplane slice `x k = t` of Lebesgue measure zero, hence are almost-everywhere disjoint. -/
theorem aeDisjoint_Icc_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (k : ι) (t : ℝ) :
    AEDisjoint volume (Icc a (Function.update b k t)) (Icc (Function.update a k t) b) := by
  have hsub : Icc a (Function.update b k t) ∩ Icc (Function.update a k t) b ⊆
      Icc (Function.update a k t) (Function.update b k t) := by
    rintro x ⟨⟨_, hx₁⟩, ⟨hx₂, _⟩⟩
    exact ⟨hx₂, hx₁⟩
  have hzero : volume (Icc (Function.update a k t) (Function.update b k t)) = 0 := by
    rw [Real.volume_Icc_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  exact measure_mono_null hsub hzero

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
/-- The part of `[a, b]` in the interval `ball y r = (y - r, y + r)` lies in
`[max a (y - r), b]`, so its length is at most `b - max a (y - r)`. -/
theorem volume_Icc_inter_ball_le {a b y r : ℝ} :
    volume (Icc a b ∩ ball y r) ≤ ENNReal.ofReal (b - max a (y - r)) := by
  rw [← Real.volume_Icc]
  refine measure_mono fun z ⟨hz, hz'⟩ => ?_
  rw [Real.ball_eq_Ioo] at hz'
  exact ⟨max_le hz.1 hz'.1.le, hz.2⟩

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

/-- Chebyshev-style point selection on `(0, δ)`: if `∫⁻ r in Ioo 0 δ, f r ≤ δ * B` with `δ > 0`
and `B ≠ ∞`, then `f r ≤ B + δ` for some `r ∈ (0, δ)`. -/
theorem exists_mem_Ioo_le_add_of_setLIntegral_le {f : ℝ → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) (h : ∫⁻ r in Ioo 0 δ, f r ≤ ENNReal.ofReal δ * B) :
    ∃ r ∈ Ioo (0 : ℝ) δ, f r ≤ B + ENNReal.ofReal δ := by
  by_contra! hgt
  have hle : ENNReal.ofReal δ * B + ENNReal.ofReal δ * ENNReal.ofReal δ ≤ ENNReal.ofReal δ * B := by
    have h1 : ENNReal.ofReal δ * (B + ENNReal.ofReal δ) =
        ∫⁻ _ in Ioo 0 δ, (B + ENNReal.ofReal δ) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    rw [← mul_add, h1]
    exact (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ (hgt r hr).le).trans h
  have h0 : ENNReal.ofReal δ * ENNReal.ofReal δ = 0 := nonpos_iff_eq_zero.1 <|
    WithTop.le_of_add_le_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
      (hle.trans_eq (add_zero _).symm)
  exact mul_ne_zero (by positivity) (by positivity) h0

end TauCeti

/-- An order-connected subset of `ℝ` of positive finite volume agrees almost everywhere with a
nonempty bounded open interval. -/
theorem Set.OrdConnected.exists_ae_eq_Ioo {I : Set ℝ} (hI : I.OrdConnected) (h0 : volume I ≠ 0)
    (hfin : volume I ≠ ∞) : ∃ a b, a < b ∧ I =ᵐ[volume] Ioo a b := by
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
