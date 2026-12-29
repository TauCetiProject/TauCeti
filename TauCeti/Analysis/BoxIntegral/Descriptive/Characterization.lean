/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
import TauCeti.Analysis.BoxIntegral.Descriptive.Addition
import TauCeti.Analysis.BoxIntegral.Descriptive.Primitive
import TauCeti.Analysis.BoxIntegral.Oriented.Hake
import TauCeti.Analysis.BoxIntegral.Oriented.Measurable
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The descriptive characterization of the Henstock–Kurzweil integral

A function `F` is, up to the constant `F a`, the indefinite Henstock–Kurzweil integral of
`f : ℝ → ℝ` on `[a, b]` if and only if `F` is generalized absolutely continuous in the restricted
sense (`ACG*`) on `[a, b]` and has derivative `f x` at almost every `x ∈ [a, b]`. This identifies
the Henstock–Kurzweil integral with the restricted Denjoy integral, whose definition is the right
side of the equivalence.

## Main results

* `TauCeti.hasHenstockIntervalIntegral_iff_isACGStarOn`: the descriptive characterization.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994,
  Chapter V, p. 83.
* S. Saks, *Theory of the Integral*, Chapter VIII.
-/

public section

open BoxIntegral

namespace TauCeti

open Set Filter Topology MeasureTheory TauCeti.BoxIntegral
open scoped ENNReal Pointwise

variable {f F : ℝ → ℝ} {a b : ℝ} {P Z : Set ℝ}

/-- Let `(xᵢ, yᵢ)` be finitely many disjoint open intervals and `yᵢ ≤ qᵢ`. They can be extended to
disjoint intervals `(xᵢ, zᵢ)` with `yᵢ ≤ zᵢ ≤ qᵢ` such that each `zᵢ` is `qᵢ` or one of the left
endpoints `xⱼ`. -/
private theorem exists_pairwiseDisjoint_Ioo_extension {ι : Type*} {t : Finset ι} {x y q : ι → ℝ}
    (hyq : ∀ i ∈ t, y i ≤ q i) (hdisj : (t : Set ι).PairwiseDisjoint fun i ↦ Ioo (x i) (y i)) :
    ∃ z : ι → ℝ, (∀ i ∈ t, y i ≤ z i ∧ z i ≤ q i ∧ (z i = q i ∨ ∃ j ∈ t, x j = z i)) ∧
      (t : Set ι).PairwiseDisjoint fun i ↦ Ioo (x i) (z i) := by
  classical
  -- stop at the first left endpoint `x j ≥ y i` or at `q i`, whichever comes first
  let T (i : ι) : Finset ℝ := insert (q i) ((t.image x).filter (y i ≤ ·))
  let z (i : ι) : ℝ := (T i).min' (Finset.insert_nonempty _ _)
  have hzT (i : ι) : z i = q i ∨ (∃ j ∈ t, x j = z i) ∧ y i ≤ z i := by
    simpa only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_image] using
      (T i).min'_mem (Finset.insert_nonempty _ _)
  have hz (i j : ι) (hj : j ∈ t) (hij : y i ≤ x j) : z i ≤ x j :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem x hj, hij⟩))
  refine ⟨z, fun i hi ↦ ⟨(hzT i).elim (fun h ↦ (hyq i hi).trans_eq h.symm) And.right,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), (hzT i).imp_right And.left⟩,
    fun i hi j hj hij ↦ ?_⟩
  have hd := hdisj hi hj hij
  simp only [Function.onFun, Ioo_disjoint_Ioo, min_le_iff, le_max_iff] at hd ⊢
  rcases hd with (h | h) | h | h
  exacts [.inl (.inl (hz i i hi h)), .inl (.inr (hz j i hi h)), .inr (.inl (hz i j hj h)),
    .inr (.inr (hz j j hj h))]

/-- If `F` is `AC*` on `P` and `Z ⊆ P` is a null set each of whose points is a limit of points of
`P` from the right, then the increments of `F` over nonoverlapping intervals `[xᵢ, yᵢ]` with
`xᵢ ∈ Z` have small sum, provided that the intervals are short, depending on `xᵢ`. The points `yᵢ`
need not lie in `P`. -/
private theorem AbsContStarOn.exists_pos_sum_abs_sub_le_right {ι : Type*} (h : AbsContStarOn F P)
    (hZP : Z ⊆ P) (hZ : volume Z = 0) (hacc : ∀ x ∈ Z, 𝓝[P ∩ Ioi x] x ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ x, 0 < δ x) ∧ ∀ (s : Finset ι) (x y : ι → ℝ),
      (∀ i ∈ s, x i ∈ Z ∧ x i ≤ y i ∧ y i - x i ≤ δ (x i)) →
      (s : Set ι).PairwiseDisjoint (fun i ↦ Ioo (x i) (y i)) →
      ∑ i ∈ s, |F (y i) - F (x i)| ≤ ε := by
  classical
  obtain ⟨η, hη, hsum⟩ := h.exists_sum_ediam_lt (ι := ι) hε
  obtain ⟨G, hZG, hG, hGη⟩ :=
    Z.exists_isOpen_lt_of_lt (ENNReal.ofReal η) (by rwa [hZ, ENNReal.ofReal_pos])
  -- a point `q x` of `P` to the right of `x`, with `[x, q x)` inside the small open set `G`
  have hq (x : ℝ) (hx : x ∈ Z) : ∃ q ∈ P, x < q ∧ Ico x q ⊆ G := by
    obtain ⟨u, hxu, hu⟩ := exists_Ico_subset_of_mem_nhds (hG.mem_nhds (hZG hx)) (exists_gt x)
    have := neBot_iff.2 (hacc x hx)
    obtain ⟨q, ⟨hqP, hxq⟩, hqu⟩ := (eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxu)) : ∀ᶠ q in 𝓝[P ∩ Ioi x] x, _).exists
    exact ⟨q, hqP, hxq, (Ico_subset_Ico_right (le_of_lt hqu)).trans hu⟩
  choose! q hqP hxq hqG using hq
  refine ⟨fun x ↦ if x ∈ Z then q x - x else 1, fun x ↦ ?_, fun s x y hs hdisj ↦ ?_⟩
  · beta_reduce
    split_ifs with hx
    exacts [sub_pos.2 (hxq x hx), one_pos]
  have hyq (i : ι) (hi : i ∈ s) : y i ≤ q (x i) := by
    obtain ⟨hxZ, -, hδ⟩ := hs i hi
    beta_reduce at hδ
    rw [ite_eq_left hxZ] at hδ
    linarith
  -- enlarge `[x i, y i]` to an interval `[x i, z i]` with endpoints in `P`
  obtain ⟨z, hz, hdisj'⟩ := exists_pairwiseDisjoint_Ioo_extension hyq hdisj
  have hzP (i : ι) (hi : i ∈ s) : z i ∈ P := by
    rcases (hz i hi).2.2 with h | ⟨j, hj, h⟩
    · exact h ▸ hqP _ (hs i hi).1
    · exact h ▸ hZP (hs j hj).1
  have hxz (i : ι) (hi : i ∈ s) : x i ≤ z i := (hs i hi).2.1.trans (hz i hi).1
  have hlen : ∑ i ∈ s, (z i - x i) < η := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hη,
      ENNReal.ofReal_sum_of_nonneg fun i hi ↦ sub_nonneg.2 (hxz i hi)]
    simp only [← Real.volume_Ioo]
    rw [← measure_biUnion_finset hdisj' fun _ _ ↦ measurableSet_Ioo]
    exact (measure_mono (iUnion₂_subset fun i hi ↦ Ioo_subset_Ico_self.trans
      ((Ico_subset_Ico_right (hz i hi).2.1).trans (hqG _ (hs i hi).1)))).trans_lt hGη
  have hosc := hsum s (fun i ↦ (x i, z i))
    (fun i hi ↦ ⟨hZP (hs i hi).1, hzP i hi, hxz i hi⟩) hdisj' hlen
  rw [← ENNReal.ofReal_le_ofReal_iff hε.le, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hosc.le
  rw [← Real.dist_eq, ← edist_dist]
  exact Metric.edist_le_ediam_of_mem
    (mem_image_of_mem F ⟨(hs i hi).2.1, (hz i hi).1⟩)
    (mem_image_of_mem F (left_mem_Icc.2 (hxz i hi)))

/-- The left-sided version of `AbsContStarOn.exists_pos_sum_abs_sub_le_right`, for nonoverlapping
intervals `[yᵢ, xᵢ]` with `xᵢ ∈ Z`. -/
private theorem AbsContStarOn.exists_pos_sum_abs_sub_le_left {ι : Type*} (h : AbsContStarOn F P)
    (hZP : Z ⊆ P) (hZ : volume Z = 0) (hacc : ∀ x ∈ Z, 𝓝[P ∩ Iio x] x ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ x, 0 < δ x) ∧ ∀ (s : Finset ι) (x y : ι → ℝ),
      (∀ i ∈ s, x i ∈ Z ∧ y i ≤ x i ∧ x i - y i ≤ δ (x i)) →
      (s : Set ι).PairwiseDisjoint (fun i ↦ Ioo (y i) (x i)) →
      ∑ i ∈ s, |F (y i) - F (x i)| ≤ ε := by
  have hacc' (x : ℝ) (hx : x ∈ -Z) : 𝓝[-P ∩ Ioi x] x ≠ ⊥ := by
    have := neBot_iff.2 (hacc (-x) hx)
    have hmaps : MapsTo Neg.neg (P ∩ Iio (-x)) (-P ∩ Ioi x) := fun t ht ↦
      ⟨neg_mem_neg.2 ht.1, lt_neg_of_lt_neg ht.2⟩
    have hlim := (continuous_neg.continuousWithinAt (x := -x)).tendsto_nhdsWithin hmaps
    rw [neg_neg] at hlim
    exact hlim.neBot.ne
  obtain ⟨δ, hδ, hsum⟩ := h.comp_neg.exists_pos_sum_abs_sub_le_right (ι := ι) (Z := -Z)
    (neg_subset_neg.2 hZP) (by rwa [Measure.measure_neg]) hacc' hε
  refine ⟨fun x ↦ δ (-x), fun x ↦ hδ _, fun s x y hs hdisj ↦ ?_⟩
  simpa only [neg_neg] using hsum s (fun i ↦ -x i) (fun i ↦ -y i)
    (fun i hi ↦ ⟨neg_mem_neg.2 (hs i hi).1, neg_le_neg (hs i hi).2.1,
      by simpa only [neg_sub_neg] using (hs i hi).2.2⟩)
    fun i hi j hj hij ↦ by
      simpa only [Function.onFun, neg_preimage, neg_Ioo] using
        (hdisj hi hj hij).preimage Neg.neg

/-- Riemann sums with tags at points where `F` has derivative `f` are close to the increments of
`F`. -/
private theorem exists_gauge_of_hasDerivAt (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ),
      ∀ π : TaggedPrepartition (intervalBox a b hab), π.IsHenstock → π.IsSubordinate r →
        (∀ J ∈ π, HasDerivAt F (f (π.tag J 0)) (π.tag J 0)) →
        ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
          (F (J.upper 0) - F (J.lower 0)))‖ ≤ ε := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hc : 0 < ε / (b - a) := div_pos hε hba
  have hδ (x : ℝ) : ∃ δ > 0, HasDerivAt F (f x) x →
      ∀ y, |y - x| ≤ δ → |F y - F x - (y - x) * f x| ≤ ε / (b - a) * |y - x| := by
    by_cases hx : HasDerivAt F (f x) x
    · obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
        ((hasDerivAt_iff_isLittleO.1 hx).def hc)
      exact ⟨δ, hδ, fun _ y hy ↦ h (Metric.mem_closedBall.2 hy)⟩
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim⟩
  choose δ hδ hF using hδ
  refine ⟨fun x ↦ ⟨δ (x 0), hδ _⟩, fun π hH hs ht ↦ ?_⟩
  have hJ (J : Box (Fin 1)) (hJ : J ∈ π.boxes) :
      ‖(J.upper 0 - J.lower 0) • f (π.tag J 0) - (F (J.upper 0) - F (J.lower 0))‖ ≤
        ε / (b - a) * (J.upper 0 - J.lower 0) := by
    obtain ⟨-, -, ⟨hlt, htu⟩, hl, hu⟩ := hH.bounds_fin_one hs hJ
    have h₁ := hF _ (ht J hJ) (J.upper 0) (by rwa [abs_of_nonneg (sub_nonneg.2 htu)])
    have h₂ := hF _ (ht J hJ) (J.lower 0)
      (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlt)])
    rw [abs_of_nonneg (sub_nonneg.2 htu), abs_le] at h₁
    rw [abs_sub_comm (J.lower 0), abs_of_nonneg (sub_nonneg.2 hlt), abs_le] at h₂
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (norm_sum_le_of_le _ hJ).trans ?_
  rw [← Finset.mul_sum]
  have hlen := sum_sub_le_of_pairwiseDisjoint_Ioo (s := π.boxes)
    (I := fun J ↦ (J.lower 0, J.upper 0)) hab.le
    (fun J hJ ↦ by
      obtain ⟨hl, hu, -⟩ := hH.bounds_fin_one hs hJ
      rw [intervalBox_lower] at hl
      rw [intervalBox_upper] at hu
      exact ⟨hl, J.lower_le_upper 0, hu⟩) π.pairwiseDisjoint_Ioo_fin_one
  calc ε / (b - a) * ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) ≤ ε / (b - a) * (b - a) := by gcongr
    _ = ε := div_mul_cancel₀ _ hba.ne'

/-- Let `F` be `AC*` on `P` and `N` a null set. For fine Henstock prepartitions whose tags are
points of `P ∩ N` and limits of points of `P` from both sides, the sums of the increments of `F` and
the Riemann sums of an arbitrary function `f` are close. (Both are small.) -/
private theorem AbsContStarOn.exists_gauge (h : AbsContStarOn F P) (hab : a < b)
    {N : Set ℝ} (hN : volume N = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ),
      ∀ π : TaggedPrepartition (intervalBox a b hab), π.IsHenstock → π.IsSubordinate r →
        (∀ J ∈ π, π.tag J 0 ∈ {x ∈ P ∩ N | 𝓝[P ∩ Ioi x] x ≠ ⊥ ∧ 𝓝[P ∩ Iio x] x ≠ ⊥}) →
        ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
          (F (J.upper 0) - F (J.lower 0)))‖ ≤ ε := by
  have hε' : 0 < ε / 3 := by positivity
  set Z : Set ℝ := {x ∈ P ∩ N | 𝓝[P ∩ Ioi x] x ≠ ⊥ ∧ 𝓝[P ∩ Iio x] x ≠ ⊥}
  have hZP : Z ⊆ P := fun _ hx ↦ hx.1.1
  have hZ : volume Z = 0 := measure_mono_null (fun _ hx ↦ hx.1.2) hN
  -- the function equal to `f` on the null set `Z` and to `0` elsewhere has integral `0`
  obtain ⟨r₀, h₀⟩ := norm_sum_sub_le_of_hasHenstockIntervalIntegral (f := Z.indicator f)
    (F := fun _ ↦ 0) hab (fun x _ ↦ (hasHenstockIntervalIntegral_zero a x).congr_ae
      (ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.1 hZ).mono fun y hy ↦
        (indicator_of_notMem hy f).symm))) hε'
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    h.exists_pos_sum_abs_sub_le_right (ι := Box (Fin 1)) hZP hZ (fun _ hx ↦ hx.2.1) hε'
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    h.exists_pos_sum_abs_sub_le_left (ι := Box (Fin 1)) hZP hZ (fun _ hx ↦ hx.2.2) hε'
  let r₁ (x : Fin 1 → ℝ) : Ioi (0 : ℝ) := ⟨min (δ₁ (x 0)) (δ₂ (x 0)), lt_min (hδ₁ _) (hδ₂ _)⟩
  refine ⟨fun x ↦ min (r₀ x) (r₁ x), fun π hH hs ht ↦ ?_⟩
  have hb (J : Box (Fin 1)) (hJ : J ∈ π.boxes) :=
    hH.bounds_fin_one (r := r₁) (hs.mono' fun _ _ ↦ min_le_right _ _) hJ
  have hdisj := π.pairwiseDisjoint_Ioo_fin_one
  have hright := h₁ π.boxes (fun J ↦ π.tag J 0) (fun J ↦ J.upper 0)
    (fun J hJ ↦ ⟨ht J hJ, (hb J hJ).2.2.1.2, (hb J hJ).2.2.2.2.trans (min_le_left _ _)⟩)
    (hdisj.mono_on fun J hJ ↦ Ioo_subset_Ioo_left (hb J hJ).2.2.1.1)
  have hleft := h₂ π.boxes (fun J ↦ π.tag J 0) (fun J ↦ J.lower 0)
    (fun J hJ ↦ ⟨ht J hJ, (hb J hJ).2.2.1.1, (hb J hJ).2.2.2.1.trans (min_le_right _ _)⟩)
    (hdisj.mono_on fun J hJ ↦ Ioo_subset_Ioo_right (hb J hJ).2.2.1.2)
  have hsum : ‖∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) • f (π.tag J 0)‖ ≤ ε / 3 := by
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun J hJ ↦ ?_))
      (h₀ π hH (hs.mono' fun _ _ ↦ min_le_left _ _))
    rw [indicator_of_mem (ht J hJ), sub_zero, sub_zero]
  have hincr : ‖∑ J ∈ π.boxes, (F (J.upper 0) - F (J.lower 0))‖ ≤ ε / 3 + ε / 3 := by
    refine (norm_sum_le_of_le _ fun J _ ↦ ?_).trans
      (Finset.sum_add_distrib.trans_le (add_le_add hright hleft))
    rw [Real.norm_eq_abs, abs_sub_comm (F (J.lower 0))]
    exact abs_sub_le _ _ _
  rw [Finset.sum_sub_distrib]
  linarith [norm_sub_le (∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) • f (π.tag J 0))
    (∑ J ∈ π.boxes, (F (J.upper 0) - F (J.lower 0)))]

/-- If `F` is `ACG*` on `[a, b]` with derivative `f` almost everywhere, then `f` has integral
`F b - F a` on `[a, b]`. -/
private theorem IsACGStarOn.hasHenstockIntervalIntegral (hab : a ≤ b)
    (hF : IsACGStarOn F (Icc a b)) (hd : ∀ᵐ x, x ∈ Icc a b → HasDerivAt F (f x) x) :
    HasHenstockIntervalIntegral f a b (F b - F a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨hc, S, hS, hAC⟩ := hF
  -- the points of the pieces `S n` isolated in `S n` from one side
  let C : Set ℝ := ⋃ n, {x ∈ S n | 𝓝[S n ∩ Ioi x] x = ⊥} ∪ {x ∈ S n | 𝓝[S n ∩ Iio x] x = ⊥}
  have hC : C.Countable := countable_iUnion fun n ↦
    countable_setOfPred_isolated_right_within.union countable_setOfPred_isolated_left_within
  have := hC.to_subtype
  -- the tags at which `F` is differentiable, the other ones in each piece, and those in `C`
  let V : Option (ℕ ⊕ C) → Set (Fin 1 → ℝ)
    | none => {x | HasDerivAt F (f (x 0)) (x 0)}
    | some (.inl n) => {x | x 0 ∈ (S n \ {t | HasDerivAt F (f t) t}) \ C}
    | some (.inr c) => {x | x 0 = c}
  have h := hasIntegral_of_countable_cover (I := intervalBox a b hab)
    (K := fun _ ↦ intervalBox a b hab) (S := V) (f := f) (G := F) (fun x hx ↦ ?_) ?_
  · simpa only [intervalBox_lower, intervalBox_upper] using
      (hasHenstockIntervalIntegral_iff_of_lt hab).2 h
  · suffices ∃ k, x ∈ V k from this.imp fun k hk ↦ ⟨hk, 1, one_pos, inter_subset_left⟩
    rw [mem_Icc_intervalBox] at hx
    by_cases hxF : HasDerivAt F (f (x 0)) (x 0)
    · exact ⟨none, hxF⟩
    by_cases hxC : x 0 ∈ C
    · exact ⟨some (.inr ⟨x 0, hxC⟩), rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hS ▸ hx)
    exact ⟨some (.inl n), ⟨hn, hxF⟩, hxC⟩
  rintro (_ | n | x) ε hε
  · exact exists_gauge_of_hasDerivAt hab hε
  · obtain ⟨r, hr⟩ := (hAC n).exists_gauge hab (ae_iff.1 hd) hε
    refine ⟨r, fun π hH hs ht ↦ hr π hH hs fun J hJ ↦ ?_⟩
    obtain ⟨⟨hSn, hJF⟩, hJC⟩ := ht J hJ
    exact ⟨⟨hSn, fun h ↦ hJF (h (hS ▸ mem_iUnion.2 ⟨n, hSn⟩))⟩,
      fun h ↦ hJC (mem_iUnion.2 ⟨n, Or.inl ⟨hSn, h⟩⟩),
      fun h ↦ hJC (mem_iUnion.2 ⟨n, Or.inr ⟨hSn, h⟩⟩)⟩
  · have hx : (x : ℝ) ∈ Icc a b := by
      obtain ⟨n, hn⟩ := mem_iUnion.1 x.property
      exact hS ▸ mem_iUnion.2 ⟨n, hn.elim (·.1) (·.1)⟩
    obtain ⟨r, hr⟩ := (intervalBox a b hab).exists_radius_norm_sum_sub_le_of_continuousWithinAt
      (f := f) (G := F) (c := x)
      (by simpa only [intervalBox_lower, intervalBox_upper] using hc x hx) hε
    exact ⟨fun _ ↦ r, hr⟩

/-- **The descriptive characterization of the Henstock–Kurzweil integral.** The function
`x ↦ F x - F a` is the indefinite Henstock–Kurzweil integral of `f` on `[a, b]` if and only if `F`
is `ACG*` on `[a, b]` and has derivative `f x` at almost every `x ∈ [a, b]`. (For `b < a` both
sides hold for all `f` and `F`.) -/
theorem hasHenstockIntervalIntegral_iff_isACGStarOn :
    (∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x - F a)) ↔
      IsACGStarOn F (Icc a b) ∧ ∀ᵐ x, x ∈ Icc a b → HasDerivAt F (f x) x := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hF, hd⟩ x hx ↦ ?_⟩
  · have hconst : IsACGStarOn (fun _ ↦ F a) (Icc a b) :=
      (AbsContStarOn.of_ediam_le (K := 0) fun c _ d _ _ ↦ by
        simp [Metric.ediam_subsingleton]).isACGStarOn continuousOn_const
    simpa only [Pi.add_def, sub_add_cancel] using (isACGStarOn_henstockPrimitive h).add hconst
  · filter_upwards [ae_hasDerivAt_henstockPrimitive h,
      (Ioo_ae_eq_Icc (μ := volume) (a := a) (b := b)).mem_iff]
      with x hx hIoo hxI
    simpa only [sub_add_cancel] using (hx (hIoo.2 hxI)).add_const (F a)
  · have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    exact (hF.mono hsub).hasHenstockIntervalIntegral hx.1
      (hd.mono fun y hy hyx ↦ hy (hsub hyx))

end TauCeti
