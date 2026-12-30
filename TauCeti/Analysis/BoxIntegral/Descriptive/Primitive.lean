/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.BoxIntegral.Descriptive.BanachZarecki
import TauCeti.Analysis.BoxIntegral.Oriented.Primitive
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Indefinite Henstock–Kurzweil integrals are ACG*

The indefinite Henstock–Kurzweil integral of a function on `[a, b]` is generalized absolutely
continuous in the restricted sense (`ACG*`) on `[a, b]`. Unlike the indefinite Lebesgue integral, it
need not be absolutely continuous. This is one half of the identification of the
Henstock–Kurzweil integral with the restricted Denjoy integral.

By the Saks–Henstock lemma for oscillations, the primitive has finite restricted variation on
countably many sets covering `[a, b]`, on each of which the integrand is bounded and the gauge is
bounded below. The same lemma, applied after changing the integrand to `0` on a given null set,
shows that the primitive has Lusin's property (N). For a continuous function on `[a, b]` these two
properties give `ACG*`.

## Main results

* `TauCeti.isACGStarOn_henstockPrimitive`: the indefinite Henstock–Kurzweil integral is `ACG*`.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994,
  Chapter V, p. 83.
* S. Saks, *Theory of the Integral*, Chapter VIII.
-/

public section

namespace TauCeti

open Set MeasureTheory TauCeti.BoxIntegral
open scoped ENNReal

variable {f F : ℝ → ℝ} {a b : ℝ}

/-- The indefinite Henstock–Kurzweil integral is `VBG*`. -/
private theorem isVBGStarOn_henstockPrimitive
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) : IsVBGStarOn F (Icc a b) := by
  obtain ⟨δ, hδ, hsum⟩ :=
    exists_pos_sum_ediam_image_le_of_hasHenstockIntervalIntegral hF one_pos
  -- `T (n, k)`: the points `x` of `[a, b] ∩ [k / (n + 1), (k + 1) / (n + 1))` with `|f x| ≤ n` and
  -- `1 / (n + 1) ≤ δ x`
  let T : ℕ × ℤ → Set ℝ := fun q ↦
    {x ∈ Icc a b | ⌊x * (q.1 + 1)⌋ = q.2 ∧ |f x| ≤ q.1 ∧ 1 ≤ δ x * (q.1 + 1)}
  refine (IsVBGStarOn.iUnion (S := T) fun q ↦ .of_eVariationStarOn_ne_top ?_).mono fun x hx ↦ ?_
  · refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * (1 + q.1 * (b - a))))
      ENNReal.ofReal_ne_top (eVariationStarOn_le_iff.2 fun p hp ↦ ?_)
    rcases lt_or_ge b a with hba | hab
    · -- there is no interval with endpoints in `∅`
      have hT : T q = ∅ := eq_empty_of_subset_empty fun x hx ↦ (hx.1.1.trans hx.1.2).not_gt hba
      have hp0 : p.1 = 0 := Nat.eq_zero_of_not_pos fun h ↦ by simpa [hT] using (hp.1 0 h).1
      simp [hp0]
    have hn : (0 : ℝ) < q.1 + 1 := by positivity
    refine (hsum (Finset.range p.1) (fun i ↦ (p.2 i).1) p.2 (fun i hi ↦ ?_) hp.2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨hc, hd, hcd⟩ := hp.1 i (Finset.mem_range.1 hi)
      refine ⟨left_mem_Icc.2 hcd, Icc_subset_Icc hc.1.1 hd.1.2, ?_⟩
      have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (hd.2.1.trans hc.2.1.symm)
      rw [← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hcd) hn.le)] at hlt
      exact le_of_mul_le_mul_right (hlt.le.trans hc.2.2.2) hn
    · have hlen := sum_sub_le_of_pairwiseDisjoint_Ioo (s := Finset.range p.1) (I := p.2) hab
        (fun i hi ↦ ?_) hp.2
      · have hle : ∑ i ∈ Finset.range p.1, |f (p.2 i).1| * ((p.2 i).2 - (p.2 i).1) ≤
            ∑ i ∈ Finset.range p.1, q.1 * ((p.2 i).2 - (p.2 i).1) :=
          Finset.sum_le_sum fun i hi ↦
            have h := hp.1 i (Finset.mem_range.1 hi)
            mul_le_mul_of_nonneg_right h.1.2.2.1 (sub_nonneg.2 h.2.2)
        rw [← Finset.mul_sum] at hle
        gcongr
        exact hle.trans (mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg _))
      · obtain ⟨hc, hd, hcd⟩ := hp.1 i (Finset.mem_range.1 hi)
        exact ⟨hc.1.1, hcd, hd.1.2⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (max |f x| (δ x)⁻¹)
    refine mem_iUnion.2 ⟨(n, ⌊x * (n + 1)⌋), hx, rfl, (le_max_left _ _).trans hn.le, ?_⟩
    have h := (inv_lt_iff_one_lt_mul₀' (hδ x)).1 ((le_max_right _ _).trans_lt hn)
    linarith [hδ x]

/-- If the oscillations of `F` on finitely many nonoverlapping subintervals of `[a, b]` of length at
most `(b - a) / (n + 1)`, each containing a point of `T`, sum to at most `C`, then the image of `T`
has measure at most `C`: cut `[a, b]` into `n + 1` intervals of equal length. -/
private theorem volume_image_le_of_forall_sum_ediam_le (hab : a ≤ b) {T : Set ℝ} (hT : T ⊆ Icc a b)
    {C : ℝ≥0∞} (n : ℕ)
    (h : ∀ (s : Finset ℕ) (x : ℕ → ℝ) (I : ℕ → ℝ × ℝ),
      (∀ k ∈ s, x k ∈ T ∧ x k ∈ Icc (I k).1 (I k).2 ∧ Icc (I k).1 (I k).2 ⊆ Icc a b ∧
        (I k).2 - (I k).1 ≤ (b - a) / (n + 1)) →
      (s : Set ℕ).PairwiseDisjoint (fun k ↦ Ioo (I k).1 (I k).2) →
      ∑ k ∈ s, Metric.ediam (F '' Icc (I k).1 (I k).2) ≤ C) :
    volume (F '' T) ≤ C := by
  classical
  let t : ℕ → ℝ := fun k ↦ a + k * ((b - a) / (n + 1))
  have ht : Monotone t := fun k l hkl ↦ by
    simp only [t]
    gcongr
  have ht₀ : t 0 = a := by simp [t]
  have ht₁ : t (n + 1) = b := by
    simp only [t]
    push_cast
    field_simp
    ring
  -- keep the intervals which meet `T`
  let s := (Finset.range (n + 1)).filter fun k ↦ (T ∩ Icc (t k) (t (k + 1))).Nonempty
  have hs (k : ℕ) (hk : k ∈ s) : (T ∩ Icc (t k) (t (k + 1))).Nonempty := (Finset.mem_filter.1 hk).2
  choose! x hx using hs
  have hcover : F '' T ⊆ ⋃ k ∈ s, F '' Icc (t k) (t (k + 1)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, hk, hzk⟩ : ∃ k < n + 1, z ∈ Icc (t k) (t (k + 1)) := by
      rcases (hT hz).1.eq_or_lt with rfl | haz
      · exact ⟨0, n.succ_pos, ht₀.le, ht₀.ge.trans (ht (Nat.zero_le 1))⟩
      · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1
          (Ioc_subset_biUnion_Ioc (n + 1) t ⟨ht₀.trans_lt haz, (hT hz).2.trans_eq ht₁.symm⟩)
        exact ⟨k, Finset.mem_range.1 hk, Ioc_subset_Icc_self hzk⟩
    exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, z, hz, hzk⟩,
      mem_image_of_mem F hzk⟩
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ Real.volume_le_diam _).trans (h s x
      (fun k ↦ (t k, t (k + 1))) (fun k hk ↦ ⟨(hx k hk).1, (hx k hk).2, ?_, le_of_eq ?_⟩)
      ((Monotone.pairwise_disjoint_on_Ioo_succ ht).set_pairwise _))))
  · have hk' : k + 1 ≤ n + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    exact Icc_subset_Icc (ht₀.ge.trans (ht k.zero_le)) ((ht hk').trans_eq ht₁)
  · simp only [t]
    push_cast
    ring

/-- The indefinite Henstock–Kurzweil integral has Lusin's property (N). -/
private theorem hasLusinN_henstockPrimitive
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) : HasLusinN F (Icc a b) := by
  refine hasLusinN_def.2 fun Z hZab hZ ↦ ?_
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba, subset_empty_iff] at hZab
    simp [hZab]
  -- the values of the integrand on the null set `Z` do not matter
  have hF' (x : ℝ) (hx : x ∈ Icc a b) :
      HasHenstockIntervalIntegral (Zᶜ.indicator f) a x (F x) := by
    refine (hF x hx).congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ] with y hy
    rw [indicator_of_mem (mem_compl hy)]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_sum_ediam_image_le_of_hasHenstockIntervalIntegral hF'
    (half_pos (NNReal.coe_pos.2 hε))
  -- `Z` is the increasing union of the sets `T n` where the gauge is at least `(b - a) / (n + 1)`
  let T : ℕ → Set ℝ := fun n ↦ {x ∈ Z | (b - a) / (n + 1) ≤ δ x}
  have hT : Monotone fun n ↦ F '' T n := fun m n hmn ↦
    image_mono fun x hx ↦ ⟨hx.1, le_trans (by gcongr) hx.2⟩
  have hTZ : Z = ⋃ n, T n := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun n x hx ↦ hx.1)
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ x)
    refine mem_iUnion.2 ⟨n, hx, (div_le_iff₀ (by positivity)).2 ?_⟩
    rw [div_lt_iff₀ (hδ x)] at hn
    linarith [hδ x]
  rw [hTZ, image_iUnion, hT.measure_iUnion]
  refine iSup_le fun n ↦ volume_image_le_of_forall_sum_ediam_le (T := T n) hab
    (fun x hx ↦ hZab hx.1) n fun s x I hI hdisj ↦ ?_
  refine (hsum s x I (fun k hk ↦ ⟨(hI k hk).2.1, (hI k hk).2.2.1,
    (hI k hk).2.2.2.trans (hI k hk).1.2⟩) hdisj).trans_eq ?_
  rw [Finset.sum_eq_zero fun k hk ↦ ?_]
  · rw [add_zero, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]
  · rw [indicator_of_notMem (notMem_compl_iff.2 (hI k hk).1.1), abs_zero, zero_mul]

/-- **Primitives are `ACG*`.** If `F x` is the Henstock–Kurzweil integral of `f` on `[a, x]` for
every `x ∈ [a, b]`, then `F` is `ACG*` on `[a, b]`. -/
theorem isACGStarOn_henstockPrimitive
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) : IsACGStarOn F (Icc a b) :=
  (isACGStarOn_iff_isVBGStarOn_and_hasLusinN ordConnected_Icc (continuousOn_henstockPrimitive hF)
    isClosed_Icc Subset.rfl).2 ⟨isVBGStarOn_henstockPrimitive hF, hasLusinN_henstockPrimitive hF⟩

end TauCeti
