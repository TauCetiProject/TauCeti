/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Integrated rearrangements of disjoint sums

A common affine upper bound on the integrated rearrangements of two a.e. disjoint functions
gives a bound on their sum with twice the intercept and the same slope. Applying this
to a supporting line at `t / 2` gives the estimate `2 ψ(t / 2)` for a concave gauge `ψ`.

## Main declaration

* `MeasureTheory.Measure.lintegral_decreasingRearrangement_add_le_of_disjoint`

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 3.27.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.lintegral_rearr_add_le_of_disjoint`
  and its affine-bound argument (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Space/Disjoint.lean>
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem setLIntegral_Ioi_zero_eq_iSup_nat (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), g r = ⨆ n : ℕ, ∫⁻ r in Ioc 0 (n : ℝ), g r := by
  have hu : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 (n : ℝ) := by
    ext r
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun hr ↦ let ⟨n, hn⟩ := exists_nat_ge r; ⟨n, hr, hn⟩,
      fun ⟨_, hr, _⟩ ↦ hr⟩
  rw [hu, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun m n hmn ↦ Ioc_subset_Ioc le_rfl (by exact_mod_cast hmn))]

private theorem setLIntegral_tsub_decreasingRearrangement_le_of_affine_bound
    {f : α → ℝ≥0∞} {a l : ℝ} (hl : 0 ≤ l)
    (hb : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement f r) ≤
      ENNReal.ofReal (a + l * s)) (n : ℕ) :
    ∫⁻ r in Ioc 0 (n : ℝ), (μ.decreasingRearrangement f r - ENNReal.ofReal l) ≤
      ENNReal.ofReal a := by
  set c := ENNReal.ofReal l
  let d := μ {x | c < f x}
  let m := (min (ENNReal.ofReal n) d).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmfin : min (ENNReal.ofReal n) d ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have hmn : m ≤ n := by
    simpa only [m, ENNReal.toReal_ofReal (Nat.cast_nonneg n)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left (ENNReal.ofReal n) d)
  have htail : ∀ r ∈ Ioc m (n : ℝ), μ.decreasingRearrangement f r - c = 0 := by
    intro r hr
    apply tsub_eq_zero_of_le
    rw [μ.decreasingRearrangement_le_iff]
    have hlt : ENNReal.ofReal m < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff (hm0.trans_lt hr.1)).2 hr.1
    rw [ENNReal.ofReal_toReal hmfin] at hlt
    rcases min_choice (ENNReal.ofReal n) d with he | he
    · rw [he] at hlt
      exact (hlt.not_ge (ENNReal.ofReal_le_ofReal hr.2)).elim
    · rw [he] at hlt
      exact hlt.le
  rw [← Ioc_union_Ioc_eq_Ioc hm0 hmn, lintegral_union measurableSet_Ioc
    (Ioc_disjoint_Ioc_of_le le_rfl), setLIntegral_congr_fun measurableSet_Ioc htail,
    lintegral_zero, add_zero]
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  have hbig : ∀ᵐ r ∂(volume.restrict (Ioc 0 m)), c ≤ μ.decreasingRearrangement f r := by
    have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({m} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with r hr hne
    have hrm := lt_of_le_of_ne hr.2 (by simpa using hne)
    have hlt : ENNReal.ofReal r < ENNReal.ofReal m :=
      (ENNReal.ofReal_lt_ofReal_iff (hr.1.trans hrm)).2 hrm
    rw [ENNReal.ofReal_toReal hmfin] at hlt
    exact (μ.lt_decreasingRearrangement_iff.2 (hlt.trans_le (min_le_right _ _))).le
  have hsum : (∫⁻ r in Ioc 0 m, (μ.decreasingRearrangement f r - c)) +
      ENNReal.ofReal (l * m) ≤ ENNReal.ofReal (a + l * m) := by
    calc (∫⁻ r in Ioc 0 m, (μ.decreasingRearrangement f r - c)) + ENNReal.ofReal (l * m)
        = ∫⁻ r in Ioc 0 m, (μ.decreasingRearrangement f r - c + c) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
            sub_zero, ENNReal.ofReal_mul hl]
      _ ≤ ∫⁻ r in Ioc 0 m, μ.decreasingRearrangement f r :=
        lintegral_mono_ae (hbig.mono fun _ hr ↦ (tsub_add_cancel_of_le hr).le)
      _ ≤ _ := hb m hm
  have hle := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum
  simpa only [← ENNReal.ofReal_sub _ (mul_nonneg hl hm0), add_sub_cancel_right] using hle

/-- An affine upper bound on the integrated rearrangement bounds the integral above
the slope of the affine function. -/
theorem lintegral_tsub_le_of_affine_rearrangement_bound {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {a l : ℝ} (hl : 0 ≤ l)
    (hb : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement f r) ≤
      ENNReal.ofReal (a + l * s)) :
    ∫⁻ x, (f x - ENNReal.ofReal l) ∂μ ≤ ENNReal.ofReal a := by
  rw [← μ.lintegral_decreasingRearrangement (hf.sub_const _)]
  simp_rw [μ.decreasingRearrangement_sub_const, setLIntegral_Ioi_zero_eq_iSup_nat]
  exact iSup_le (setLIntegral_tsub_decreasingRearrangement_le_of_affine_bound hl hb)

/-- For a.e. disjoint functions with the same affine bound on their integrated rearrangements,
the intercept doubles and the slope is unchanged under addition. -/
theorem lintegral_decreasingRearrangement_add_le_of_disjoint_of_affine_bound
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hdis : ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0) {a l t : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hbf : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement f r) ≤
      ENNReal.ofReal (a + l * s))
    (hbg : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement g r) ≤
      ENNReal.ofReal (a + l * s)) :
    ∫⁻ r in Ioc 0 t, μ.decreasingRearrangement (f + g) r ≤ ENNReal.ofReal (2 * a + l * t) := by
  set c := ENNReal.ofReal l
  apply (μ.lintegral_decreasingRearrangement_le_lintegral_sub (hf.add hg) t c).trans
  have hsplit : (fun x ↦ (f + g) x - c) =ᵐ[μ] fun x ↦ (f x - c) + (g x - c) :=
    hdis.mono fun x hx ↦ by
      rcases hx with hx | hx <;> simp [hx]
  rw [lintegral_congr_ae hsplit, lintegral_add_left' (hf.sub_const c)]
  calc
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal t * c :=
      add_le_add_left (add_le_add (lintegral_tsub_le_of_affine_rearrangement_bound hf hl hbf)
        (lintegral_tsub_le_of_affine_rearrangement_bound hg hl hbg)) _
    _ = _ := by
      rw [mul_comm (ENNReal.ofReal t), ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_add ha ha,
        ← ENNReal.ofReal_add (add_nonneg ha ha) (mul_nonneg hl ht)]
      congr 1
      ring

end MeasureTheory.Measure

private theorem exists_nonneg_supporting_slope {ψ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) ψ)
    (hm : MonotoneOn ψ (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ∃ l ≥ 0, ∀ s > 0, ψ s ≤ ψ a + l * (s - a) := by
  let S := (fun y ↦ (ψ y - ψ a) / (y - a)) '' Ioi a
  have hbdd : BddAbove S := by
    refine ⟨(ψ a - ψ (a / 2)) / (a - a / 2), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hc.slope_anti_adjacent (show 0 < a / 2 by positivity)
      (show 0 < y from ha.trans hy) (by linarith) hy
  have hne : S.Nonempty := ⟨_, a + 1, show a < a + 1 by linarith, rfl⟩
  refine ⟨sSup S, ?_, fun s hs ↦ ?_⟩
  · refine le_trans ?_ (le_csSup hbdd ⟨a + 1, show a < a + 1 by linarith, rfl⟩)
    have hy : a ≤ a + 1 := by linarith
    have hy' : a + 1 ∈ Ioi (0 : ℝ) := ha.trans_le hy
    exact div_nonneg (sub_nonneg.2 (hm ha hy' hy)) (by linarith)
  rcases lt_trichotomy s a with hsa | rfl | hsa
  · have hle : sSup S ≤ (ψ a - ψ s) / (a - s) := by
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hc.slope_anti_adjacent (show 0 < s from hs)
        (show 0 < y from ha.trans hy) hsa hy
    rw [le_div_iff₀ (by linarith)] at hle
    nlinarith
  · simp
  · have hle := le_csSup hbdd (show (ψ s - ψ a) / (s - a) ∈ S from ⟨s, hsa, rfl⟩)
    rw [div_le_iff₀ (sub_pos.2 hsa)] at hle
    linarith

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Adapting van den Bosch's Lemma 3.27, a common concave gauge bound gives
`2 ψ(t / 2)` for the integrated rearrangement of an a.e. disjoint sum. -/
theorem lintegral_decreasingRearrangement_add_le_of_disjoint
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hdis : ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0) {ψ : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ioi 0) ψ) (hm : MonotoneOn ψ (Ioi 0)) (hψ : ∀ s > 0, 0 ≤ ψ s)
    (hbf : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement f r) ≤ ENNReal.ofReal (ψ s))
    (hbg : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement g r) ≤ ENNReal.ofReal (ψ s))
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ r in Ioc 0 t, μ.decreasingRearrangement (f + g) r ≤ ENNReal.ofReal (2 * ψ (t / 2)) := by
  obtain ⟨l, hl, hsup⟩ := exists_nonneg_supporting_slope hc hm (half_pos ht)
  let a := ψ (t / 2) - l * (t / 2)
  have hsupp (s : ℝ) (hs : 0 < s) : ψ s ≤ a + l * s := by
    dsimp only [a]
    linarith [hsup s hs]
  have ha : 0 ≤ a := by
    by_contra! h
    let s := -a / (2 * (l + 1))
    have hden : 0 < 2 * (l + 1) := by positivity
    have hs : 0 < s := div_pos (neg_pos.mpr h) hden
    have hmul : s * (2 * (l + 1)) = -a := div_mul_cancel₀ _ hden.ne'
    nlinarith [hψ s hs, hsupp s hs]
  have h := lintegral_decreasingRearrangement_add_le_of_disjoint_of_affine_bound
    hf hg hdis ha hl ht.le
    (fun s hs ↦ (hbf s hs).trans (ENNReal.ofReal_le_ofReal (hsupp s hs)))
    (fun s hs ↦ (hbg s hs).trans (ENNReal.ofReal_le_ofReal (hsupp s hs)))
  convert h using 2
  dsimp only [a]
  ring

end MeasureTheory.Measure
