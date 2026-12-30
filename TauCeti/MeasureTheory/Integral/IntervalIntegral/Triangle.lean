/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Fubini's theorem on a triangle

For a function `g` integrable on the square with opposite corners `(c, c)` and `(d, d)`, the two
iterated integrals over the triangle between the diagonal and the side `w = c` agree:

`∫ v in c..d, ∫ w in c..v, g v w = ∫ w in c..d, ∫ v in w..d, g v w`.

As a consequence, the second primitive `θ(t) = ∫_t^d (s - t) g(s) ds` of `g` pairs with `b` on
`[c, d]` as `g` pairs with the repeated integral `A(s) = ∫_{(c,s]} (s - t) b(t) dt` of `b`:

`∫_{[c,d]} θ b = ∫_{[c,d]} g A`.

## Main results

* `MeasureTheory.setIntegral_indicator_fst_le` and `MeasureTheory.setIntegral_indicator_snd_lt`:
  integrals over slices of the two triangles `s ≤ t` and `t < s` in `(a, b)²`.
* `intervalIntegral.integral_integral_swap_triangle`: Fubini's theorem on a triangle.
* `intervalIntegral.intervalIntegrable_integral_triangle`: the inner integral of a double integral
  over a triangle is integrable.
* `TauCeti.integrableOn_Icc_prod_Icc_of_norm_le_mul`: a pairing `Θ (y s) (z t)` bounded by
  `m (y s) ‖z t‖`, with `m ∘ y` integrable and `z` continuous, is integrable on the square, as
  Fubini's theorem on a triangle requires; `TauCeti.integrableOn_Icc_of_norm_le_mul` is the same
  statement on the diagonal `t ↦ Θ (y t) (z t)`.
* `TauCeti.integrableOn_setIntegral_Ioc_sub_smul`: the repeated integral
  `t ↦ ∫_{(c,t]} (t - s) b(s) ds` of a function `b` integrable on `[c, d]` is integrable there.
* `TauCeti.setIntegral_integral_sub_smul_smul_eq`: the pairing identity
  `∫_{[c,d]} θ b = ∫_{[c,d]} g A` above.
-/

public section

open MeasureTheory Set

namespace MeasureTheory

variable {a b : ℝ}

/-- For `t < b`, the integral over `s ∈ (a, b)` of the function that is `R s` for `s ≤ t` and `0`
otherwise is `∫_(a,t] R`. -/
theorem setIntegral_indicator_fst_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ → E) {t : ℝ} (ht : t < b) :
    ∫ s in Ioo a b, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p ↦ R p.1) (s, t) =
      ∫ s in Ioc a t, R s := by
  have hR : (fun s ↦ {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p ↦ R p.1) (s, t)) =
      (Iic t).indicator R := by
    ext s
    simp only [indicator_apply, mem_ofPred_eq, mem_Iic]
  rw [hR, setIntegral_indicator measurableSet_Iic, ← Ioi_inter_Iio, inter_assoc,
    inter_eq_right.2 (Iic_subset_Iio.2 ht), Ioi_inter_Iic]

/-- For `s < b`, the integral over `t ∈ (a, b)` of the function that is `R t` for `t < s` and `0`
otherwise is `∫_(a,s] R`. -/
theorem setIntegral_indicator_snd_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ → E) {s : ℝ} (hs : s < b) :
    ∫ t in Ioo a b, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ R p.2) (s, t) =
      ∫ t in Ioc a s, R t := by
  have hR : (fun t ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ R p.2) (s, t)) =
      (Iio s).indicator R := by
    ext t
    simp only [indicator_apply, mem_ofPred_eq, mem_Iio]
  rw [hR, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hs.le,
    integral_Ioc_eq_integral_Ioo]

end MeasureTheory

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An interval integral over `c..v` with `v ≤ d` is the integral over `Ioc c d` of the restriction
to `w ≤ v`. -/
private theorem integral_eq_integral_indicator_le {c d v : ℝ} (hc : c ≤ v) (hd : v ≤ d)
    (f : ℝ → E) :
    ∫ w in c..v, f w = ∫ w in Ioc c d, (Iic v).indicator f w := by
  rw [integral_of_le hc, MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hd]

/-- Fubini's theorem on a triangle, for `c ≤ d`. -/
private theorem integral_integral_swap_triangle_of_le {g : ℝ → ℝ → E} {c d : ℝ} (hcd : c ≤ d)
    (hg : IntegrableOn (Function.uncurry g) (Icc c d ×ˢ Icc c d)) :
    ∫ v in c..d, ∫ w in c..v, g v w = ∫ w in c..d, ∫ v in w..d, g v w := by
  have hT : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
  set h := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (Function.uncurry g) with h_def
  have hint : Integrable (Function.uncurry (Function.curry h))
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc c d))) := by
    rw [Function.uncurry_curry, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hg.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hT
  have hl : ∫ v in c..d, ∫ w in c..v, g v w = ∫ v in Ioc c d, ∫ w in Ioc c d, h (v, w) := by
    rw [integral_of_le hcd]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    simp only [integral_eq_integral_indicator_le hv.1.le hv.2, h_def, indicator_apply, mem_Iic,
      mem_ofPred_eq, Function.uncurry_apply_pair]
  have hr : ∫ w in c..d, ∫ v in w..d, g v w = ∫ w in Ioc c d, ∫ v in Ioc c d, h (v, w) := by
    rw [integral_of_le hcd]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    have hcut := TauCeti.intervalIntegral.integral_indicator_Ici_eq_integral_max
      (μ := volume) (f := fun v ↦ g v w) hcd hw.2 (.inr (measure_singleton _))
    rw [max_eq_right hw.1.le, integral_of_le hcd] at hcut
    simpa only [h_def, indicator_apply, mem_Ici, mem_ofPred_eq, Function.uncurry_apply_pair]
      using hcut.symm
  rw [hl, hr]
  exact integral_integral_swap hint

/-- Reversing the orientation of both iterated integrals over a triangle. -/
private theorem integral_integral_symm (f : ℝ → ℝ → E) (c d : ℝ) :
    ∫ v in c..d, ∫ w in c..v, f v w = ∫ v in d..c, ∫ w in v..c, f v w := by
  rw [integral_symm d c, ← integral_neg]
  exact integral_congr fun v _ ↦ by rw [integral_symm v c, neg_neg]

/-- **Fubini's theorem on a triangle.** For `g` integrable on the square with opposite corners
`(c, c)` and `(d, d)`, `∫ v in c..d, ∫ w in c..v, g v w = ∫ w in c..d, ∫ v in w..d, g v w`. -/
theorem integral_integral_swap_triangle {g : ℝ → ℝ → E} {c d : ℝ}
    (hg : IntegrableOn (Function.uncurry g) (uIcc c d ×ˢ uIcc c d)) :
    ∫ v in c..d, ∫ w in c..v, g v w = ∫ w in c..d, ∫ v in w..d, g v w := by
  rcases le_total c d with h | h
  · rw [uIcc_of_le h] at hg
    exact integral_integral_swap_triangle_of_le h hg
  · -- Reverse both orientations and apply the first case to `(v, w) ↦ g w v`.
    rw [uIcc_of_ge h] at hg
    calc ∫ v in c..d, ∫ w in c..v, g v w = ∫ v in d..c, ∫ w in v..c, g v w :=
          integral_integral_symm g c d
      _ = ∫ v in d..c, ∫ w in d..v, g w v :=
          (integral_integral_swap_triangle_of_le (g := fun v w ↦ g w v) h hg.swap).symm
      _ = ∫ w in c..d, ∫ v in w..d, g v w :=
          integral_integral_symm (fun w v ↦ g v w) d c

/-- If `g` is integrable on the square with side the interval between `c` and `d`, then the inner
integral `v ↦ ∫ w in c..v, g v w` of the double integral over a triangle in
`intervalIntegral.integral_integral_swap_triangle` is integrable between `c` and `d`. -/
theorem intervalIntegrable_integral_triangle {g : ℝ → ℝ → E} {c d : ℝ}
    (hg : IntegrableOn (Function.uncurry g) (uIcc c d ×ˢ uIcc c d)) :
    IntervalIntegrable (fun v ↦ ∫ w in c..v, g v w) volume c d := by
  have hg' : Integrable (Function.uncurry g)
      ((volume.restrict (uIoc c d)).prod (volume.restrict (uIoc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hg.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegrable_iff]
  rcases le_total c d with h | h
  · refine IntegrableOn.congr_fun (hg'.indicator
      (measurableSet_le measurable_snd measurable_fst)).integral_prod_left (fun v hv ↦ ?_)
      measurableSet_uIoc
    rw [uIoc_of_le h] at hv ⊢
    simp only [integral_eq_integral_indicator_le hv.1.le hv.2, indicator_apply, mem_Iic,
      mem_ofPred_eq, Function.uncurry_apply_pair]
  · refine IntegrableOn.congr_fun (hg'.indicator
      (measurableSet_lt measurable_fst measurable_snd)).integral_prod_left.neg (fun v hv ↦ ?_)
      measurableSet_uIoc
    rw [uIoc_of_ge h] at hv ⊢
    have hset : Ioi v ∩ Ioc d c = Ioc v c := by
      rw [inter_comm, Ioc_inter_Ioi, sup_eq_right.2 hv.1.le]
    simp only [Pi.neg_apply]
    rw [integral_of_ge hv.2, ← hset, ← Measure.restrict_restrict measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    simp only [indicator_apply, mem_Ioi, mem_ofPred_eq, Function.uncurry_apply_pair]

end intervalIntegral

namespace TauCeti

/-- **Integrability of a pairing bounded by an integrable factor.** If a continuous `Θ` satisfies
`‖Θ v w‖ ≤ m v * ‖w‖` with `m ≥ 0`, `m ∘ y` is integrable on `[a, b]` and `z` is continuous on
`[a, b]`, then `t ↦ Θ (y t) (z t)` is integrable on `[a, b]`. -/
theorem integrableOn_Icc_of_norm_le_mul {V Z : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup Z] {Θ : V → Z → ℝ} (hΘ : Continuous (Function.uncurry Θ)) {m : V → ℝ}
    (hm₀ : ∀ v, 0 ≤ m v) (hm : ∀ v w, ‖Θ v w‖ ≤ m v * ‖w‖) {a b : ℝ} {y : ℝ → V} {z : ℝ → Z}
    (hy : AEStronglyMeasurable y (volume.restrict (Icc a b)))
    (hmy : IntegrableOn (fun t ↦ m (y t)) (Icc a b)) (hz : ContinuousOn z (Icc a b)) :
    IntegrableOn (fun t ↦ Θ (y t) (z t)) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  refine (hmy.mul_const C).mono' (hΘ.comp_aestronglyMeasurable
    (hy.prodMk (hz.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hm _ _).trans (mul_le_mul_of_nonneg_left (hC t ht) (hm₀ _))

/-- **Integrability on a square of a pairing bounded by an integrable factor.** If a continuous `Θ`
satisfies `‖Θ v w‖ ≤ m v * ‖w‖` with `m ≥ 0`, `m ∘ y` is integrable on `[a, b]` and `z` is
continuous on `[a, b]`, then `(t, s) ↦ Θ (y s) (z t)` is integrable on the square `[a, b]²`. -/
theorem integrableOn_Icc_prod_Icc_of_norm_le_mul {V Z : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup Z] {Θ : V → Z → ℝ} (hΘ : Continuous (Function.uncurry Θ)) {m : V → ℝ}
    (hm₀ : ∀ v, 0 ≤ m v) (hm : ∀ v w, ‖Θ v w‖ ≤ m v * ‖w‖) {a b : ℝ} {y : ℝ → V} {z : ℝ → Z}
    (hy : AEStronglyMeasurable y (volume.restrict (Icc a b)))
    (hmy : IntegrableOn (fun t ↦ m (y t)) (Icc a b)) (hz : ContinuousOn z (Icc a b)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ Θ (y p.2) (z p.1)) (Icc a b ×ˢ Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hz' : AEStronglyMeasurable z (volume.restrict (Icc a b)) :=
    hz.aestronglyMeasurable measurableSet_Icc
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine ((integrable_const C).mul_prod hmy).mono' (hΘ.comp_aestronglyMeasurable
    ((hy.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).prodMk
      (hz'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))) ?_
  have hae : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)),
      p ∈ Icc a b ×ˢ Icc a b := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [hae] with p hp
  rw [mul_comm]
  exact (hm _ _).trans (mul_le_mul_of_nonneg_left (hC _ hp.1) (hm₀ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Almost every point for the product of two restrictions of the Lebesgue measure to `[c, d]`
lies in the square `[c, d]²`. -/
private theorem ae_mem_Icc_prod_Icc {c d : ℝ} :
    ∀ᵐ p ∂(volume.restrict (Icc c d)).prod (volume.restrict (Icc c d)),
      p ∈ Icc c d ×ˢ Icc c d := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- For `s ∈ [c, d]`, the integral of `(s - t) b(t)` over the `t ∈ [c, d]` with `t ≤ s` is the
integral over `(c, s]`. -/
private theorem setIntegral_indicator_Iic_eq {b : ℝ → E} {c d s : ℝ} (hs : s ∈ Icc c d) :
    ∫ t in Icc c d, (Iic s).indicator (fun t ↦ (s - t) • b t) t =
      ∫ t in Ioc c s, (s - t) • b t := by
  have hI : Icc c d ∩ Iic s = Icc c s := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
  rw [setIntegral_indicator measurableSet_Iic, hI, integral_Icc_eq_integral_Ioc]

/-- The kernel `(t, s) ↦ 1_{t ≤ s} (s - t) b(t)` is integrable on `[c, d]²`. -/
private theorem integrable_indicator_sub_smul {b : ℝ → E} {c d : ℝ}
    (hb : IntegrableOn b (Icc c d)) :
    Integrable (fun p : ℝ × ℝ ↦ (Iic p.2).indicator (fun t ↦ (p.2 - t) • b t) p.1)
      ((volume.restrict (Icc c d)).prod (volume.restrict (Icc c d))) := by
  have heq : (fun p : ℝ × ℝ ↦ (Iic p.2).indicator (fun t ↦ (p.2 - t) • b t) p.1) =
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p ↦ (p.2 - p.1) • b p.1 := by
    ext p
    simp [indicator_apply]
  refine Integrable.mono' ((hb.norm.const_mul (d - c)).comp_fst _) ?_ ?_
  · rw [heq]
    exact (((continuous_snd.sub continuous_fst).aestronglyMeasurable).smul
      hb.aestronglyMeasurable.comp_fst).indicator (measurableSet_le measurable_fst measurable_snd)
  · filter_upwards [ae_mem_Icc_prod_Icc] with p hp
    rw [norm_indicator_eq_indicator_norm]
    refine indicator_apply_le' (fun ht ↦ ?_)
      (fun _ ↦ mul_nonneg (sub_nonneg.2 (hp.1.1.trans hp.1.2)) (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (mem_Iic.1 ht))]
    exact mul_le_mul_of_nonneg_right (by linarith [hp.1.1, hp.2.2]) (norm_nonneg _)

/-- The repeated integral `t ↦ ∫_{(c,t]} (t - s) b(s) ds` of a function `b` integrable on `[c, d]`
is integrable on `[c, d]`. -/
theorem integrableOn_setIntegral_Ioc_sub_smul {b : ℝ → E} {c d : ℝ}
    (hb : IntegrableOn b (Icc c d)) :
    IntegrableOn (fun t ↦ ∫ s in Ioc c t, (t - s) • b s) (Icc c d) := by
  refine (integrable_indicator_sub_smul hb).integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact setIntegral_indicator_Iic_eq hs

/-- **Fubini for the second primitive.** For `g` and `b` integrable on `[c, d]`,
`∫_{[c,d]} θ(t) b(t) dt = ∫_{[c,d]} g(s) ∫_{(c,s]} (s - t) b(t) dt ds`, where
`θ(t) = ∫_t^d (s - t) g(s) ds` is the second primitive of `g` vanishing with its derivative at
`d`. -/
theorem setIntegral_integral_sub_smul_smul_eq [CompleteSpace E] {g : ℝ → ℝ} {b : ℝ → E}
    {c d : ℝ} (hg : IntegrableOn g (Icc c d)) (hb : IntegrableOn b (Icc c d)) :
    ∫ t in Icc c d, (∫ s in t..d, (s - t) • g s) • b t =
      ∫ s in Icc c d, g s • ∫ t in Ioc c s, (s - t) • b t := by
  rcases lt_or_ge d c with hdc | hcd
  · simp [Icc_eq_empty (not_le.2 hdc)]
  -- The integrand `g(s) (s - t) b(t)` is integrable on the square `[c, d]²`.
  have hG : IntegrableOn (Function.uncurry fun s t ↦ g s • ((s - t) • b t))
      (uIcc c d ×ˢ uIcc c d) := by
    rw [uIcc_of_le hcd, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mono' ((hg.norm.const_mul (d - c)).mul_prod hb.norm) ?_ ?_
    · exact hg.aestronglyMeasurable.comp_fst.smul
        ((continuous_fst.sub continuous_snd).aestronglyMeasurable.smul
          hb.aestronglyMeasurable.comp_snd)
    · filter_upwards [ae_mem_Icc_prod_Icc] with p hp
      have habs : ‖p.1 - p.2‖ ≤ d - c := by
        rw [Real.norm_eq_abs]
        exact abs_sub_le_iff.2 ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩
      calc ‖Function.uncurry (fun s t ↦ g s • ((s - t) • b t)) p‖
          = ‖g p.1‖ * (‖p.1 - p.2‖ * ‖b p.2‖) := by
            rw [Function.uncurry_def, norm_smul, norm_smul]
        _ ≤ ‖g p.1‖ * ((d - c) * ‖b p.2‖) := by gcongr
        _ = (d - c) * ‖g p.1‖ * ‖b p.2‖ := by ring
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hcd, ← intervalIntegral.integral_of_le hcd]
  calc ∫ t in c..d, (∫ s in t..d, (s - t) • g s) • b t
      = ∫ t in c..d, ∫ s in t..d, g s • ((s - t) • b t) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [← intervalIntegral.integral_smul_const]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            simp only [smul_smul, smul_eq_mul, mul_comm]
    _ = ∫ s in c..d, ∫ t in c..s, g s • ((s - t) • b t) :=
        (intervalIntegral.integral_integral_swap_triangle hG).symm
    _ = ∫ s in c..d, g s • ∫ t in Ioc c s, (s - t) • b t :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [intervalIntegral.integral_smul,
            intervalIntegral.integral_of_le (uIcc_of_le hcd ▸ hs).1]

end TauCeti
