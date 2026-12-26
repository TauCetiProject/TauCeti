/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Order.Monotone.Extension
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Analysis.BoxIntegral.Oriented.Primitive
import TauCeti.Analysis.BoxIntegral.Oriented.SaksHenstock

/-!
# Integration by parts and multipliers for the Henstock–Kurzweil integral

The product of a Henstock–Kurzweil integrable function with a bounded measurable function need not
be integrable, since the integral is not absolute. This file proves that the product with a function
of bounded variation is integrable, and evaluates its integral by parts when that function is
absolutely continuous or a Stieltjes function.

Let `f : ℝ → ℝ` have Henstock–Kurzweil integral `F x` on `[a, x]` for every `x ∈ [a, b]`.

* `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_mul_of_integral_eq_sub`: if the increments of
  `g` on `[a, b]` are the integrals of a function `h` against a measure `μ`, so that
  `∫_(a, x] h ∂μ = g x - g a`, then `f * g` has integral `F b * g b - ∫_(a, b] F * h ∂μ`.
* `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_mul_of_absolutelyContinuousOnInterval`: for `g`
  absolutely continuous on `[a, b]`, `f * g` has integral `F b * g b - ∫ x in a..b, F x * g' x`.
* `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_mul_stieltjesFunction`: for a Stieltjes function
  `g`, `f * g` has integral `F b * g b - ∫_(a, b] F ∂g`.
* `TauCeti.BoxIntegral.HenstockIntervalIntegrable.mul_of_boundedVariationOn`: functions of bounded
  variation are multipliers for the Henstock–Kurzweil integral.

The measure `μ` in the first statement may have atoms, so `g` may jump. The second and third
statements are its cases `μ = volume`, `h = g'` and `μ = dg`, `h = 1`.

## References

* V. I. Bogachev, *Measure Theory*, vol. I, Springer, 2007, §5.7 (the integral and the
  Saks–Henstock lemma).
* R. M. Dudley and R. Norvaiša, *Concrete Functional Calculus*, Springer, 2011, §§2.6–2.7
  (integrals of Henstock–Kurzweil type against an integrator that may jump).
-/

public section

open Set MeasureTheory BoxIntegral Metric

namespace TauCeti.BoxIntegral

variable {f F g h : ℝ → ℝ} {a b : ℝ} {μ : Measure ℝ}

/-- The estimate behind integration by parts on one interval `[c, d]` with tag `t`. Suppose that `F`
stays within `ε` of `F c` and of `F d` on `[c, d]`, that the increments of `g` there are integrals
of `h`, and that `|g t| ≤ C`. Then the Riemann term `f t * g t * (d - c)` differs from the increment
of `F * g` minus `∫ x in c..d, F x * h x ∂μ` by at most `C` times the Saks–Henstock error of `f`
plus `ε * ∫ x in c..d, |h x| ∂μ`. -/
private theorem abs_mul_mul_sub_sub_le {c d t ε C : ℝ} (hct : c ≤ t) (htd : t ≤ d)
    (hh : IntervalIntegrable h μ c d) (hFh : IntervalIntegrable (fun x ↦ F x * h x) μ c d)
    (hgc : ∫ x in c..t, h x ∂μ = g t - g c) (hgd : ∫ x in t..d, h x ∂μ = g d - g t)
    (hC : |g t| ≤ C) (hc : ∀ x ∈ Icc c d, |F x - F c| ≤ ε) (hd : ∀ x ∈ Icc c d, |F x - F d| ≤ ε) :
    |f t * g t * (d - c) - (F d * g d - F c * g c - ∫ x in c..d, F x * h x ∂μ)| ≤
      C * |f t * (d - c) - (F d - F c)| + ε * ∫ x in c..d, |h x| ∂μ := by
  -- on a piece `[u, v]` of `[c, d]`, freezing `F` at the value `z` costs at most `ε * ∫ |h|`
  have key {u v z : ℝ} (hcu : c ≤ u) (huv : u ≤ v) (hvd : v ≤ d)
      (hz : ∀ x ∈ Icc c d, |F x - z| ≤ ε) :
      |(∫ x in u..v, F x * h x ∂μ) - z * ∫ x in u..v, h x ∂μ| ≤ ε * ∫ x in u..v, |h x| ∂μ := by
    have hsub : uIcc u v ⊆ uIcc c d := by
      rw [uIcc_of_le huv, uIcc_of_le (hcu.trans (huv.trans hvd))]
      exact Icc_subset_Icc hcu hvd
    have hh' := hh.mono_set hsub
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hFh.mono_set hsub) (hh'.const_mul z), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le huv (.of_forall fun x hx ↦ ?_)
      (hh'.abs.const_mul ε)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    gcongr
    exact hz x ⟨hcu.trans hx.1.le, hx.2.trans hvd⟩
  have hsub₁ : uIcc c t ⊆ uIcc c d := uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hct, htd⟩)
  have hsub₂ : uIcc t d ⊆ uIcc c d := uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hct, htd⟩)
  have h₁ := key le_rfl hct htd hc
  have h₂ := key hct htd le_rfl hd
  have h₃ : |g t * (f t * (d - c) - (F d - F c))| ≤ C * |f t * (d - c) - (F d - F c)| := by
    rw [abs_mul]
    gcongr
  rw [hgc] at h₁
  rw [hgd] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFh.mono_set hsub₁) (hFh.mono_set hsub₂),
    ← intervalIntegral.integral_add_adjacent_intervals (hh.mono_set hsub₁).abs
      (hh.mono_set hsub₂).abs, mul_add]
  refine le_trans (le_of_eq ?_) ((abs_add_three _ _ _).trans
    ((add_le_add_three h₃ h₁ h₂).trans_eq (add_assoc _ _ _)))
  congr 1
  ring

/-- If the increments of `g` from `a` are the integrals of `h`, then `g` is bounded on `[a, b]` by
`|g a| + ∫ t in a..b, |h t| ∂μ`. -/
private theorem abs_le_abs_add_integral_abs (hh : IntervalIntegrable h μ a b)
    (hg : ∀ x ∈ Icc a b, ∫ t in a..x, h t ∂μ = g x - g a) {x : ℝ} (hx : x ∈ Icc a b) :
    |g x| ≤ |g a| + ∫ t in a..b, |h t| ∂μ := by
  have : |g x - g a| ≤ ∫ t in a..b, |h t| ∂μ := by
    rw [← hg x hx]
    exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (.of_forall fun _ ↦ abs_nonneg _) hh.abs)
  linarith [abs_sub_abs_le_abs_sub (g x) (g a)]

/-- A gauge which serves both the Saks–Henstock lemma for `f` and the uniform continuity of its
primitive `F`: on every box `(c, d]` of a subordinate Henstock prepartition, `F` varies by at most
`ε`. The location of `c`, `d` and the tag in `[a, b]` is recorded as well. -/
private theorem exists_gauge_sum_le_and_abs_sub_le (hab : a < b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r →
        ∑ J ∈ π.boxes, |f (π.tag J 0) * (J.upper 0 - J.lower 0) -
          (F (J.upper 0) - F (J.lower 0))| ≤ ε ∧
        ∀ J ∈ π.boxes, a ≤ J.lower 0 ∧ J.upper 0 ≤ b ∧ π.tag J 0 ∈ Icc (J.lower 0) (J.upper 0) ∧
          ∀ x ∈ Icc (J.lower 0) (J.upper 0), ∀ y ∈ Icc (J.lower 0) (J.upper 0),
            |F x - F y| ≤ ε := by
  obtain ⟨r, hr⟩ := sum_abs_sub_le_of_hasHenstockIntervalIntegral hab hF hε
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_henstockPrimitive hF)) ε hε
  refine ⟨fun x ↦ min (r x) ⟨δ / 2, half_pos hδ⟩, fun π hH hs ↦
    ⟨hr π hH (hs.mono' fun _ _ ↦ min_le_left ..), fun J hJ ↦ ?_⟩⟩
  have hle := π.le_of_mem hJ
  rw [J.eq_intervalBox_lower_upper, intervalBox_le_intervalBox_iff] at hle
  have ht := hH J hJ
  rw [Box.Icc_def] at ht
  refine ⟨hle.1, hle.2, ⟨ht.1 0, ht.2 0⟩, fun x hx y hy ↦ hFδ x (Icc_subset_Icc hle.1 hle.2 hx) y
    (Icc_subset_Icc hle.1 hle.2 hy) ((Real.dist_le_of_mem_Icc hx hy).trans ?_)⟩
  have hdist {z : Fin 1 → ℝ} (hz : z ∈ Box.Icc J) : |z 0 - π.tag J 0| ≤ δ / 2 :=
    (dist_le_pi_dist z (π.tag J) 0).trans
      ((mem_closedBall.1 (hs J hJ hz)).trans (min_le_right (r (π.tag J) : ℝ) (δ / 2)))
  linarith [neg_abs_le (J.lower 0 - π.tag J 0), hdist J.lower_mem_Icc,
    le_abs_self (J.upper 0 - π.tag J 0), hdist J.upper_mem_Icc]

/-- **Integration by parts for the Henstock–Kurzweil integral**, general form. Let `F x` be the
integral of `f` on `[a, x]` for every `x ∈ [a, b]`, and let the increments of `g` on `[a, b]` be the
integrals of `h` against a measure `μ`: `∫ t in a..x, h t ∂μ = g x - g a`. Then `f * g` has integral
`F b * g b - ∫ x in a..b, F x * h x ∂μ` on `[a, b]`. The measure `μ` may have atoms, so `g` may
jump; the interval integrals are over `(a, x]` and `(a, b]`. -/
theorem hasHenstockIntervalIntegral_mul_of_integral_eq_sub (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x))
    (hh : IntervalIntegrable h μ a b) (hg : ∀ x ∈ Icc a b, ∫ t in a..x, h t ∂μ = g x - g a) :
    HasHenstockIntervalIntegral (fun x ↦ f x * g x) a b
      (F b * g b - ∫ x in a..b, F x * h x ∂μ) := by
  have hFa : F a = 0 := hasHenstockIntervalIntegral_same.1 (hF a ⟨le_rfl, hab⟩)
  rcases hab.eq_or_lt with rfl | hab
  · simp [hFa]
  have hFh : IntervalIntegrable (fun x ↦ F x * h x) μ a b :=
    hh.continuousOn_mul (uIcc_of_le hab.le ▸ continuousOn_henstockPrimitive hF)
  have hsub {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : uIcc c d ⊆ uIcc a b :=
    uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hd)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  -- the integral over `[c, d]` is the increment of the indefinite integral from `a`
  have hinc {k : ℝ → ℝ} (hk : IntervalIntegrable k μ a b) {c d : ℝ} (hc : c ∈ Icc a b)
      (hd : d ∈ Icc a b) :
      ∫ x in c..d, k x ∂μ = (∫ x in a..d, k x ∂μ) - ∫ x in a..c, k x ∂μ :=
    (intervalIntegral.integral_interval_sub_left (hk.mono_set (hsub ha hd))
      (hk.mono_set (hsub ha hc))).symm
  have hginc {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
      ∫ x in c..d, h x ∂μ = g d - g c := by
    rw [hinc hh hc hd, hg d hd, hg c hc, sub_sub_sub_cancel_right]
  set V := ∫ x in a..b, |h x| ∂μ
  have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg_of_forall hab.le fun _ ↦ abs_nonneg _
  refine (hasHenstockIntervalIntegral_iff_of_lt hab).2
    (HasIntegral.of_mul (|g a| + V + V) fun ε hε ↦ ?_)
  obtain ⟨r, hr⟩ := exists_gauge_sum_le_and_abs_sub_le hab hF hε
  refine ⟨fun _ ↦ r, fun _ ↦ IntegrationParams.rCond_of_bRiemann_eq_false _ rfl,
    fun _ π hπ hp ↦ ?_⟩
  obtain ⟨hsum, hbox⟩ := hr π (hπ.isHenstock rfl) hπ.isSubordinate
  have hJ := Finset.sum_le_sum fun J (hJ : J ∈ π.boxes) ↦ by
    obtain ⟨hac, hdb, ht, hosc⟩ := hbox J hJ
    have hcd := (J.lower_lt_upper 0).le
    have hc : J.lower 0 ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
    have hd : J.upper 0 ∈ Icc a b := ⟨hac.trans hcd, hdb⟩
    have ht' : π.tag J 0 ∈ Icc a b := Icc_subset_Icc hac hdb ht
    have := abs_mul_mul_sub_sub_le (f := f) ht.1 ht.2 (hh.mono_set (hsub hc hd))
      (hFh.mono_set (hsub hc hd)) (hginc hc ht') (hginc ht' hd)
      (abs_le_abs_add_integral_abs hh hg ht')
      (fun x hx ↦ hosc x hx _ ⟨le_rfl, hcd⟩) (fun x hx ↦ hosc x hx _ ⟨hcd, le_rfl⟩)
    rwa [hinc hFh hc hd, hinc hh.abs hc hd, ← sub_sub_sub_comm] at this
  -- the increments over the boxes of the partition add up to the increment over `[a, b]`
  have hFg := hp.sum_sub_lower_upper_fin_one fun x ↦ -(F x * g x - ∫ t in a..x, F t * h t ∂μ)
  have habs := hp.sum_sub_lower_upper_fin_one fun x ↦ -∫ t in a..x, |h t| ∂μ
  simp only [intervalBox_lower, intervalBox_upper, neg_sub_neg, hFa, zero_mul,
    intervalIntegral.integral_same, sub_zero] at hFg habs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, habs] at hJ
  simp only [π.integralSum_volume_fin_one fun x ↦ f x * g x, smul_eq_mul, Real.dist_eq,
    mul_comm (_ - _)]
  rw [← hFg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hJ.trans ?_)
  rw [add_mul (|g a| + V), mul_comm V ε]
  gcongr

/-- **Integration by parts for the Henstock–Kurzweil integral.** If `F x` is the integral of `f` on
`[a, x]` for every `x ∈ [a, b]` and `g` is absolutely continuous on `[a, b]`, then `f * g` has
integral `F b * g b - ∫ x in a..b, F x * g' x` on `[a, b]`, the last integral being a Lebesgue
integral. -/
theorem hasHenstockIntervalIntegral_mul_of_absolutelyContinuousOnInterval (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x))
    (hg : AbsolutelyContinuousOnInterval g a b) :
    HasHenstockIntervalIntegral (fun x ↦ f x * g x) a b
      (F b * g b - ∫ x in a..b, F x * deriv g x) :=
  hasHenstockIntervalIntegral_mul_of_integral_eq_sub hab hF hg.intervalIntegrable_deriv
    fun _ hx ↦ (hg.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc hx))).integral_deriv_eq_sub

/-- **Integration by parts against a Stieltjes function.** If `F x` is the integral of `f` on
`[a, x]` for every `x ∈ [a, b]` and `g` is monotone and right-continuous, then `f * g` has integral
`F b * g b - ∫_(a, b] F ∂g` on `[a, b]`, the last integral being with respect to the
Lebesgue–Stieltjes measure of `g`. -/
theorem hasHenstockIntervalIntegral_mul_stieltjesFunction (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) (g : StieltjesFunction ℝ) :
    HasHenstockIntervalIntegral (fun x ↦ f x * g x) a b
      (F b * g b - ∫ x in a..b, F x ∂g.measure) := by
  simpa only [mul_one] using hasHenstockIntervalIntegral_mul_of_integral_eq_sub
    (h := fun _ ↦ 1) (μ := g.measure) hab hF intervalIntegrable_const
    fun x hx ↦ by
      rw [intervalIntegral.integral_of_le hx.1, setIntegral_const, measureReal_def, g.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 (g.mono hx.1)), smul_eq_mul, mul_one]

/-- A function that is monotone on the interval between `a` and `b` is a multiplier for the
Henstock–Kurzweil integral from `a` to `b`. -/
private theorem HenstockIntervalIntegrable.mul_of_monotoneOn
    (hf : HenstockIntervalIntegrable f a b) (hg : MonotoneOn g (uIcc a b)) :
    HenstockIntervalIntegrable (fun x ↦ f x * g x) a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hf.symm (uIcc_comm a b ▸ hg) (le_of_not_ge hab)).symm
  obtain ⟨F, hF⟩ := hf.exists_primitive
  obtain ⟨G, hG, hgG⟩ := hg.exists_monotone_extension
    (hg.map_bddBelow subset_rfl ⟨a ⊓ b, fun _ hx ↦ hx.1, left_mem_Icc.2 inf_le_sup⟩)
    (hg.map_bddAbove subset_rfl ⟨a ⊔ b, fun _ hx ↦ hx.2, right_mem_Icc.2 inf_le_sup⟩)
  -- the Stieltjes function of `G` differs from `G` on a countable set only
  refine (((hasHenstockIntervalIntegral_mul_stieltjesFunction hab hF hG.stieltjesFunction).congr_ae
    (g := fun x ↦ f x * G x) (ae_restrict_of_ae ?_)).congr
    fun x hx ↦ by simp only [hgG hx]).henstockIntervalIntegrable
  filter_upwards [hG.countable_not_continuousAt.ae_notMem volume] with x hx
  rw [hG.stieltjesFunction_eq, (not_not.1 hx).continuousWithinAt.rightLim_eq]

/-- **Functions of bounded variation are multipliers for the Henstock–Kurzweil integral.** If `f` is
Henstock–Kurzweil integrable from `a` to `b` and `g` has bounded variation on the closed interval
with endpoints `a` and `b`, then `f * g` is Henstock–Kurzweil integrable from `a` to `b`. -/
theorem HenstockIntervalIntegrable.mul_of_boundedVariationOn
    (hf : HenstockIntervalIntegrable f a b) (hg : BoundedVariationOn g (uIcc a b)) :
    HenstockIntervalIntegrable (fun x ↦ f x * g x) a b := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  simpa only [Pi.sub_apply, mul_sub] using (hf.mul_of_monotoneOn hp).sub (hf.mul_of_monotoneOn hq)

end TauCeti.BoxIntegral
