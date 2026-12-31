/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Monotone weighted sums over finite families

A continuous nonincreasing function on a compact interval is the tail of a finite Stieltjes
measure. Fubini's theorem then compares a weighted sum over a finite family of real points with
an integral, when the cumulative sums of the family are close to a continuously differentiable
function. The endpoints of the interval are counted with weight one half. This is the
summation-by-parts argument behind estimates for weighted sums over the ordinates of zeros of
L-functions.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

/-- A continuous nonincreasing function on a closed interval is its value at the right endpoint
plus the tail function of a finite measure concentrated on the interval. -/
theorem exists_measure_eq_add_integral_of_antitoneOn {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Icc a b)) (hanti : AntitoneOn φ (Icc a b)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, t ∈ Ioc a b) ∧
      ∀ x ∈ Icc a b, φ x = φ b + ∫ t, (if x < t then (1 : ℝ) else 0) ∂μ := by
  let c : ℝ → ℝ := fun t ↦ max a (min t b)
  have hcmem (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hceq (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    simp [c, min_eq_left ht.2, max_eq_right ht.1]
  have hcmono : Monotone c := fun x y hxy ↦ max_le_max le_rfl (min_le_min hxy le_rfl)
  have hccont : Continuous c := by fun_prop
  let F : StieltjesFunction ℝ :=
    { toFun := fun t ↦ -φ (c t)
      mono' := fun x y hxy ↦ neg_le_neg (hanti (hcmem x) (hcmem y) (hcmono hxy))
      right_continuous' := fun _ ↦
        ((hc.comp_continuous hccont hcmem).neg).continuousWithinAt }
  have hF (t : ℝ) (ht : t ∈ Icc a b) : F t = -φ t := by
    -- The structure literal is unfolded only to read its underlying function.
    change -φ (c t) = -φ t
    rw [hceq t ht]
  let μ := F.measure.restrict (Ioc a b)
  have hfin : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_restrict, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  refine ⟨μ, hfin, ae_restrict_mem measurableSet_Ioc, fun x hx ↦ ?_⟩
  have hind : (fun t : ℝ ↦ if x < t then (1 : ℝ) else 0) =
      (Ioi x).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    simp [indicator]
  rw [hind, integral_indicator_const _ measurableSet_Ioi,
    measureReal_restrict_apply measurableSet_Ioi]
  have he : Ioi x ∩ Ioc a b = Ioc x b := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor <;> intro h
    · exact ⟨h.1, h.2.2⟩
    · exact ⟨h.1, lt_of_le_of_lt hx.1 h.1, h.2⟩
  rw [he, measureReal_def, StieltjesFunction.measure_Ioc, hF b ⟨hab, le_rfl⟩, hF x hx,
    ENNReal.toReal_ofReal (by linarith [hanti hx ⟨hab, le_rfl⟩ hx.2])]
  simp

private lemma integrable_ite_lt {μ : Measure ℝ} [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun t ↦ if x < t then (1 : ℝ) else 0) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
  · exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const).aestronglyMeasurable
  · split_ifs <;> simp

private lemma integrable_of_continuousOn_ae {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Integrable f μ := by
  have h := hf.integrableOn_of_subset_isCompact (μ := μ) isCompact_Icc measurableSet_Ioc
    Ioc_subset_Icc_self (measure_ne_top μ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

private lemma eq_add_measureReal_univ_of_measure {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    {μ : Measure ℝ} (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b)
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + ∫ t, (if x < t then (1 : ℝ) else 0) ∂μ) :
    φ a = φ b + μ.real univ := by
  have h := hrep a ⟨le_rfl, hab⟩
  have he : (fun t : ℝ ↦ if a < t then (1 : ℝ) else 0) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    hμ.mono fun t ht ↦ by simp [ht.1]
  rw [integral_congr_ae he] at h
  simpa using h

private lemma integrable_weighted_kernel {a b : ℝ} {g : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hg : ContinuousOn g (Icc a b)) :
    Integrable (Function.uncurry fun x t ↦ if x < t then g x else 0)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod μ) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hgν : Integrable g ν := (hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hprod : Integrable (fun z : ℝ × ℝ ↦ g z.1 * (1 : ℝ)) (ν.prod μ) :=
    hgν.mul_prod (integrable_const 1)
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  convert hprod.indicator hs using 1
  ext z
  simp [indicator, Function.uncurry]

private lemma setIntegral_Iio_weighted_kernel {a b : ℝ} {G g : ℝ → ℝ}
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hg : ContinuousOn g (Icc a b))
    (t : ℝ) (ht : t ∈ Ioc a b) :
    (∫ x, (if x < t then g x else 0) ∂((volume : Measure ℝ).restrict (Ioc a b))) =
      G t - G a := by
  have he : (fun x ↦ if x < t then g x else 0) = (Iio t).indicator g := by
    ext x
    simp [indicator]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio t ∩ Ioc a b = Ioo a t := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor <;> intro h
    · exact ⟨h.2.1, h.1⟩
    · exact ⟨h.2, h.1, h.2.le.trans ht.2⟩
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le ht.1.le] at hx
    exact hG x ⟨hx.1, hx.2.trans ht.2⟩
  · exact (hg.mono (by
      rw [uIcc_of_le ht.1.le]
      exact fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)).intervalIntegrable

/-- **Integration by parts for a tail measure.** If φ(x) = φ(b) + μ{t | x < t} on [a, b]
for a finite measure μ concentrated on (a, b], and G has continuous derivative g on [a, b],
then ∫_a^b φ(x) g(x) dx = φ(b) G(b) - φ(a) G(a) + ∫ G dμ. -/
theorem integral_mul_eq_of_measure {a b : ℝ} (hab : a ≤ b) {φ G g : ℝ → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b)
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + ∫ t, (if x < t then (1 : ℝ) else 0) ∂μ)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, φ x * g x) =
      φ b * G b - φ a * G a + ∫ t, G t ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hν : ∀ᵐ t ∂ν, t ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hgν : Integrable g ν := (hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hGcont : ContinuousOn G (Icc a b) := fun x hx ↦
    (hG x hx).continuousAt.continuousWithinAt
  have hGμ : Integrable G μ := integrable_of_continuousOn_ae hμ hGcont
  let K : ℝ → ℝ → ℝ := fun x t ↦ if x < t then g x else 0
  have hK : Integrable (Function.uncurry K) (ν.prod μ) := integrable_weighted_kernel hg
  have hmass := eq_add_measureReal_univ_of_measure hab hμ hrep
  have hpoint : ∀ᵐ x ∂ν, φ x * g x =
      φ b * g x + ∫ t, K x t ∂μ := by
    filter_upwards [hν] with x hx
    have he : (fun t ↦ K x t) = fun t ↦ g x * (if x < t then (1 : ℝ) else 0) := by
      ext t
      simp [K]
    rw [he, integral_const_mul, hrep x (Ioc_subset_Icc_self hx)]
    ring
  have htotal : (∫ x in Ioc a b, g x) = G b - G a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hG x (by simpa [uIcc_of_le hab] using hx))
      ((by simpa [uIcc_of_le hab] using hg : ContinuousOn g (uIcc a b)).intervalIntegrable)
  -- Expand the weight into its tail integral and exchange the order of integration.
  rw [intervalIntegral.integral_of_le hab]
  dsimp only [ν] at hpoint hK
  rw [integral_congr_ae hpoint,
    integral_add (f := fun x ↦ φ b * g x) (g := fun x ↦ ∫ t, K x t ∂μ)
      (hgν.const_mul _) hK.integral_prod_left, integral_const_mul,
    integral_integral_swap hK,
    integral_congr_ae (hμ.mono fun t ht ↦ setIntegral_Iio_weighted_kernel hG hg t ht),
    integral_sub hGμ (integrable_const _), integral_const, htotal, hmass]
  simp only [smul_eq_mul]
  ring

/-- The cumulative sum of a finite weighted family, counting points at or below the height. -/
private noncomputable def cumulative {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if γ i ≤ t then m i else 0

private noncomputable def cumulativeLeft {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if γ i < t then m i else 0

private lemma eventually_cumulative_eq_left {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) (u : ℝ) :
    ∀ᶠ t in 𝓝[<] u, cumulative s m γ t = cumulativeLeft s m γ u := by
  have h (i : ι) : ∀ᶠ t in 𝓝[<] u, (γ i ≤ t ↔ γ i < u) := by
    by_cases hi : γ i < u
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hi)] with t ht
      exact ⟨fun _ ↦ hi, fun _ ↦ le_of_lt ht⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < u)
      constructor <;> intro hh <;> grind
  have hall : ∀ᶠ t in 𝓝[<] u, ∀ i ∈ s, (γ i ≤ t ↔ γ i < u) :=
    (Filter.eventually_all_finset s).2 fun i _ ↦ h i
  filter_upwards [hall] with t ht
  exact Finset.sum_congr rfl fun i hi ↦ by simp [ht i hi]

private lemma cumulativeLeft_measurable {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) :
    Measurable (cumulativeLeft s m γ) := by
  unfold cumulativeLeft
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const

private lemma cumulativeLeft_integrable {ι : Type*} (s : Finset ι) (m γ : ι → ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable (cumulativeLeft s m γ) μ := by
  refine (integrable_const (∑ i ∈ s, |m i|)).mono'
    (cumulativeLeft_measurable s m γ).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  unfold cumulativeLeft
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs <;> simp

private lemma abs_cumulativeLeft_sub_le {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) {b A T₀ : ℝ}
    {G : ℝ → ℝ} {u : ℝ} (hu0 : 0 < u) (hub : u ≤ b) (hT : T₀ < u)
    (hGc : ContinuousAt G u)
    (hbound : ∀ t, T₀ ≤ t → t ≤ b → |cumulative s m γ t - G t| ≤ A * Real.log t) :
    |cumulativeLeft s m γ u - G u| ≤ A * Real.log u := by
  have hlim : Tendsto (fun t ↦ |cumulativeLeft s m γ u - G t| - A * Real.log t)
      (𝓝[<] u) (𝓝 (|cumulativeLeft s m γ u - G u| - A * Real.log u)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuousAt_const.sub hGc).abs.sub
      (continuousAt_const.mul (Real.continuousAt_log hu0.ne'))).tendsto
  have hev : ∀ᶠ t in 𝓝[<] u,
      |cumulativeLeft s m γ u - G t| - A * Real.log t ≤ 0 := by
    filter_upwards [eventually_cumulative_eq_left s m γ u,
      nhdsWithin_le_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin] with t ht htT (htu : t < u)
    rw [← ht, sub_nonpos]
    exact hbound t (le_of_lt htT) (htu.le.trans hub)
  exact sub_nonpos.mp (le_of_tendsto hlim hev)

private lemma abs_mul_le_mul_of_abs_le {x y c : ℝ} (hx : 0 ≤ x) (h : |y| ≤ c) :
    |x * y| ≤ x * c := by
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left h hx

private lemma sum_weighted_eq {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) {a b : ℝ}
    (hab : a < b) {φ : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b)
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + ∫ t, (if x < t then (1 : ℝ) else 0) ∂μ) :
    (∑ i ∈ s, if γ i ∈ Icc a b then
        m i * (if γ i = a ∨ γ i = b then 1 / 2 else 1) * φ (γ i) else 0) =
      φ b * ((cumulative s m γ b + cumulativeLeft s m γ b) / 2) -
      φ a * ((cumulative s m γ a + cumulativeLeft s m γ a) / 2) +
      ∫ t, cumulativeLeft s m γ t ∂μ := by
  let w : ι → ℝ := fun i ↦ if γ i ∈ Icc a b then
    (if γ i = a ∨ γ i = b then 1 / 2 else 1) else 0
  have hw (i : ι) : w i =
      (((if γ i ≤ b then 1 else 0) + (if γ i < b then 1 else 0)) / 2 -
       ((if γ i ≤ a then 1 else 0) + (if γ i < a then 1 else 0)) / 2 : ℝ) := by
    simp only [w, mem_Icc]
    split_ifs <;> grind
  have hwt (i : ι) (t : ℝ) (ht : t ∈ Ioc a b) :
      w i * (if γ i < t then 1 else 0) =
        (if γ i < t then (1 : ℝ) else 0) -
        ((if γ i ≤ a then 1 else 0) + (if γ i < a then 1 else 0)) / 2 := by
    rw [hw]
    simp only [mem_Ioc] at ht
    split_ifs <;> grind
  have hmass := eq_add_measureReal_univ_of_measure hab.le hμ hrep
  have hi (i : ι) :
      (if γ i ∈ Icc a b then
        m i * (if γ i = a ∨ γ i = b then 1 / 2 else 1) * φ (γ i) else 0) =
      m i * w i * φ b + ∫ t, m i * w i * (if γ i < t then (1 : ℝ) else 0) ∂μ := by
    by_cases h : γ i ∈ Icc a b
    · rw [ite_eq_left h, integral_const_mul, hrep (γ i) h]
      simp only [w, ite_eq_left h]
      ring
    · simp only [w, h, ↓reduceIte, mul_zero, zero_mul, integral_zero, add_zero]
  have hsumint : (∑ i ∈ s, ∫ t, m i * w i * (if γ i < t then (1 : ℝ) else 0) ∂μ) =
      ∫ t, cumulativeLeft s m γ t -
        (cumulative s m γ a + cumulativeLeft s m γ a) / 2 ∂μ := by
    rw [← integral_finsetSum _ fun i _ ↦ (integrable_ite_lt (γ i)).const_mul _]
    apply integral_congr_ae
    filter_upwards [hμ] with t ht
    simp only [cumulativeLeft, cumulative, ← Finset.sum_add_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, hwt i t ht]
    split_ifs <;> ring
  have hconst : (∑ i ∈ s, m i * w i * φ b) =
      φ b * ((cumulative s m γ b + cumulativeLeft s m γ b) / 2 -
        (cumulative s m γ a + cumulativeLeft s m γ a) / 2) := by
    simp only [cumulative, cumulativeLeft, ← Finset.sum_add_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw]
    split_ifs <;> ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, hsumint, hconst,
    integral_sub (cumulativeLeft_integrable s m γ) (integrable_const _), integral_const, hmass]
  simp only [smul_eq_mul]
  ring


private lemma abs_sum_weighted_self_le {ι : Type*} (s : Finset ι) (m γ : ι → ℝ)
    {a A : ℝ} {φ G g : ℝ → ℝ} (hφ0 : 0 ≤ φ a)
    (hR : |cumulative s m γ a - G a| ≤ A * Real.log a)
    (hL : |cumulativeLeft s m γ a - G a| ≤ A * Real.log a) :
    |(∑ i ∈ s, if γ i ∈ Icc a a then
        m i * (if γ i = a ∨ γ i = a then 1 / 2 else 1) * φ (γ i) else 0) -
      ∫ x in a..a, φ x * g x| ≤
      A * (2 * φ a * Real.log a + ∫ x in a..a, φ x / x) := by
  have hs : (∑ i ∈ s, if γ i ∈ Icc a a then
      m i * (if γ i = a ∨ γ i = a then 1 / 2 else 1) * φ (γ i) else 0) =
      φ a * ((cumulative s m γ a - G a) - (cumulativeLeft s m γ a - G a)) / 2 := by
    simp only [cumulative, cumulativeLeft]
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mem_Icc]
    split_ifs <;> grind
  rw [hs, intervalIntegral.integral_same, intervalIntegral.integral_same, sub_zero, add_zero]
  have h1 := abs_le.mp hR
  have h2 := abs_le.mp hL
  have hdiff : |((cumulative s m γ a - G a) - (cumulativeLeft s m γ a - G a)) / 2| ≤
      A * Real.log a := by
    rw [abs_le]
    constructor <;> linarith
  have hmul := abs_mul_le_mul_of_abs_le hφ0 hdiff
  have hnonneg : 0 ≤ φ a * (A * Real.log a) := (abs_nonneg _).trans hmul
  rw [mul_div_assoc]
  nlinarith

private lemma abs_weighted_discrepancy_le {pb pa qb qa eb ea iu iv iφ : ℝ}
    (hb : |pb * qb| ≤ pb * eb) (ha : |pa * qa| ≤ pa * ea) (hi : |iu| ≤ iv)
    (he : iφ = pb * eb - pa * ea + iv) :
    |pb * qb - pa * qa + iu| ≤ 2 * (pa * ea) + iφ := by
  have h1 := abs_add_le (pb * qb - pa * qa) iu
  have h2 := abs_sub (pb * qb) (pa * qa)
  linarith

/-- **Weighted sums over a finite family.** Let the cumulative sums of a finite family of real
points differ from a continuously differentiable function G by at most A log t. For a
continuous nonnegative nonincreasing weight, the weighted sum over the points in [a, b],
with endpoints counted at half weight, differs from the corresponding integral by at most
A (2 φ(a) log a + ∫_a^b φ(t) / t dt). -/
theorem abs_sum_weighted_sub_integral_le_of_antitoneOn {ι : Type*} (s : Finset ι)
    (m γ : ι → ℝ) {a b A T₀ : ℝ} (ha : 1 < a) (hab : a ≤ b) (hT : T₀ < a)
    {φ G g : ℝ → ℝ} (hφc : ContinuousOn φ (Icc a b)) (hφa : AntitoneOn φ (Icc a b))
    (hφ0 : ∀ x ∈ Icc a b, 0 ≤ φ x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ t, T₀ ≤ t → t ≤ b →
      |(∑ i ∈ s, if γ i ≤ t then m i else 0) - G t| ≤ A * Real.log t) :
    |(∑ i ∈ s, if γ i ∈ Icc a b then
        m i * (if γ i = a ∨ γ i = b then 1 / 2 else 1) * φ (γ i) else 0) -
      ∫ x in a..b, φ x * g x| ≤
      A * (2 * φ a * Real.log a + ∫ x in a..b, φ x / x) := by
  have ha0 : 0 < a := by linarith
  have hamin : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbmax : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha0.trans_le hx.1
  have hR (u : ℝ) (hu : u ∈ Icc a b) :
      |cumulative s m γ u - G u| ≤ A * Real.log u := hbound u (hT.le.trans hu.1) hu.2
  have hL (u : ℝ) (hu : u ∈ Icc a b) :
      |cumulativeLeft s m γ u - G u| ≤ A * Real.log u :=
    abs_cumulativeLeft_sub_le s m γ (hpos u hu) hu.2 (hT.trans_le hu.1)
      (hG u hu).continuousAt hbound
  have havg (u : ℝ) (hu : u ∈ Icc a b) :
      |(cumulative s m γ u + cumulativeLeft s m γ u) / 2 - G u| ≤ A * Real.log u := by
    have h1 := abs_le.mp (hR u hu)
    have h2 := abs_le.mp (hL u hu)
    rw [abs_le]
    constructor <;> linarith
  -- Treat a degenerate interval separately; otherwise use the tail measure of the weight.
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    exact abs_sum_weighted_self_le s m γ (hφ0 a hamin) (hR a hamin) (hL a hamin)
  obtain ⟨μ, hfin, hμ, hrep⟩ := exists_measure_eq_add_integral_of_antitoneOn hab hφc hφa
  have := hfin
  have hGcont : ContinuousOn G (Icc a b) := fun x hx ↦ (hG x hx).continuousAt.continuousWithinAt
  have hGμ : Integrable G μ := integrable_of_continuousOn_ae hμ hGcont
  have hLμ : Integrable (cumulativeLeft s m γ) μ := cumulativeLeft_integrable s m γ
  let E : ℝ → ℝ := fun t ↦ A * Real.log t
  have hE (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt E (A * x⁻¹) x :=
    (Real.hasDerivAt_log (hpos x hx).ne').const_mul A
  have hEc : ContinuousOn (fun x : ℝ ↦ A * x⁻¹) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦ (hpos x hx).ne')
  have hEμ : Integrable E μ := integrable_of_continuousOn_ae hμ
    (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx ↦ (hpos x hx).ne'))
  have hS := sum_weighted_eq s m γ hlt hμ hrep
  have hI := integral_mul_eq_of_measure hab hμ hrep hG hg
  have hIE := integral_mul_eq_of_measure hab hμ hrep hE hEc
  have hdiff :
      (∑ i ∈ s, if γ i ∈ Icc a b then
        m i * (if γ i = a ∨ γ i = b then 1 / 2 else 1) * φ (γ i) else 0) -
      (∫ x in a..b, φ x * g x) =
      φ b * ((cumulative s m γ b + cumulativeLeft s m γ b) / 2 - G b) -
      φ a * ((cumulative s m γ a + cumulativeLeft s m γ a) / 2 - G a) +
      ∫ t, (cumulativeLeft s m γ t - G t) ∂μ := by
    rw [hS, hI, integral_sub hLμ hGμ]
    ring
  have hint : |∫ t, (cumulativeLeft s m γ t - G t) ∂μ| ≤ ∫ t, E t ∂μ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hEμ
    filter_upwards [hμ] with t ht
    rw [Real.norm_eq_abs]
    exact hL t (Ioc_subset_Icc_self ht)
  have hEI : (∫ x in a..b, φ x * (A * x⁻¹)) = A * ∫ x in a..b, φ x / x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  -- Apply integration by parts to the logarithmic error bound to absorb the boundary terms.
  rw [hdiff]
  refine (abs_weighted_discrepancy_le
    (abs_mul_le_mul_of_abs_le (hφ0 b hbmax) (havg b hbmax))
    (abs_mul_le_mul_of_abs_le (hφ0 a hamin) (havg a hamin)) hint hIE).trans_eq ?_
  rw [hEI]
  ring

end TauCeti

