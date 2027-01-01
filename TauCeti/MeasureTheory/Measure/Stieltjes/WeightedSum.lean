/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Monotone weighted sums over finite families

A continuous nonincreasing function on a compact interval is the tail of a finite Stieltjes
measure. Fubini's theorem then compares a weighted sum over a finite family of real points with
an integral, when the cumulative sums of the family are close to a continuously differentiable
function. The endpoints of the interval are counted with weight one half. The exact discrepancy
is expressed through the differences between the cumulative sums and that function; bounding it
gives Lehman's estimate for an arbitrary differentiable error bound.

## Main results

* `TauCeti.exists_measure_eq_add_measureReal_Ioi_of_antitoneOn`: a continuous nonincreasing
  function on [a, b] is its value at b plus the tail of a finite measure.
* `TauCeti.integral_mul_deriv_eq_mul_sub_mul_add_integral`: integration by parts against a tail
  measure.
* `TauCeti.sum_weighted_sub_integral_eq`: the exact difference between a weighted sum and the
  corresponding integral.
* `TauCeti.abs_sum_weighted_sub_integral_le_of_antitoneOn`: the estimate for this difference.

## References

* R. S. Lehman, *On the difference π(x) − li(x)*, Acta Arith. 11 (1966), 397–410, Lemma 1,
  doi:10.4064/aa-11-4-397-410.
* R. P. Brent, D. J. Platt and T. S. Trudgian, *Accurate estimation of sums over zeros of the
  Riemann zeta-function*, Math. Comp. 90 (2021), Lemma 1.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

/-- A continuous nonincreasing function on a closed interval is its value at the right endpoint
plus the tail function of a finite measure concentrated on the interval. -/
theorem exists_measure_eq_add_measureReal_Ioi_of_antitoneOn {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Icc a b)) (hanti : AntitoneOn φ (Icc a b)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, t ∈ Ioc a b) ∧
      ∀ x ∈ Icc a b, φ x = φ b + μ.real (Ioi x) := by
  let f : Icc a b → ℝ := fun t ↦ -φ t
  have hf : Monotone f := fun x y hxy ↦ neg_le_neg (hanti x.property y.property hxy)
  let F : StieltjesFunction ℝ := (hf.IccExtend (h := hab)).stieltjesFunction
  have hcont : Continuous (IccExtend hab f) := continuous_IccExtend_iff.2 hc.domRestrict.neg
  have hF (t : ℝ) (ht : t ∈ Icc a b) : F t = -φ t := by
    dsimp only [F]
    rw [Monotone.stieltjesFunction_eq, hcont.continuousAt.continuousWithinAt.rightLim_eq,
      IccExtend_of_mem hab f ht]
  let μ := F.measure.restrict (Ioc a b)
  have hfin : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_restrict, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  refine ⟨μ, hfin, ae_restrict_mem measurableSet_Ioc, fun x hx ↦ ?_⟩
  rw [measureReal_restrict_apply measurableSet_Ioi]
  have he : Ioi x ∩ Ioc a b = Ioc x b := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor <;> intro h
    · exact ⟨h.1, h.2.2⟩
    · exact ⟨h.1, lt_of_le_of_lt hx.1 h.1, h.2⟩
  rw [he, measureReal_def, StieltjesFunction.measure_Ioc, hF b ⟨hab, le_rfl⟩, hF x hx,
    ENNReal.toReal_ofReal (by linarith [hanti hx ⟨hab, le_rfl⟩ hx.2])]
  simp

private lemma integral_ite_lt (μ : Measure ℝ) (x c : ℝ) :
    (∫ t, (if x < t then c else 0) ∂μ) = μ.real (Ioi x) * c := by
  have he : (fun t : ℝ ↦ if x < t then c else 0) = (Ioi x).indicator (fun _ ↦ c) := by
    ext t
    simp [indicator]
  rw [he, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul]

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
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + μ.real (Ioi x)) :
    φ a = φ b + μ.real univ := by
  rw [hrep a ⟨le_rfl, hab⟩]
  congr 1
  have he : (Ioi a : Set ℝ) =ᵐ[μ] (univ : Set ℝ) := by
    filter_upwards [hμ] with t ht
    exact iff_of_true ht.1 (mem_univ t)
  exact congrArg ENNReal.toReal (measure_congr he)

private lemma integrable_weighted_kernel {a b : ℝ} {g : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hg : IntegrableOn g (Ioc a b)) :
    Integrable (Function.uncurry fun x t ↦ if x < t then g x else 0)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod μ) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hgν : Integrable g ν := hg
  have hprod : Integrable (fun z : ℝ × ℝ ↦ g z.1 * (1 : ℝ)) (ν.prod μ) :=
    hgν.mul_prod (integrable_const 1)
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  convert hprod.indicator hs using 1
  ext z
  simp [indicator, Function.uncurry]

private lemma setIntegral_Iio_weighted_kernel {a b : ℝ} {G g : ℝ → ℝ}
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hg : IntegrableOn g (Ioc a b))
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
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      (hg.mono_set (Ioc_subset_Ioc_right ht.2))

/-- **Integration by parts for a tail measure.** If φ(x) = φ(b) + μ{t | x < t} on [a, b]
for a finite measure μ concentrated on (a, b], and G has integrable derivative g on [a, b],
then ∫_a^b φ(x) g(x) dx = φ(b) G(b) - φ(a) G(a) + ∫ G dμ. The measure μ may have atoms,
so φ need not be continuous. -/
theorem integral_mul_deriv_eq_mul_sub_mul_add_integral {a b : ℝ} (hab : a ≤ b) {φ G g : ℝ → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b)
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + μ.real (Ioi x))
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, φ x * g x) =
      φ b * G b - φ a * G a + ∫ t, G t ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hν : ∀ᵐ t ∂ν, t ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hgν : Integrable g ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg
  have hGcont : ContinuousOn G (Icc a b) := fun x hx ↦
    (hG x hx).continuousAt.continuousWithinAt
  have hGμ : Integrable G μ := integrable_of_continuousOn_ae hμ hGcont
  let K : ℝ → ℝ → ℝ := fun x t ↦ if x < t then g x else 0
  have hK : Integrable (Function.uncurry K) (ν.prod μ) := integrable_weighted_kernel hgν
  have hmass := eq_add_measureReal_univ_of_measure hab hμ hrep
  have hpoint : ∀ᵐ x ∂ν, φ x * g x =
      φ b * g x + ∫ t, K x t ∂μ := by
    filter_upwards [hν] with x hx
    dsimp only [K]
    rw [integral_ite_lt, hrep x (Ioc_subset_Icc_self hx)]
    ring
  have htotal : (∫ x in Ioc a b, g x) = G b - G a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hG x (by simpa [uIcc_of_le hab] using hx))
      hg
  -- Expand the weight into its tail integral and exchange the order of integration.
  rw [intervalIntegral.integral_of_le hab]
  dsimp only [ν] at hpoint hK
  rw [integral_congr_ae hpoint,
    integral_add (f := fun x ↦ φ b * g x) (g := fun x ↦ ∫ t, K x t ∂μ)
      (hgν.const_mul _) hK.integral_prod_left, integral_const_mul,
    integral_integral_swap hK,
    integral_congr_ae (hμ.mono fun t ht ↦ setIntegral_Iio_weighted_kernel hG hgν t ht),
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

private lemma abs_cumulativeLeft_sub_le {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) {b T₀ : ℝ}
    {G E : ℝ → ℝ} {u : ℝ} (hub : u ≤ b) (hT : T₀ < u)
    (hGc : ContinuousAt G u) (hEc : ContinuousAt E u)
    (hbound : ∀ t, T₀ ≤ t → t ≤ b → |cumulative s m γ t - G t| ≤ E t) :
    |cumulativeLeft s m γ u - G u| ≤ E u := by
  have hlim : Tendsto (fun t ↦ |cumulativeLeft s m γ u - G t| - E t)
      (𝓝[<] u) (𝓝 (|cumulativeLeft s m γ u - G u| - E u)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuousAt_const.sub hGc).abs.sub hEc).tendsto
  have hev : ∀ᶠ t in 𝓝[<] u, |cumulativeLeft s m γ u - G t| - E t ≤ 0 := by
    filter_upwards [eventually_cumulative_eq_left s m γ u,
      nhdsWithin_le_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin] with t ht htT (htu : t < u)
    rw [← ht, sub_nonpos]
    exact hbound t (le_of_lt htT) (htu.le.trans hub)
  exact sub_nonpos.mp (le_of_tendsto hlim hev)

private lemma abs_avg_cumulative_sub_le {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) {b T₀ : ℝ}
    {G E : ℝ → ℝ} {u : ℝ} (hub : u ≤ b) (hT : T₀ < u)
    (hGc : ContinuousAt G u) (hEc : ContinuousAt E u)
    (hbound : ∀ t, T₀ ≤ t → t ≤ b → |cumulative s m γ t - G t| ≤ E t) :
    |(cumulative s m γ u + cumulativeLeft s m γ u) / 2 - G u| ≤ E u := by
  have h1 := abs_le.mp (hbound u hT.le hub)
  have h2 := abs_le.mp (abs_cumulativeLeft_sub_le s m γ hub hT hGc hEc hbound)
  rw [abs_le]
  constructor <;> linarith

private lemma sum_weighted_eq {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) {a b : ℝ}
    (hab : a < b) {φ : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b)
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + μ.real (Ioi x)) :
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
    · rw [ite_eq_left h, integral_const_mul, integral_ite_lt, mul_one, hrep (γ i) h]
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
    {a B : ℝ} {φ G g e : ℝ → ℝ} (hφ0 : 0 ≤ φ a)
    (hR : |cumulative s m γ a - G a| ≤ B)
    (hL : |cumulativeLeft s m γ a - G a| ≤ B) :
    |(∑ i ∈ s, if γ i ∈ Icc a a then
        m i * (if γ i = a ∨ γ i = a then 1 / 2 else 1) * φ (γ i) else 0) -
      ∫ x in a..a, φ x * g x| ≤
      2 * φ a * B + ∫ x in a..a, φ x * e x := by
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
  have hdiff : |((cumulative s m γ a - G a) - (cumulativeLeft s m γ a - G a)) / 2| ≤ B := by
    rw [abs_le]
    constructor <;> linarith
  have hmul : |φ a * (((cumulative s m γ a - G a) -
      (cumulativeLeft s m γ a - G a)) / 2)| ≤ φ a * B := by
    rw [abs_mul, abs_of_nonneg hφ0]
    exact mul_le_mul_of_nonneg_left hdiff hφ0
  have hnonneg : 0 ≤ φ a * B := (abs_nonneg _).trans hmul
  rw [mul_div_assoc]
  nlinarith

private lemma abs_weighted_discrepancy_le {pb pa qb qa eb ea iu iv iφ : ℝ}
    (hpb : 0 ≤ pb) (hpa : 0 ≤ pa) (hb : |qb| ≤ eb) (ha : |qa| ≤ ea) (hi : |iu| ≤ iv)
    (he : iφ = pb * eb - pa * ea + iv) :
    |pb * qb - pa * qa + iu| ≤ 2 * (pa * ea) + iφ := by
  have hb' : |pb * qb| ≤ pb * eb := by
    rw [abs_mul, abs_of_nonneg hpb]
    exact mul_le_mul_of_nonneg_left hb hpb
  have ha' : |pa * qa| ≤ pa * ea := by
    rw [abs_mul, abs_of_nonneg hpa]
    exact mul_le_mul_of_nonneg_left ha hpa
  have h1 := abs_add_le (pb * qb - pa * qa) iu
  have h2 := abs_sub (pb * qb) (pa * qa)
  linarith

/-- **Exact discrepancy of a weighted sum.** Let φ be the tail function of a finite measure μ
on (a, b], and let G have integrable derivative g on [a, b]. The sum of φ over a finite family,
with half weights at the endpoints, minus ∫_a^b φ g equals the boundary terms and the integral
against μ of the differences between the family's cumulative sums and G. -/
theorem sum_weighted_sub_integral_eq {ι : Type*} (s : Finset ι) (m γ : ι → ℝ) {a b : ℝ}
    (hab : a < b) {φ G g : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b)
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + μ.real (Ioi x))
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hg : IntervalIntegrable g volume a b) :
    (∑ i ∈ s, if γ i ∈ Icc a b then
        m i * (if γ i = a ∨ γ i = b then 1 / 2 else 1) * φ (γ i) else 0) -
      (∫ x in a..b, φ x * g x) =
      φ b * (((∑ i ∈ s, if γ i ≤ b then m i else 0) +
          (∑ i ∈ s, if γ i < b then m i else 0)) / 2 - G b) -
      φ a * (((∑ i ∈ s, if γ i ≤ a then m i else 0) +
          (∑ i ∈ s, if γ i < a then m i else 0)) / 2 - G a) +
      ∫ t, ((∑ i ∈ s, if γ i < t then m i else 0) - G t) ∂μ := by
  have hS := sum_weighted_eq s m γ hab hμ hrep
  have hI := integral_mul_deriv_eq_mul_sub_mul_add_integral hab.le hμ hrep hG hg
  have hGμ : Integrable G μ := integrable_of_continuousOn_ae hμ
    (fun x hx ↦ (hG x hx).continuousAt.continuousWithinAt)
  rw [hS, hI]
  have hsub : (∫ t, ((∑ i ∈ s, if γ i < t then m i else 0) - G t) ∂μ) =
      (∫ t, cumulativeLeft s m γ t ∂μ) - ∫ t, G t ∂μ :=
    integral_sub (cumulativeLeft_integrable s m γ) hGμ
  rw [hsub]
  dsimp only [cumulative, cumulativeLeft]
  ring

private lemma abs_integral_cumulativeLeft_sub_le {ι : Type*} (s : Finset ι) (m γ : ι → ℝ)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT : T₀ < a) {φ G E e : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Ioc a b)
    (hrep : ∀ x ∈ Icc a b, φ x = φ b + μ.real (Ioi x))
    (hGc : ∀ x ∈ Icc a b, ContinuousAt G x)
    (hE : ∀ x ∈ Icc a b, HasDerivAt E (e x) x) (he : IntervalIntegrable e volume a b)
    (hbound : ∀ t, T₀ ≤ t → t ≤ b → |cumulative s m γ t - G t| ≤ E t) :
    |∫ t, (cumulativeLeft s m γ t - G t) ∂μ| ≤
      (∫ x in a..b, φ x * e x) - φ b * E b + φ a * E a := by
  have hEμ : Integrable E μ := integrable_of_continuousOn_ae hμ
    (fun x hx ↦ (hE x hx).continuousAt.continuousWithinAt)
  have hint : |∫ t, (cumulativeLeft s m γ t - G t) ∂μ| ≤ ∫ t, E t ∂μ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hEμ
    filter_upwards [hμ] with t ht
    rw [Real.norm_eq_abs]
    have ht' := Ioc_subset_Icc_self ht
    exact abs_cumulativeLeft_sub_le s m γ ht'.2 (hT.trans_le ht'.1) (hGc t ht')
      (hE t ht').continuousAt hbound
  -- Apply integration by parts to the error bound to absorb the boundary terms.
  have hIE := integral_mul_deriv_eq_mul_sub_mul_add_integral hab hμ hrep hE he
  linarith

/-- **Weighted sums over a finite family.** Let the cumulative sums of a finite family of real
points differ from a function G by at most an error E, where G and E have integrable derivatives
g and e on [a, b]. For a continuous nonnegative nonincreasing weight, the weighted sum over the
points in [a, b], with endpoints counted at half weight, differs from the corresponding integral
by at most 2 φ(a) E(a) + ∫_a^b φ(t) e(t) dt. For E(t) = A log t this is Lehman's estimate
(Lehman 1966, Lemma 1), in the form of Brent–Platt–Trudgian (2021, Lemma 1). -/
theorem abs_sum_weighted_sub_integral_le_of_antitoneOn {ι : Type*} (s : Finset ι)
    (m γ : ι → ℝ) {a b T₀ : ℝ} (hab : a ≤ b) (hT : T₀ < a)
    {φ G g E e : ℝ → ℝ} (hφc : ContinuousOn φ (Icc a b)) (hφa : AntitoneOn φ (Icc a b))
    (hφ0 : ∀ x ∈ Icc a b, 0 ≤ φ x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x)
    (hg : IntervalIntegrable g volume a b)
    (hE : ∀ x ∈ Icc a b, HasDerivAt E (e x) x)
    (he : IntervalIntegrable e volume a b)
    (hbound : ∀ t, T₀ ≤ t → t ≤ b →
      |(∑ i ∈ s, if γ i ≤ t then m i else 0) - G t| ≤ E t) :
    |(∑ i ∈ s, if γ i ∈ Icc a b then
        m i * (if γ i = a ∨ γ i = b then 1 / 2 else 1) * φ (γ i) else 0) -
      ∫ x in a..b, φ x * g x| ≤
      2 * φ a * E a + ∫ x in a..b, φ x * e x := by
  have hamin : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbmax : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hGc (u : ℝ) (hu : u ∈ Icc a b) : ContinuousAt G u := (hG u hu).continuousAt
  -- Treat a degenerate interval separately; otherwise use the tail measure of the weight.
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    exact abs_sum_weighted_self_le s m γ (hφ0 a hamin) (hbound a hT.le le_rfl)
      (abs_cumulativeLeft_sub_le s m γ le_rfl hT (hGc a hamin) (hE a hamin).continuousAt hbound)
  obtain ⟨μ, hfin, hμ, hrep⟩ := exists_measure_eq_add_measureReal_Ioi_of_antitoneOn hab hφc hφa
  have := hfin
  have hdiff :
      (∑ i ∈ s, if γ i ∈ Icc a b then
        m i * (if γ i = a ∨ γ i = b then 1 / 2 else 1) * φ (γ i) else 0) -
      (∫ x in a..b, φ x * g x) =
      φ b * ((cumulative s m γ b + cumulativeLeft s m γ b) / 2 - G b) -
      φ a * ((cumulative s m γ a + cumulativeLeft s m γ a) / 2 - G a) +
      ∫ t, (cumulativeLeft s m γ t - G t) ∂μ :=
    sum_weighted_sub_integral_eq s m γ hlt hμ hrep hG hg
  have hint := abs_integral_cumulativeLeft_sub_le s m γ hab hT hμ hrep hGc hE he hbound
  have hav := fun u hu ↦ abs_avg_cumulative_sub_le s m γ (u := u) hu.2 (hT.trans_le hu.1)
    (hGc u hu) (hE u hu).continuousAt hbound
  rw [hdiff]
  refine (abs_weighted_discrepancy_le (pb := φ b) (pa := φ a)
    (hφ0 b hbmax) (hφ0 a hamin) (hav b hbmax) (hav a hamin) hint
    (iφ := ∫ x in a..b, φ x * e x) (by ring)).trans_eq ?_
  ring

end TauCeti
