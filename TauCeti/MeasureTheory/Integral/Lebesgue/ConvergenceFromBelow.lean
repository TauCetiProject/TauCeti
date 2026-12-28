/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Convergence of Lebesgue integrals from below

If the functions `f i` converge almost everywhere to `g` and are eventually at most `g`, then
their integrals converge to the integral of `g`. This is Fatou's lemma for the lower bound and
monotonicity for the upper bound. No integrability is needed, and the family need not be monotone,
so the statement complements both the dominated and the monotone convergence theorem. On a countable
space `TauCeti.tendsto_lintegral_countable_of_eventually_le` gives the same conclusion along an
arbitrary filter.

## Main statements

* `TauCeti.tendsto_lintegral_of_eventually_le_of_tendsto`: convergence of the integrals of
  functions bounded by their almost everywhere limit.
* `TauCeti.tendsto_lintegral_ofReal_prod_mul`: the case of product weights `∏ i, w N (x i)` on
  `ι → X` whose one-variable factors are bounded by their pointwise limit.
* `TauCeti.setLIntegral_univ_pi_ofReal_prod_mul`: the integral of a product weight over a box is the
  integral over the whole space of the weight with the indicators of the sides in its factors. It
  brings integrals over varying boxes into the form of the previous statement.
* `TauCeti.tendsto_setLIntegral_univ_pi_ofReal_prod_mul_one_sub_div_pow`: the integrals of product
  weights with factors `ρ t * (1 - g t / N) ^ N`, cut off to `g t < N`, converge to the integral
  with factors `ρ t * exp (-g t)`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Topology
open scoped ENNReal

/-- If the functions `f i` are eventually almost everywhere measurable, tend to `g` almost
everywhere and are eventually bounded by `g` almost everywhere, then `∫⁻ x, f i x ∂μ` tends to
`∫⁻ x, g x ∂μ`, which may be infinite. -/
theorem tendsto_lintegral_of_eventually_le_of_tendsto {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) μ) (hle : ∀ᶠ i in l, ∀ᵐ x ∂μ, f i x ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫⁻ x, f i x ∂μ) l (𝓝 (∫⁻ x, g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le ?_
    (limsup_le_of_le (by isBoundedDefault) (hle.mono fun i hi ↦ lintegral_mono_ae hi))
  -- Fatou's lemma needs every function to be measurable, so replace the others by `0`.
  classical
  let F (i : ι) : α → ℝ≥0∞ := if AEMeasurable (f i) μ then f i else 0
  have hF (i : ι) : AEMeasurable (F i) μ := by
    by_cases h : AEMeasurable (f i) μ
    · simpa only [F, ite_eq_left h] using h
    · simpa only [F, ite_eq_right h] using measurable_zero.aemeasurable
  have hFf : ∀ᶠ i in l, F i = f i := hf.mono fun i hi ↦ ite_eq_left hi
  calc ∫⁻ x, g x ∂μ = ∫⁻ x, liminf (fun i ↦ F i x) l ∂μ :=
        lintegral_congr_ae (hlim.mono fun x hx ↦
          (hx.congr' (hFf.mono fun i hi ↦ (congrFun hi x).symm)).liminf_eq.symm)
    _ ≤ liminf (fun i ↦ ∫⁻ x, F i x ∂μ) l := lintegral_liminf_le' hF
    _ = liminf (fun i ↦ ∫⁻ x, f i x ∂μ) l :=
        liminf_congr (hFf.mono fun i hi ↦ by rw [hi])

/-- **Passing to the limit in the factors of a product weight.** Let the functions `w N : X → ℝ` be
eventually measurable, nonnegative and bounded by `v`, and pointwise convergent to `v`. Then, for
any almost everywhere measurable `G`, the integrals of the positive part of
`(∏ i, w N (x i)) * G x` tend to the integral of the positive part of `(∏ i, v (x i)) * G x`, which
may be infinite. -/
theorem tendsto_lintegral_ofReal_prod_mul {ι X κ : Type*} [Fintype ι] [MeasurableSpace X]
    {l : Filter κ} [l.IsCountablyGenerated] (μ : Measure (ι → X)) {w : κ → X → ℝ} {v : X → ℝ}
    {G : (ι → X) → ℝ} (hw : ∀ᶠ N in l, Measurable (w N)) (h0 : ∀ᶠ N in l, ∀ t, 0 ≤ w N t)
    (hle : ∀ᶠ N in l, ∀ t, w N t ≤ v t) (hlim : ∀ t, Tendsto (fun N ↦ w N t) l (𝓝 (v t)))
    (hG : AEMeasurable G μ) :
    Tendsto (fun N ↦ ∫⁻ x, ENNReal.ofReal ((∏ i, w N (x i)) * G x) ∂μ) l
      (𝓝 (∫⁻ x, ENNReal.ofReal ((∏ i, v (x i)) * G x) ∂μ)) := by
  refine tendsto_lintegral_of_eventually_le_of_tendsto (hw.mono fun N hN ↦ ?_)
    ((h0.and hle).mono fun N hN ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · exact ((Finset.measurable_prod _ fun i _ ↦
      hN.comp (measurable_pi_apply i)).aemeasurable.mul hG).ennreal_ofReal
  · have hprod : ∏ i, w N (x i) ≤ ∏ i, v (x i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ hN.1 (x i)) fun i _ ↦ hN.2 (x i)
    have hprod0 : 0 ≤ ∏ i, w N (x i) := Finset.prod_nonneg fun i _ ↦ hN.1 (x i)
    rw [ENNReal.ofReal_mul hprod0, ENNReal.ofReal_mul (hprod0.trans hprod)]
    gcongr
  · exact ENNReal.tendsto_ofReal ((tendsto_finsetProd _ fun i _ ↦ hlim (x i)).mul_const _)

/-- **A product weight over a box.** The integral of the positive part of `(∏ i, w i (x i)) * G x`
over the box with sides `s i` is the integral over the whole space after each factor `w i` is
replaced by its restriction `(s i).indicator (w i)`. -/
theorem setLIntegral_univ_pi_ofReal_prod_mul {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i, X i)) {s : ∀ i, Set (X i)}
    (hs : ∀ i, MeasurableSet (s i)) (w : ∀ i, X i → ℝ) (G : (∀ i, X i) → ℝ) :
    ∫⁻ x in Set.univ.pi s, ENNReal.ofReal ((∏ i, w i (x i)) * G x) ∂μ =
      ∫⁻ x, ENNReal.ofReal ((∏ i, (s i).indicator (w i) (x i)) * G x) ∂μ := by
  classical
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  refine lintegral_congr fun x ↦ ?_
  simp only [Set.indicator_apply, Fintype.prod_ite_zero, Set.mem_univ_pi, ite_mul, zero_mul,
    apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

/-- **Exponential weights as limits of truncated powers.** Let `ρ` be nonnegative on `S`. As
`N → ∞`, the integrals of the positive part of `(∏ i, ρ (x i) * (1 - g (x i) / N) ^ N) * G x` over
the points `x` with coordinates in `S ∩ {t | g t < N}` tend to the integral of the positive part of
`(∏ i, ρ (x i) * exp (-g (x i))) * G x` over the points with coordinates in `S`, which may be
infinite. -/
theorem tendsto_setLIntegral_univ_pi_ofReal_prod_mul_one_sub_div_pow {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] (μ : Measure (ι → X)) {S : Set X} {ρ g : X → ℝ} {G : (ι → X) → ℝ}
    (hS : MeasurableSet S) (hρ : Measurable ρ) (hρ0 : ∀ t ∈ S, 0 ≤ ρ t) (hg : Measurable g)
    (hG : AEMeasurable G μ) :
    Tendsto (fun N : ℕ ↦ ∫⁻ x in Set.univ.pi fun _ ↦ S ∩ {t | g t < N},
        ENNReal.ofReal ((∏ i, ρ (x i) * (1 - g (x i) / N) ^ N) * G x) ∂μ) atTop
      (𝓝 (∫⁻ x in Set.univ.pi fun _ ↦ S,
        ENNReal.ofReal ((∏ i, ρ (x i) * Real.exp (-g (x i))) * G x) ∂μ)) := by
  have hSN (N : ℕ) : MeasurableSet (S ∩ {t | g t < N}) :=
    hS.inter (measurableSet_lt hg measurable_const)
  rw [setLIntegral_univ_pi_ofReal_prod_mul μ (fun _ ↦ hS) fun _ t ↦ ρ t * Real.exp (-g t)]
  simp only [fun N : ℕ ↦ setLIntegral_univ_pi_ofReal_prod_mul μ (fun _ ↦ hSN N)
    fun _ t ↦ ρ t * (1 - g t / N) ^ N]
  refine tendsto_lintegral_ofReal_prod_mul μ (.of_forall fun N ↦ ?_) (.of_forall fun N t ↦ ?_)
    (.of_forall fun N t ↦ ?_) (fun t ↦ ?_) hG
  · exact Measurable.indicator (by fun_prop) (hSN N)
  · refine Set.indicator_nonneg (fun t (ht : t ∈ S ∧ g t < N) ↦ ?_) t
    exact mul_nonneg (hρ0 t ht.1)
      (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ ht.2.le N.cast_nonneg)) _)
  · refine Set.indicator_apply_le' (fun ht ↦ ?_) fun _ ↦
      Set.indicator_nonneg (fun t ht ↦ mul_nonneg (hρ0 t ht) (Real.exp_pos _).le) t
    rw [Set.indicator_of_mem ht.1]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_div_pow_le_exp_neg ht.2.le) (hρ0 t ht.1)
  · by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      refine ((Real.tendsto_one_add_div_pow_exp (-g t)).const_mul (ρ t)).congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (g t)] with N hN
      rw [Set.indicator_of_mem (Set.mem_inter ht hN), neg_div, ← sub_eq_add_neg]
    · rw [Set.indicator_of_notMem ht]
      exact tendsto_const_nhds.congr fun N ↦
        (Set.indicator_of_notMem (fun h ↦ ht (Set.mem_of_mem_inter_left h)) _).symm

end TauCeti
