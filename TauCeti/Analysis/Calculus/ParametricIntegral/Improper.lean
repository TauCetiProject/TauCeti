/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Normed.MulAction
public import TauCeti.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Improper integrals with a moving lower endpoint

`TauCeti.continuousOn_integral_kernel_smul` proves continuity of
`x ↦ ∫ v in Ioi x, K x v • F v ∂μ` for measures vanishing on singletons. Each integrand
is almost everywhere strongly measurable on `(x, ∞)`. At each `x > a` the map
`y ↦ K y v • F v` need only be continuous at `x` for almost every `v > x`. This allows jumps
in the integration variable. Assume `‖K x v‖ ≤ P x * Q v` for each `x > a` and almost every
`v > x`, with `P` bounded on compact subintervals and `Q * ‖F‖` integrable on each tail.
The estimates `TauCeti.integrableOn_kernel_smul` and `TauCeti.norm_integral_kernel_smul_le`
from `TauCeti.MeasureTheory.Integral.Bochner.Basic` apply on each slice.

For Lebesgue measure, `TauCeti.hasDerivAt_integral_kernel_smul` differentiates this integral
when, for almost every `v > a`, the map `x ↦ K x v` tends to zero as `x` approaches `v`
from below and has derivative `K₁ x v` at each `x ∈ (a, v)`. Each
original integrand `v ↦ K x v • F v` must be integrable on `(x, ∞)`. Only the derivative kernel
`K₁` needs a separable bound. Assume `‖K₁ x v‖ ≤ P₁ x * Q v` for each `x > a` and almost
every `v > x`, with `P₁` bounded on compact intervals in `(a, ∞)` and `Q * ‖F‖` integrable
on each tail. For almost every `v > a` the derivative integrand must be continuous in
`x` on `(a, v)`. Its measurability in `v` follows from
`TauCeti.aestronglyMeasurable_of_hasDerivAt_Ioi`.
The proof writes an increment as a double integral and exchanges the order of integration.
For incomplete target spaces both integrals vanish by Mathlib's convention for the Bochner
integral.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TauCeti

/-- A derivative in the parameter at `x` is almost everywhere strongly measurable on
`(x, ∞)` if, for `s` near `x`, the slice `f s` is almost everywhere strongly
measurable on `(s, ∞)`. Extend each slice by zero. For fixed `v > x` this leaves a whole
neighbourhood of `x` unchanged. -/
theorem aestronglyMeasurable_of_hasDerivAt_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {x : ℝ} {f : ℝ → ℝ → E} {g : ℝ → E}
    (hm : ∀ᶠ s in 𝓝 x, AEStronglyMeasurable (f s) (μ.restrict (Ioi s)))
    (hd : ∀ᵐ v ∂μ.restrict (Ioi x), HasDerivAt (fun y ↦ f y v) (g v) x) :
    AEStronglyMeasurable g (μ.restrict (Ioi x)) := by
  obtain ⟨t, ht, htm⟩ := eventually_iff_exists_mem.1 hm
  let G := t.indicator fun s ↦ (Ioi s).indicator (f s)
  have hG (s : ℝ) : AEStronglyMeasurable (G s) μ := by
    by_cases hs : s ∈ t
    · simp only [G, indicator_of_mem hs]
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 (htm s hs)
    · simp only [G, indicator_of_notMem hs]
      exact aestronglyMeasurable_zero
  have hD : ∀ᵐ v ∂μ.restrict (Ioi x), HasDerivAt (fun y ↦ G y v) (g v) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hd] with v hv hdv
    refine hdv.congr_of_eventuallyEq ?_
    filter_upwards [ht, gt_mem_nhds hv] with s hs hsv
    simp only [G, indicator_of_mem hs, indicator_of_mem (mem_Ioi.2 hsv)]
  refine (aestronglyMeasurable_deriv_of_ae_differentiableAt (f := G)
    (fun s ↦ (hG s).restrict) (hD.mono fun _ h ↦ h.differentiableAt)).congr ?_
  exact hD.mono fun _ h ↦ h.deriv

section Integrability

variable {𝕜 E : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E]
  [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]

variable {ι : Type*} {K : ι → ι → 𝕜} {P Q : ι → ℝ} {F : ι → E}

/-- A bound uniform in the first variable on a compact interval supplies a common majorant. -/
private lemma norm_kernel_smul_le_of_bound {x v : ι} {M : ℝ}
    (hK : ‖K x v‖ ≤ P x * Q v) (hP : ‖P x‖ ≤ M) :
    ‖K x v • F v‖ ≤ M * ‖Q v * ‖F v‖‖ := by
  refine (norm_smul_le_of_norm_le_mul hK _).trans ((Real.le_norm_self _).trans ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hP (norm_nonneg _)

end Integrability

section Integration

variable {𝕜 E : Type*} [SeminormedAddGroup 𝕜] [NormedAddCommGroup E]
  [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] [NormedSpace ℝ E]
  {a : ℝ} {K : ℝ → ℝ → 𝕜} {P Q : ℝ → ℝ} {F : ℝ → E}

/-- For measures vanishing on singletons, a tail integral is continuous under an a.e.
separable bound, with the first weight bounded on compact intervals and the second times
`‖F‖` integrable on each tail. The product need only be measurable almost everywhere in `v`
and continuous in the parameter at each `x` for almost every `v > x`. -/
theorem continuousOn_integral_kernel_smul {μ : Measure ℝ} [NullSingletonClass μ]
    (hm : ∀ x ∈ Ioi a, AEStronglyMeasurable (fun v ↦ K x v • F v) (μ.restrict (Ioi x)))
    (hc : ∀ x ∈ Ioi a, ∀ᵐ v ∂μ.restrict (Ioi x), ContinuousAt (fun y ↦ K y v • F v) x)
    (hKle : ∀ x, a < x → ∀ᵐ v ∂μ.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hP : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P z‖ ≤ M)
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x) μ) :
    ContinuousOn (fun x ↦ ∫ v in Ioi x, K x v • F v ∂μ) (Ioi a) := by
  intro x₀ (hx₀ : a < x₀)
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨c, hac, hcx⟩ := exists_between hx₀
  obtain ⟨M, hM⟩ := hP c (x₀ + 1) hac
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ ⟨hcx.le, (lt_add_one x₀).le⟩)
  -- extend the integrands by zero to the fixed ray `(c, ∞)`
  have heq : (fun x ↦ ∫ v in Ioi c, (Ioi x).indicator (fun v ↦ K x v • F v) v ∂μ) =ᶠ[𝓝 x₀]
      fun x ↦ ∫ v in Ioi x, K x v • F v ∂μ := by
    filter_upwards [Ioi_mem_nhds hcx] with x hx
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.2 hx.le]
  refine ContinuousAt.congr ?_ heq
  refine continuousAt_of_dominated (bound := fun v ↦ M * ‖Q v * ‖F v‖‖) ?_ ?_
    ((hFint c hac).norm.const_mul M) ?_
  · filter_upwards [Ioi_mem_nhds hcx] with x hx
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 (hm x (hac.trans hx))).restrict
  · filter_upwards [Ioo_mem_nhds hcx (lt_add_one x₀)] with x hx
    have hle := (ae_restrict_iff' measurableSet_Ioi).1 (hKle x (hac.trans hx.1))
    filter_upwards [ae_restrict_of_ae hle] with v hv
    by_cases hxv : x < v
    · rw [indicator_of_mem hxv]
      exact norm_kernel_smul_le_of_bound (hv hxv)
        (hM x ⟨hx.1.le, hx.2.le⟩)
    · rw [indicator_of_notMem hxv, norm_zero]
      exact mul_nonneg hM0 (norm_nonneg _)
  · have hcont := (ae_restrict_iff' measurableSet_Ioi).1 (hc x₀ hx₀)
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne μ x₀), ae_restrict_of_ae hcont] with v hv hKv
    rcases hv.lt_or_gt with hlt | hgt
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with x hx
      rw [indicator_of_notMem (notMem_Ioi.2 hx.le)]
    · refine (hKv hgt).congr ?_
      filter_upwards [gt_mem_nhds hgt] with x hx
      rw [indicator_of_mem (mem_Ioi.2 hx)]

end Integration

/-! ### Differentiation for kernels with zero left limit at the diagonal -/

/-- The triangular cutoff is continuous in the parameter away from its two edges
for almost every `v`. Neither edge contributes to the product measure. -/
private lemma aestronglyMeasurable_indicator_kernel_prod {E : Type*} [NormedAddCommGroup E]
    {a c y : ℝ} {G : ℝ → ℝ → E} (hc : a < c)
    (hm : ∀ s ∈ Ioi a, AEStronglyMeasurable (G s) (volume.restrict (Ioi s)))
    (hcont : ∀ᵐ v ∂volume.restrict (Ioi a), ContinuousOn (fun s ↦ G s v) (Ioo a v)) :
    AEStronglyMeasurable ({p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator fun p ↦ G p.1 p.2)
      ((volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c))) := by
  have hf : AEStronglyMeasurable (@Prod.fst ℝ ℝ)
      ((volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c))) :=
    measurable_fst.aestronglyMeasurable
  let H := {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator fun p ↦ G p.1 p.2
  refine hf.apply_of_forall_of_continuousAt (g := fun p s ↦ H (s, p.2)) ?_ ?_
  · intro s
    have hm' : AEStronglyMeasurable (fun v ↦ H (s, v)) volume := by
      by_cases hs : a < s
      · simp only [H, indicator_apply, mem_ofPred_eq, hs, true_and]
        exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 (hm s hs)
      · simp [H, hs, aestronglyMeasurable_const]
    exact hm'.restrict.comp_snd
  · have hne : ∀ᵐ p ∂(volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c)), p.2 ≠ p.1 :=
      (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_snd continuous_fst).measurableSet).2
        (ae_of_all _ fun s ↦ Measure.ae_ne _ s)
    have hv := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hc.le) hcont
    filter_upwards [hne, Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae hv] with p hp hs hG
    rcases hp.lt_or_gt with hlt | hgt
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with s h
      simp [H, h.not_gt]
    · have h := Ioo_mem_nhds (hc.trans hs.1) hgt
      refine (hG.continuousAt h).congr ?_
      filter_upwards [h] with s h'
      simp [H, h'.1, h'.2]

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E]
  {a : ℝ} {K : ℝ → ℝ → 𝕜} {Q : ℝ → ℝ} {F : ℝ → E}

variable {K₁ : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}

/-- For `a < c ≤ y`, the function `(s, v) ↦ K₁ s v • F v`, cut off to `a < s < v`, is integrable
on `(c, y] × (c, ∞)`. It is dominated by `M * ‖Q v * ‖F v‖‖`, with `M`
a bound for `P₁` on `[c, y]`. -/
private lemma integrable_indicator_kernel_smul_prod
    (hK₁ : ∀ᵐ v ∂volume.restrict (Ioi a), ContinuousOn (fun s ↦ K₁ s v • F v) (Ioo a v))
    (hP₁ : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P₁ z‖ ≤ M)
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    (hm : ∀ s ∈ Ioi a, AEStronglyMeasurable (fun v ↦ K₁ s v • F v) (volume.restrict (Ioi s)))
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x)) {c y : ℝ} (hc : a < c)
    (hcy : c ≤ y) :
    Integrable ({p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator fun p ↦ K₁ p.1 p.2 • F p.2)
      ((volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c))) := by
  obtain ⟨M, hM⟩ := hP₁ c y hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c ⟨le_rfl, hcy⟩)
  let G := {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator fun p ↦ K₁ p.1 p.2 • F p.2
  have hG : AEStronglyMeasurable G
      ((volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c))) :=
    aestronglyMeasurable_indicator_kernel_prod hc hm hK₁
  have hB := (hFint c hc).norm.const_mul M
  have hle : ∀ᵐ s ∂volume.restrict (Ioc c y), ∀ᵐ v ∂volume.restrict (Ioi c),
      ‖G (s, v)‖ ≤ M * ‖Q v * ‖F v‖‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := (ae_restrict_iff' measurableSet_Ioi).1 (hK₁le s (hc.trans hs.1))
    filter_upwards [ae_restrict_of_ae h] with v hv
    by_cases hp : (s, v) ∈ {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}
    · simp only [G, indicator_of_mem hp]
      exact norm_kernel_smul_le_of_bound (hv hp.2) (hM s ⟨hs.1.le, hs.2⟩)
    · simp only [G, indicator_of_notMem hp, norm_zero]
      exact mul_nonneg hM0 (norm_nonneg _)
  refine (integrable_prod_iff hG).2 ⟨?_, ?_⟩
  · filter_upwards [hle, hG.prodMk_left] with s hs hm using hB.mono' hm hs
  · refine Integrable.mono' (integrable_const (∫ v in Ioi c, M * ‖Q v * ‖F v‖‖))
      hG.norm.integral_prod_right' ?_
    filter_upwards [hle] with s hs
    exact norm_integral_le_of_norm_le hB (by simpa only [norm_norm] using hs)

variable [NormedSpace ℝ E] [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E]

/-- If `K s v` tends to zero as `s` approaches `v` from below, integrating `K₁ s v • F v` over
`c < s < min y v` gives `K y v • F v - K c v • F v` when `v > y` and `-K c v • F v` otherwise. -/
private lemma integral_Ioc_indicator_kernel_smul [CompleteSpace E]
    {c y v : ℝ} (hc : a < c) (hcy : c ≤ y) (hv : c < v)
    (hKdiag : Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hKderiv : ∀ x ∈ Ioo a v, HasDerivAt (fun s ↦ K s v) (K₁ x v) x)
    (hint : IntegrableOn (fun s ↦ {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator
      (fun p ↦ K₁ p.1 p.2 • F p.2) (s, v)) (Ioc c y)) :
    ∫ s in Ioc c y,
        {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator (fun p ↦ K₁ p.1 p.2 • F p.2) (s, v) =
      (Ioi y).indicator (fun v ↦ K y v • F v) v - K c v • F v := by
  rcases hcy.eq_or_lt with rfl | hcy
  · simp [hv]
  have hm : c < y ⊓ v := lt_min hcy hv
  have hmv : y ⊓ v ≤ v := inf_le_right
  -- Fubini supplies interval integrability even when the derivative has no diagonal limit.
  have hinterval : IntervalIntegrable (fun s ↦ K₁ s v • F v) volume c (y ⊓ v) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le]
    have hsub : Ioo c (y ⊓ v) ⊆ Ioc c y := fun _ hs ↦ ⟨hs.1, hs.2.le.trans inf_le_left⟩
    refine (hint.mono_set hsub).congr_fun ?_ measurableSet_Ioo
    intro s hs
    have hs' : (s, v) ∈ {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2} := ⟨hc.trans hs.1, hs.2.trans_le hmv⟩
    exact indicator_of_mem hs' (fun p ↦ K₁ p.1 p.2 • F p.2)
  have hlim : Tendsto (fun s ↦ K s v • F v) (𝓝[<] (y ⊓ v))
      (𝓝 ((Ioi y).indicator (fun v ↦ K y v • F v) v)) := by
    rcases le_or_gt v y with hvy | hyv
    · rw [inf_of_le_right hvy, indicator_of_notMem (not_lt.2 hvy)]
      simpa only [zero_smul] using hKdiag.smul (tendsto_const_nhds (x := F v))
    · rw [inf_of_le_left hyv.le, indicator_of_mem hyv]
      exact ((hKderiv y ⟨hc.trans hcy, hyv⟩).smul_const (F v)).continuousAt.continuousWithinAt
  calc _ = ∫ s in Ioc c y, (Iio v).indicator (fun s ↦ K₁ s v • F v) s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [indicator_apply, mem_ofPred_eq, mem_Iio, hc.trans hs.1, true_and]
    _ = _ := by
        rw [integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hm
          (fun s hs ↦ (hKderiv s ⟨hc.trans hs.1, hs.2.trans_le hmv⟩).smul_const (F v)) hinterval
          ((hKderiv c ⟨hc, hv⟩).smul_const (F v)).continuousAt.continuousWithinAt hlim

/-- With zero left limits at the diagonal and partial derivative `K₁` in the first variable,
the difference of `x ↦ ∫ v in Ioi x, K x v • F v` between `y` and `c` for `a < c ≤ y` is the
integral over `(c, y]` of `s ↦ ∫ v in Ioi s, K₁ s v • F v`. -/
private lemma integral_Ioc_integral_kernel_smul [CompleteSpace E]
    (hKint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ K x v • F v) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ∀ᵐ v ∂volume.restrict (Ioi a), ContinuousOn (fun s ↦ K₁ s v • F v) (Ioo a v))
    (hKderiv : ∀ᵐ v ∂volume.restrict (Ioi a),
      ∀ x ∈ Ioo a v, HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P₁ z‖ ≤ M)
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    (hm : ∀ s ∈ Ioi a, AEStronglyMeasurable (fun v ↦ K₁ s v • F v) (volume.restrict (Ioi s)))
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x)) {c y : ℝ} (hc : a < c)
    (hcy : c ≤ y) :
    ∫ s in Ioc c y, ∫ v in Ioi s, K₁ s v • F v =
      (∫ v in Ioi y, K y v • F v) - ∫ v in Ioi c, K c v • F v := by
  have hprod := integrable_indicator_kernel_smul_prod hK₁ hP₁ hK₁le hm hFint hc hcy
  -- write both sides as iterated integrals over `(c, y] × (c, ∞)` and swap the order
  calc ∫ s in Ioc c y, ∫ v in Ioi s, K₁ s v • F v
      = ∫ s in Ioc c y, ∫ v in Ioi c,
          {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator (fun p ↦ K₁ p.1 p.2 • F p.2) (s, v) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hcs : c < s := hs.1
        have hind (v : ℝ) : {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator
            (fun p ↦ K₁ p.1 p.2 • F p.2) (s, v) = (Ioi s).indicator (fun v ↦ K₁ s v • F v) v := by
          simp only [indicator_apply, mem_ofPred_eq, mem_Ioi, hc.trans hcs, true_and]
        simp only [hind]
        rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi hcs.le)]
    _ = ∫ v in Ioi c, ∫ s in Ioc c y,
          {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator (fun p ↦ K₁ p.1 p.2 • F p.2) (s, v) :=
        integral_integral_swap hprod
    _ = ∫ v in Ioi c, ((Ioi y).indicator (fun v ↦ K y v • F v) v - K c v • F v) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hprod.prod_left_ae,
          ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hc.le) (hKdiag.and hKderiv)]
          with v hv hint hKv
        exact integral_Ioc_indicator_kernel_smul hc hcy hv hKv.1 hKv.2 hint
    _ = _ := by
        rw [integral_sub (((hKint y (hc.trans_le hcy)).integrable_indicator
            measurableSet_Ioi).integrableOn) (hKint c hc),
          setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.2 hcy]

/-- For almost every `v > a`, suppose `x ↦ K x v` has derivative `K₁ x v` on `(a, v)`
and tends to zero as `x` approaches `v` from below, and `x ↦ K₁ x v • F v` is continuous on
`(a, v)`. Assume `‖K₁ x v‖ ≤ P₁ x * Q v` for each `x > a` and almost every `v > x`, where
`P₁` is bounded on compact intervals in `(a, ∞)`. If `K x • F` and `Q * ‖F‖` are integrable
on `Ioi x` for every `x > a`, then
`x ↦ ∫ v in Ioi x, K x v • F v` has derivative `∫ v in Ioi x, K₁ x v • F v` at every `x > a`.
No value of either kernel on the diagonal enters the formula. -/
theorem hasDerivAt_integral_kernel_smul
    (hKint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ K x v • F v) (Ioi x))
    (hKdiag : ∀ᵐ v ∂volume.restrict (Ioi a), Tendsto (fun s ↦ K s v) (𝓝[<] v) (𝓝 0))
    (hK₁ : ∀ᵐ v ∂volume.restrict (Ioi a), ContinuousOn (fun s ↦ K₁ s v • F v) (Ioo a v))
    (hKderiv : ∀ᵐ v ∂volume.restrict (Ioi a),
      ∀ x ∈ Ioo a v, HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ∀ c y, a < c → ∃ M, ∀ z ∈ Icc c y, ‖P₁ z‖ ≤ M)
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x)) {x : ℝ} (hx : a < x) :
    HasDerivAt (fun y ↦ ∫ v in Ioi y, K y v • F v) (∫ v in Ioi x, K₁ x v • F v) x := by
  by_cases hE : ¬ CompleteSpace E
  · simp only [integral_of_not_completeSpace hE]
    exact hasDerivAt_const _ _
  have : CompleteSpace E := not_not.mp hE
  obtain ⟨c, hac, hcx⟩ := exists_between hx
  have hm (s : ℝ) (hs : a < s) :
      AEStronglyMeasurable (fun v ↦ K₁ s v • F v) (volume.restrict (Ioi s)) := by
    refine aestronglyMeasurable_of_hasDerivAt_Ioi (f := fun t v ↦ K t v • F v)
      ((eventually_mem_set.mpr (Ioi_mem_nhds hs)).mono fun t ht ↦
        (hKint t ht).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hs.le) hKderiv] with v hv hd
    exact (hd s ⟨hs, hv⟩).smul_const (F v)
  have hH : ContinuousOn (fun s ↦ ∫ v in Ioi s, K₁ s v • F v) (Ioi a) := by
    refine continuousOn_integral_kernel_smul hm ?_ hK₁le hP₁ hFint
    intro s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_of_lt hs)) hK₁] with v hv hcont
    exact hcont.continuousAt (Ioo_mem_nhds hs hv)
  refine ((intervalIntegral.integral_hasDerivAt_right
    ((hH.mono ((Icc_subset_Ioi_iff hcx.le).2 hac)).intervalIntegrable_of_Icc hcx.le)
    (hH.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hH.continuousAt (Ioi_mem_nhds hx))).const_add
    (∫ v in Ioi c, K c v • F v)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hcx] with y (hy : c < y)
  rw [intervalIntegral.integral_of_le hy.le, integral_Ioc_integral_kernel_smul hKint hKdiag hK₁
    hKderiv hP₁ hK₁le hm hFint hac hy.le]
  abel

end TauCeti
