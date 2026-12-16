/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Normed.MulAction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Group.Bounded

/-!
# Improper integrals with a moving lower endpoint

`TauCeti.integrableOn_kernel_smul` gives integrability of a product `k v • F v` on any set under
an almost everywhere separable bound.
`TauCeti.integrableOn_kernel_smul_of_continuousOn` applies it to slices
of a continuous kernel on a ray.

For a kernel continuous on `a < x < v` with `‖K x v‖ ≤ P x * Q v` for each `x > a` and almost
every `v > x`, and `P` continuous on `(a, ∞)`,
`TauCeti.continuousOn_integral_kernel_smul` proves continuity of
`x ↦ ∫ v in Ioi x, K x v • F v ∂μ` by local domination when `μ` gives each point measure zero.
Assume `F` is almost everywhere strongly measurable on `(a, ∞)` and `Q * ‖F‖` is integrable on
each tail. The norm estimate `TauCeti.norm_integral_kernel_smul_le` only needs a bound on
the relevant slice and integrability of the weighted norm.

For Lebesgue measure, `TauCeti.hasDerivAt_integral_kernel_smul` differentiates this integral
when `K` extends continuously to the diagonal with value zero. Its first partial derivative
`K₁` must be continuous only on `a < x < v`, with `‖K₁ x v‖ ≤ P₁ x * Q v` almost everywhere
in `v > x` for each `x > a`. For this result
the continuous first weight is `P₁`. The bound on `K` and the conditions on `F` are unchanged.
The proof writes an increment as a double integral and exchanges the order of integration.
For incomplete target spaces both integrals vanish by Mathlib's convention for the Bochner
integral.
-/

public section

open Filter Set MeasureTheory Function
open scoped Topology

namespace TauCeti

section Integrability

variable {𝕜 E : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E]
  [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- A kernel slice times a vector-valued factor is integrable on any set when both are
almost everywhere strongly measurable, `‖k v‖ ≤ C * Q v` almost everywhere on the set, and
the weighted norm `Q v * ‖F v‖` is integrable there. -/
theorem integrableOn_kernel_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {k : α → 𝕜} {F : α → E} {C : ℝ} {Q : α → ℝ}
    (hk : AEStronglyMeasurable k (μ.restrict s)) (hk_le : ∀ᵐ v ∂μ.restrict s, ‖k v‖ ≤ C * Q v)
    (hF : AEStronglyMeasurable F (μ.restrict s))
    (hFint : IntegrableOn (fun v ↦ Q v * ‖F v‖) s μ) :
    IntegrableOn (fun v ↦ k v • F v) s μ := by
  refine Integrable.mono_eNorm (hFint.const_mul C) (hk.smul hF) ?_
  filter_upwards [hk_le] with v hv
  exact eNorm_le_iff_norm_le.mpr
    ((norm_smul_le_of_norm_le_mul hv _).trans (Real.le_norm_self _))

variable {ι : Type*} {a : ι} {K : ι → ι → 𝕜} {P Q : ι → ℝ} {F : ι → E}

/-- For a continuous kernel on `a < x < v` with an a.e. bound on its slice, the product
of that slice at `x` and an almost everywhere strongly measurable factor is integrable on
`Ioi x` whenever the weighted norm of the factor is integrable there. -/
theorem integrableOn_kernel_smul_of_continuousOn [LinearOrder ι] [TopologicalSpace ι]
    [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [SecondCountableTopologyEither ι 𝕜] {μ : Measure ι}
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
    {x : ι} (hx : a < x) {C : ℝ}
    (hKle : ∀ᵐ v ∂μ.restrict (Ioi x), ‖K x v‖ ≤ C * Q v)
    (hF : AEStronglyMeasurable F (μ.restrict (Ioi x)))
    (hFint : IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x) μ) :
    IntegrableOn (fun v ↦ K x v • F v) (Ioi x) μ :=
  integrableOn_kernel_smul
    ((hK.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hv ↦ ⟨hx, hv⟩).aestronglyMeasurable measurableSet_Ioi)
    hKle hF hFint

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

/-- Under an a.e. separable bound on a kernel slice, the norm of its integral against `F` is
bounded by the integral of the weighted norm of `F` times the constant in the bound. -/
theorem norm_integral_kernel_smul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {k : α → 𝕜} {F : α → E} {C : ℝ} {Q : α → ℝ}
    (hk_le : ∀ᵐ v ∂μ.restrict s, ‖k v‖ ≤ C * Q v)
    (hFint : IntegrableOn (fun v ↦ Q v * ‖F v‖) s μ) :
    ‖∫ v in s, k v • F v ∂μ‖ ≤ C * ∫ v in s, Q v * ‖F v‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hFint.const_mul C) ?_
  filter_upwards [hk_le] with v hv
  exact norm_smul_le_of_norm_le_mul hv _

/-- For measures vanishing on singletons, the tail integral of a continuous kernel against an almost
everywhere strongly measurable factor is continuous if each kernel slice has an a.e. bound
with continuous first weight and the second weight times the norm of the factor is integrable
on every tail. -/
theorem continuousOn_integral_kernel_smul {μ : Measure ℝ} [NullSingletonClass μ]
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 < p.2})
    (hKle : ∀ x, a < x → ∀ᵐ v ∂μ.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hP : ContinuousOn P (Ioi a))
    (hF : AEStronglyMeasurable F (μ.restrict (Ioi a)))
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x) μ) :
    ContinuousOn (fun x ↦ ∫ v in Ioi x, K x v • F v ∂μ) (Ioi a) := by
  intro x₀ (hx₀ : a < x₀)
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨c, hac, hcx, M, hM⟩ := hP.exists_bound_Icc_of_Ioi hx₀ (x₀ + 1)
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
    have hx' := hac.trans hx
    have hint := integrableOn_kernel_smul_of_continuousOn hK hx' (hKle x hx')
      (hF.mono_set (Ioi_subset_Ioi hx'.le)) (hFint x hx')
    exact (hint.integrable_indicator measurableSet_Ioi).aestronglyMeasurable.restrict
  · filter_upwards [Ioo_mem_nhds hcx (lt_add_one x₀)] with x hx
    have hle := (ae_restrict_iff' measurableSet_Ioi).1 (hKle x (hac.trans hx.1))
    filter_upwards [ae_restrict_of_ae hle] with v hv
    by_cases hxv : x < v
    · rw [indicator_of_mem hxv]
      exact norm_kernel_smul_le_of_bound (hv hxv)
        (hM x ⟨hx.1.le, hx.2.le⟩)
    · rw [indicator_of_notMem hxv, norm_zero]
      exact mul_nonneg hM0 (norm_nonneg _)
  · filter_upwards [ae_restrict_of_ae (Measure.ae_ne μ x₀)] with v hv
    rcases hv.lt_or_gt with hlt | hgt
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with x hx
      rw [indicator_of_notMem (notMem_Ioi.2 hx.le)]
    · have hmem : {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2} ∈ 𝓝 (x₀, v) :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_snd)).mem_nhds ⟨hx₀, hgt⟩
      have hKv : ContinuousAt (fun x ↦ K x v) x₀ :=
        (hK.continuousAt hmem).comp (f := fun x ↦ (x, v)) (by fun_prop)
      refine (hKv.fun_smul (continuousAt_const (y := F v))).congr ?_
      filter_upwards [gt_mem_nhds hgt] with x hx
      rw [indicator_of_mem (mem_Ioi.2 hx)]

end Integration

/-! ### Differentiation for kernels vanishing on the diagonal -/

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E]
  {a : ℝ} {K : ℝ → ℝ → 𝕜} {P Q : ℝ → ℝ} {F : ℝ → E}

variable {K₁ : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}

/-- For `a < c ≤ y`, the function `(s, v) ↦ K₁ s v • F v`, cut off to `a < s < v`, is integrable
on `(c, y] × (c, ∞)`. It is dominated by `M * ‖Q v * ‖F v‖‖`, with `M`
a bound for `P₁` on `[c, y]`. -/
private lemma integrable_indicator_kernel_smul_prod
    (hK₁ : ContinuousOn (uncurry K₁) {p | a < p.1 ∧ p.1 < p.2})
    (hP₁ : ContinuousOn P₁ (Ioi a))
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi a)))
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x)) {c y : ℝ} (hc : a < c)
    (hcy : c ≤ y) :
    Integrable ({p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator fun p ↦ K₁ p.1 p.2 • F p.2)
      ((volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c))) := by
  have hS : MeasurableSet {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hFm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.2)
      (((volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c))).restrict
        {p | a < p.1 ∧ p.1 < p.2}) :=
    (hF.mono_set (Ioi_subset_Ioi hc.le)).comp_snd.restrict
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hP₁.mono ((Icc_subset_Ioi_iff hcy).2 hc))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c ⟨le_rfl, hcy⟩)
  let G := {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator fun p ↦ K₁ p.1 p.2 • F p.2
  have hG : AEStronglyMeasurable G
      ((volume.restrict (Ioc c y)).prod (volume.restrict (Ioi c))) :=
    (aestronglyMeasurable_indicator_iff hS).2 ((hK₁.aestronglyMeasurable hS).smul hFm)
  have hB := (hFint c hc).norm.const_mul M
  have hle : ∀ᵐ s ∂volume.restrict (Ioc c y), ∀ᵐ v ∂volume.restrict (Ioi c),
      ‖G (s, v)‖ ≤ M * ‖Q v * ‖F v‖‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := (ae_restrict_iff' measurableSet_Ioi).1 (hK₁le s (hc.trans hs.1))
    filter_upwards [ae_restrict_of_ae h] with v hv
    by_cases hp : (s, v) ∈ {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}
    · rw [show G (s, v) = K₁ s v • F v from indicator_of_mem hp _]
      exact norm_kernel_smul_le_of_bound (hv hp.2) (hM s ⟨hs.1.le, hs.2⟩)
    · rw [show G (s, v) = 0 from indicator_of_notMem hp _, norm_zero]
      exact mul_nonneg hM0 (norm_nonneg _)
  refine (integrable_prod_iff hG).2 ⟨?_, ?_⟩
  · filter_upwards [hle, hG.prodMk_left] with s hs hm using hB.mono' hm hs
  · refine Integrable.mono' (integrable_const (∫ v in Ioi c, M * ‖Q v * ‖F v‖‖))
      hG.norm.integral_prod_right' ?_
    filter_upwards [hle] with s hs
    exact norm_integral_le_of_norm_le hB (by simpa only [norm_norm] using hs)

variable [NormedSpace ℝ E] [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E]

/-- Let `K` vanish on the diagonal, with partial derivative `K₁` in its first variable. For
`a < c ≤ y` and `v > c`, integrating `K₁ s v • F v` over `c < s < min y v` gives
`K y v • F v - K c v • F v` when `v > y`, and `-K c v • F v` when `v ≤ y`. -/
private lemma integral_Ioc_indicator_kernel_smul [CompleteSpace E]
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 ≤ p.2})
    (hKdiag : ∀ x ∈ Ioi a, K x x = 0)
    (hKderiv : ∀ x v, a < x → x < v → HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    {c y v : ℝ} (hc : a < c) (hcy : c ≤ y) (hv : c < v)
    (hint : IntegrableOn (fun s ↦ {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator
      (fun p ↦ K₁ p.1 p.2 • F p.2) (s, v)) (Ioc c y)) :
    ∫ s in Ioc c y,
        {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2}.indicator (fun p ↦ K₁ p.1 p.2 • F p.2) (s, v) =
      (Ioi y).indicator (fun v ↦ K y v • F v) v - K c v • F v := by
  have hm : c ≤ y ⊓ v := le_inf hcy hv.le
  have hmv : y ⊓ v ≤ v := inf_le_right
  have hmem (s : ℝ) (hs : s ∈ Icc c (y ⊓ v)) : (s, v) ∈ {p : ℝ × ℝ | a < p.1 ∧ p.1 ≤ p.2} :=
    ⟨hc.trans_le hs.1, hs.2.trans hmv⟩
  -- Fubini supplies interval integrability even when the derivative has no diagonal limit.
  have hinterval : IntervalIntegrable (fun s ↦ K₁ s v • F v) volume c (y ⊓ v) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hm]
    refine (hint.mono_set (show Ioo c (y ⊓ v) ⊆ Ioc c y from
      fun s hs ↦ ⟨hs.1, hs.2.le.trans inf_le_left⟩)).congr_fun ?_ measurableSet_Ioo
    intro s hs
    have hs' : (s, v) ∈ {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2} := ⟨hc.trans hs.1, hs.2.trans_le hmv⟩
    exact indicator_of_mem hs' (fun p ↦ K₁ p.1 p.2 • F p.2)
  have hFTC : ∫ s in c..y ⊓ v, K₁ s v • F v = K (y ⊓ v) v • F v - K c v • F v :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s ↦ K s v • F v) hm
      ((hK.comp ((continuous_id.prodMk continuous_const).continuousOn (s := Icc c (y ⊓ v)))
        hmem).smul continuousOn_const)
      (fun s hs ↦ (hKderiv s v (hc.trans hs.1) (hs.2.trans_le hmv)).smul_const (F v))
      hinterval
  calc _ = ∫ s in Ioc c y, (Iio v).indicator (fun s ↦ K₁ s v • F v) s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [indicator_apply, mem_ofPred_eq, mem_Iio, hc.trans hs.1, true_and]
    _ = K (y ⊓ v) v • F v - K c v • F v := by
        rw [integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm, hFTC]
    _ = _ := by
        rcases le_or_gt v y with hvy | hyv
        · rw [inf_of_le_right hvy, hKdiag v (hc.trans hv), zero_smul,
            indicator_of_notMem (not_lt.2 hvy)]
        · rw [inf_of_le_left hyv.le, indicator_of_mem hyv]

/-- Let `K` vanish on the diagonal, with partial derivative `K₁` in its first variable. For
`a < c ≤ y`, the difference of `x ↦ ∫ v in Ioi x, K x v • F v` between `y` and `c` is the integral
over `(c, y]` of `s ↦ ∫ v in Ioi s, K₁ s v • F v`. -/
private lemma integral_Ioc_integral_kernel_smul [CompleteSpace E]
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 ≤ p.2})
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hKdiag : ∀ x ∈ Ioi a, K x x = 0)
    (hK₁ : ContinuousOn (uncurry K₁) {p | a < p.1 ∧ p.1 < p.2})
    (hKderiv : ∀ x v, a < x → x < v → HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ContinuousOn P₁ (Ioi a))
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi a)))
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x)) {c y : ℝ} (hc : a < c)
    (hcy : c ≤ y) :
    ∫ s in Ioc c y, ∫ v in Ioi s, K₁ s v • F v =
      (∫ v in Ioi y, K y v • F v) - ∫ v in Ioi c, K c v • F v := by
  have hprod := integrable_indicator_kernel_smul_prod hK₁ hP₁ hK₁le hF hFint hc hcy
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
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hprod.prod_left_ae] with v hv hint
        exact integral_Ioc_indicator_kernel_smul hK hKdiag hKderiv hc hcy hv hint
    _ = _ := by
        have hint (x : ℝ) (hx : a < x) : IntegrableOn (fun v ↦ K x v • F v) (Ioi x) :=
          integrableOn_kernel_smul_of_continuousOn (hK.mono fun _ hp ↦ ⟨hp.1, hp.2.le⟩)
            hx (hKle x hx) (hF.mono_set (Ioi_subset_Ioi hx.le)) (hFint x hx)
        rw [integral_sub (((hint y (hc.trans_le hcy)).integrable_indicator
            measurableSet_Ioi).integrableOn) (hint c hc),
          setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.2 hcy]

/-- Let `K` be continuous on `a < x ≤ v` and vanish on the diagonal. On `a < x < v` suppose
its first partial derivative `K₁` is continuous and `P₁` is continuous on `Ioi a`. Assume
`‖K x v‖ ≤ P x * Q v` and `‖K₁ x v‖ ≤ P₁ x * Q v` for each `x > a` and almost every `v > x`.
If `F` is almost everywhere
strongly measurable on `Ioi a` with `Q * ‖F‖` integrable on `Ioi x` for each `x > a`, then
`x ↦ ∫ v in Ioi x, K x v • F v` has derivative `∫ v in Ioi x, K₁ x v • F v` at every `x > a`. -/
theorem hasDerivAt_integral_kernel_smul
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 ≤ p.2})
    (hKle : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K x v‖ ≤ P x * Q v)
    (hKdiag : ∀ x ∈ Ioi a, K x x = 0)
    (hK₁ : ContinuousOn (uncurry K₁) {p | a < p.1 ∧ p.1 < p.2})
    (hKderiv : ∀ x v, a < x → x < v → HasDerivAt (fun y ↦ K y v) (K₁ x v) x)
    (hP₁ : ContinuousOn P₁ (Ioi a))
    (hK₁le : ∀ x, a < x → ∀ᵐ v ∂volume.restrict (Ioi x), ‖K₁ x v‖ ≤ P₁ x * Q v)
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi a)))
    (hFint : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖F v‖) (Ioi x)) {x : ℝ} (hx : a < x) :
    HasDerivAt (fun y ↦ ∫ v in Ioi y, K y v • F v) (∫ v in Ioi x, K₁ x v • F v) x := by
  by_cases hE : ¬ CompleteSpace E
  · simp only [integral_of_not_completeSpace hE]
    exact hasDerivAt_const _ _
  have : CompleteSpace E := not_not.mp hE
  obtain ⟨c, hac, hcx⟩ := exists_between hx
  have hH : ContinuousOn (fun s ↦ ∫ v in Ioi s, K₁ s v • F v) (Ioi a) :=
    continuousOn_integral_kernel_smul hK₁ hK₁le hP₁ hF hFint
  refine ((intervalIntegral.integral_hasDerivAt_right
    ((hH.mono ((Icc_subset_Ioi_iff hcx.le).2 hac)).intervalIntegrable_of_Icc hcx.le)
    (hH.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hH.continuousAt (Ioi_mem_nhds hx))).const_add
    (∫ v in Ioi c, K c v • F v)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hcx] with y (hy : c < y)
  rw [intervalIntegral.integral_of_le hy.le, integral_Ioc_integral_kernel_smul hK hKle hKdiag hK₁
    hKderiv hP₁ hK₁le hF hFint hac hy.le]
  abel

end TauCeti
