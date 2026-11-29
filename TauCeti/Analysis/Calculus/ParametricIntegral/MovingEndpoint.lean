/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Parametric integrals with a moving lower endpoint and separable kernel bounds

For a kernel `K : ℝ → ℝ → 𝕜` bounded by a separable majorant `‖K x v‖ ≤ P x * Q v` on
`{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}` and an integrand `F : ℝ → E` such that `Q * ‖F‖` is integrable
on the right tails `I ∩ Ioi x` with respect to a measure `μ`, this file develops integrability,
norm bounds, continuity, and differentiation under the integral sign for the moving-endpoint tail
integral `x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ`.

Rewriting `(Ioi x).indicator (fun v ↦ K x v • F v)` over a fixed tail `I ∩ Ioi c` (`c ≤ x`)
reduces continuity to dominated convergence and differentiation to
`hasDerivAt_integral_of_dominated_loc_of_lip`, using a uniform local Lipschitz bound along the
moving cutoff `x` when `K x x = 0`.

## Main results

* `TauCeti.norm_kernel_smul_le`: pointwise separable bound `‖K x v • y‖ ≤ P x * (Q v * ‖y‖)`.
* `TauCeti.integrableOn_kernel_smul_inter_Ioi`: integrability of `v ↦ K x v • F v` on
  `I ∩ Ioi x` from a majorant `‖F v‖ ≤ B v` with `Q * B` integrable.
* `TauCeti.integrableOn_kernel_smul_inter_Ioi_of_continuousOn`: the same integrability criterion
  when `K` is continuous on `{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}` and `F` is continuous on `I`.
* `TauCeti.norm_integral_kernel_smul_inter_Ioi_le`: separable bound
  `‖∫ v in I ∩ Ioi x, K x v • F v ∂μ‖ ≤ P x * ∫ v in I ∩ Ioi x, Q v * ‖F v‖ ∂μ`.
* `TauCeti.continuousOn_integral_kernel_smul_inter_Ioi`: continuity of
  `x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ` on an order-connected set `I` for atomless `μ`.
* `TauCeti.lipschitzOnWith_indicator_kernel_smul`: local Lipschitz bound in `x` for the
  truncated integrand `(Ioi x).indicator (K x · • F ·) v`.
* `TauCeti.hasDerivAt_integral_kernel_smul_inter_Ioi`: differentiation of
  `x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ` on an open set `I` for atomless `μ` when `K x x = 0`
  and `∂K/∂x = K'` satisfies a separable bound.
-/

public section

open Filter Set MeasureTheory Function
open scoped Topology

namespace TauCeti

section IntegrabilityAndBound

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : Set ℝ} {μ : Measure ℝ} {K : ℝ → ℝ → 𝕜} {P Q : ℝ → ℝ}

omit [NormedSpace 𝕜 E] in
/-- Rewriting a moving tail integral over `I ∩ Ioi x` as an indicator integral over a fixed tail
`I ∩ Ioi c` (`c ≤ x`). -/
private lemma setIntegral_indicator_Ioi_of_le [NormedSpace ℝ E] (F : ℝ → E) {c x : ℝ}
    (hcx : c ≤ x) :
    ∫ v in I ∩ Ioi x, F v ∂μ = ∫ v in I ∩ Ioi c, (Ioi x).indicator F v ∂μ := by
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_Ioi_inter_Ioi_of_le hcx]

/-- The pointwise separable bound `‖K x v • y‖ ≤ P x * (Q v * ‖y‖)` for `v ∈ I` with
`x ≤ v`. -/
theorem norm_kernel_smul_le {x : ℝ} (hKle : ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    {v : ℝ} (hv : v ∈ I) (hxv : x ≤ v) (y : E) :
    ‖K x v • y‖ ≤ P x * (Q v * ‖y‖) := by
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hKle v hv hxv) (norm_nonneg _)

/-- If `K x` and `F` are almost everywhere strongly measurable on `I ∩ Ioi x`, `‖F v‖ ≤ B v` on
`I ∩ Ioi x` with `Q * B` integrable on `I ∩ Ioi x`, and `‖K x v‖ ≤ P x * Q v` for `v ∈ I` with
`x ≤ v`, then `v ↦ K x v • F v` is integrable on `I ∩ Ioi x`. -/
theorem integrableOn_kernel_smul_inter_Ioi (hI : MeasurableSet I) {x : ℝ}
    (hKle : ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hKx : AEStronglyMeasurable (K x) (μ.restrict (I ∩ Ioi x)))
    {F : ℝ → E} (hF : AEStronglyMeasurable F (μ.restrict (I ∩ Ioi x)))
    {B : ℝ → ℝ} (hFB : ∀ v ∈ I ∩ Ioi x, ‖F v‖ ≤ B v)
    (hBint : IntegrableOn (fun v ↦ Q v * B v) (I ∩ Ioi x) μ) :
    IntegrableOn (fun v ↦ K x v • F v) (I ∩ Ioi x) μ := by
  refine Integrable.mono' (hBint.const_mul (P x)) (hKx.smul hF) ?_
  filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
  refine (norm_kernel_smul_le hKle hv.1 hv.2.le _).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hFB v hv) ((norm_nonneg _).trans (hKle v hv.1 hv.2.le))

/-- Continuous-kernel specialization of `TauCeti.integrableOn_kernel_smul_inter_Ioi`: if `K` is
continuous on `{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}` with `‖K x v‖ ≤ P x * Q v`, `F` is continuous
on `I`, and `Q * ‖F‖` is integrable on `I ∩ Ioi x` (`x ∈ I`), then `v ↦ K x v • F v` is integrable
on `I ∩ Ioi x`. -/
theorem integrableOn_kernel_smul_inter_Ioi_of_continuousOn (hI : MeasurableSet I)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v) {F : ℝ → E}
    (hF : ContinuousOn F I) {x : ℝ} (hx : x ∈ I)
    (hFint : IntegrableOn (fun v ↦ Q v * ‖F v‖) (I ∩ Ioi x) μ) :
    IntegrableOn (fun v ↦ K x v • F v) (I ∩ Ioi x) μ :=
  integrableOn_kernel_smul_inter_Ioi hI (hKle x hx)
    (hK.aestronglyMeasurable_slice_inter_Ioi hI hx)
    ((hF.mono inter_subset_left).aestronglyMeasurable (hI.inter measurableSet_Ioi))
    (fun _ _ ↦ le_rfl) hFint

/-- Extending `v ↦ K x v • F v` by zero from `I ∩ Ioi x` to `I ∩ Ioi c` (`c ≤ x`) preserves
integrability. -/
private lemma integrableOn_indicator_kernel_smul_inter_Ioi (hI : MeasurableSet I) {x : ℝ}
    (hKle : ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hKx : AEStronglyMeasurable (K x) (μ.restrict (I ∩ Ioi x)))
    {F : ℝ → E} (hF : AEStronglyMeasurable F (μ.restrict (I ∩ Ioi x)))
    {c : ℝ} (hcx : c ≤ x) (hFint : IntegrableOn (fun v ↦ Q v * ‖F v‖) (I ∩ Ioi x) μ) :
    IntegrableOn ((Ioi x).indicator (fun v ↦ K x v • F v)) (I ∩ Ioi c) μ := by
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, inter_comm,
    Set.inter_Ioi_inter_Ioi_of_le hcx]
  exact integrableOn_kernel_smul_inter_Ioi hI hKle hKx hF (fun _ _ ↦ le_rfl) hFint

/-- The separable bound
`‖∫ v in I ∩ Ioi x, K x v • F v ∂μ‖ ≤ P x * ∫ v in I ∩ Ioi x, Q v * ‖F v‖ ∂μ` for the
moving-endpoint integral of a separably bounded kernel. -/
theorem norm_integral_kernel_smul_inter_Ioi_le [NormedSpace ℝ E] (hI : MeasurableSet I) {x : ℝ}
    (hKle : ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v) {F : ℝ → E}
    (hFint : IntegrableOn (fun v ↦ Q v * ‖F v‖) (I ∩ Ioi x) μ) :
    ‖∫ v in I ∩ Ioi x, K x v • F v ∂μ‖ ≤ P x * ∫ v in I ∩ Ioi x, Q v * ‖F v‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hFint.const_mul (P x)) ?_
  filter_upwards [ae_restrict_mem (hI.inter measurableSet_Ioi)] with v hv
  exact norm_kernel_smul_le hKle hv.1 hv.2.le _

/-- For `v < x₀`, the truncated integrand `x ↦ (Ioi x).indicator (K x · • F ·) v` vanishes near
`x₀`. -/
private lemma eventuallyEq_indicator_kernel_smul_zero_of_lt (K : ℝ → ℝ → 𝕜) (F : ℝ → E)
    {x₀ v : ℝ} (hv : v < x₀) :
    (fun x ↦ (Ioi x).indicator (fun u ↦ K x u • F u) v) =ᶠ[𝓝 x₀] 0 := by
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact indicator_of_notMem (notMem_Ioi.2 hx.le) _

/-- For `x₀ < v`, the truncated integrand `x ↦ (Ioi x).indicator (K x · • F ·) v` equals
`K x v • F v` near `x₀`. -/
private lemma eventuallyEq_indicator_kernel_smul_of_gt (K : ℝ → ℝ → 𝕜) (F : ℝ → E)
    {x₀ v : ℝ} (hv : x₀ < v) :
    (fun x ↦ (Ioi x).indicator (fun u ↦ K x u • F u) v) =ᶠ[𝓝 x₀] fun x ↦ K x v • F v := by
  filter_upwards [Iio_mem_nhds hv] with x hx
  exact indicator_of_mem (mem_Ioi.2 hx) _

end IntegrabilityAndBound

section Continuity

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] {I : Set ℝ} {μ : Measure ℝ} [NullSingletonClass μ] {K : ℝ → ℝ → 𝕜}
  {P Q : ℝ → ℝ}

/-- If `K` is continuous on `{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}` with `‖K x v‖ ≤ P x * Q v`,
`P` is continuous on `I`, `Q ≥ 0` on `I`, `F` is `AEStronglyMeasurable` on `I`, and `Q * ‖F‖` is
integrable on every right tail `I ∩ Ioi x` (`x ∈ I`), then `x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ`
is continuous on `I` when `μ` vanishes on singletons. -/
theorem continuousOn_integral_kernel_smul_inter_Ioi (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v) (hP : ContinuousOn P I)
    (hQ0 : ∀ v ∈ I, 0 ≤ Q v) {F : ℝ → E} (hF : AEStronglyMeasurable F (μ.restrict I))
    (hFint : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖F v‖) (I ∩ Ioi x) μ) :
    ContinuousOn (fun x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ) I := by
  intro x₀ hx₀
  obtain ⟨c, d, hcdI, _, hx₀cd, hcdN⟩ := hI.exists_Icc_mem_nhdsWithin hx₀ hx₀
  obtain ⟨hcx₀, hx₀d⟩ := hx₀cd
  have hcI : c ∈ I := hcdI ⟨le_rfl, hcx₀.trans hx₀d⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.mono hcdI)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ ⟨hcx₀, hx₀d⟩)
  have hSmeas : MeasurableSet (I ∩ Ioi c) := hI.measurableSet.inter measurableSet_Ioi
  have heq : (fun x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ) =ᶠ[𝓝[I] x₀]
      fun x ↦ ∫ v in I ∩ Ioi c, (Ioi x).indicator (fun v ↦ K x v • F v) v ∂μ := by
    filter_upwards [hcdN] with x hx
    exact setIntegral_indicator_Ioi_of_le (fun v ↦ K x v • F v) hx.1
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq ?_
  · refine continuousWithinAt_of_dominated (bound := fun v ↦ M * (Q v * ‖F v‖)) ?_ ?_
      ((hFint c hcI).const_mul M) ?_
    · filter_upwards [hcdN] with x hx
      have hxI : x ∈ I := hcdI hx
      exact (integrableOn_indicator_kernel_smul_inter_Ioi hI.measurableSet (hKle x hxI)
        (hK.aestronglyMeasurable_slice_inter_Ioi hI.measurableSet hxI)
        (hF.mono_set inter_subset_left) hx.1 (hFint x hxI)).aestronglyMeasurable
    · filter_upwards [hcdN] with x hx
      refine (ae_restrict_iff' hSmeas).2 (ae_of_all _ fun v hv ↦ ?_)
      have hQF : 0 ≤ Q v * ‖F v‖ := mul_nonneg (hQ0 v hv.1) (norm_nonneg _)
      by_cases hxv : x < v
      · rw [indicator_of_mem hxv, norm_smul]
        calc ‖K x v‖ * ‖F v‖ ≤ (P x * Q v) * ‖F v‖ :=
              mul_le_mul_of_nonneg_right (hKle x (hcdI hx) v hv.1 hxv.le) (norm_nonneg _)
          _ ≤ (M * Q v) * ‖F v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ((le_abs_self (P x)).trans (hM x hx)) (hQ0 v hv.1))
                (norm_nonneg _)
          _ = M * (Q v * ‖F v‖) := by ring
      · rw [indicator_of_notMem hxv, norm_zero]
        exact mul_nonneg hM0 hQF
    · filter_upwards [ae_restrict_mem hSmeas, ae_restrict_of_ae (Measure.ae_ne μ x₀)]
        with v hv hvne
      rcases hvne.lt_or_gt with hlt | hgt
      · have h0 := (eventuallyEq_indicator_kernel_smul_zero_of_lt K F hlt).filter_mono
          (nhdsWithin_le_nhds (s := I))
        exact continuousWithinAt_const.congr_of_eventuallyEq h0
          (indicator_of_notMem (notMem_Ioi.2 hlt.le) _)
      · have hKv : ContinuousWithinAt (fun x ↦ K x v) (I ∩ Iio v) x₀ :=
          ContinuousWithinAt.comp (g := uncurry K) (f := fun x ↦ (x, v))
            (hK (x₀, v) ⟨hx₀, hv.1, hgt.le⟩)
            (continuous_id.prodMk continuous_const).continuousWithinAt
            fun x hx ↦ ⟨hx.1, hv.1, hx.2.le⟩
        have hKvI : ContinuousWithinAt (fun x ↦ K x v) I x₀ :=
          hKv.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)))
        exact (hKvI.smul continuousWithinAt_const).congr_of_eventuallyEq
          ((eventuallyEq_indicator_kernel_smul_of_gt K F hgt).filter_mono nhdsWithin_le_nhds)
          (indicator_of_mem (mem_Ioi.2 hgt) _)
  · exact setIntegral_indicator_Ioi_of_le (fun v ↦ K x₀ v • F v) hcx₀

end Continuity

section Differentiability

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E]
  {I : Set ℝ} {μ : Measure ℝ} [NullSingletonClass μ] {K K' : ℝ → ℝ → 𝕜} {P P₁ Q : ℝ → ℝ}

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [NullSingletonClass μ] in
/-- Local Lipschitz bound in `x` for the truncated integrand `x ↦ (Ioi x).indicator (K x · • F ·) v`
on an interior interval `(c, d)` when `K v v = 0` and `‖∂K/∂x‖ ≤ M₁ * Q v`. -/
theorem lipschitzOnWith_indicator_kernel_smul
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hKdiag : ∀ x ∈ I, K x x = 0)
    (hKderiv : ∀ x ∈ I, ∀ v ∈ I, x < v → HasDerivAt (fun t ↦ K t v) (K' x v) x)
    {c d M₁ : ℝ} (hcdI : Icc c d ⊆ I) (hM₁0 : 0 ≤ M₁)
    (hK'le : ∀ t ∈ Icc c d, ∀ v ∈ I, t ≤ v → ‖K' t v‖ ≤ M₁ * Q v)
    {F : ℝ → E} {v : ℝ} (hv : v ∈ I) (hQv : 0 ≤ Q v) :
    LipschitzOnWith (Real.nnabs (M₁ * (Q v * ‖F v‖)))
      (fun x ↦ (Ioi x).indicator (fun u ↦ K x u • F u) v) (Ioo c d) := by
  have hL0 : 0 ≤ M₁ * (Q v * ‖F v‖) := mul_nonneg hM₁0 (mul_nonneg hQv (norm_nonneg _))
  rcases le_or_gt v c with hvc | hcv
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    rw [indicator_of_notMem (notMem_Ioi.2 (hvc.trans hx.1.le)),
      indicator_of_notMem (notMem_Ioi.2 (hvc.trans hy.1.le)), sub_self, norm_zero, Real.coe_nnabs,
      abs_of_nonneg hL0]
    exact mul_nonneg hL0 (norm_nonneg _)
  · have hKlip : LipschitzOnWith (Real.nnabs (M₁ * (Q v * ‖F v‖)))
        (fun t ↦ K t v • F v) (Icc c (min d v)) := by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro a ha b hb
      wlog hab : a ≤ b generalizing a b
      · rw [norm_sub_rev, norm_sub_rev a b]
        exact this hb ha (le_of_not_ge hab)
      have hmvt : ‖K b v - K a v‖ ≤ M₁ * Q v * (b - a) :=
        norm_image_sub_le_of_norm_deriv_right_le_segment
          (hK.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦
            ⟨hcdI ⟨ha.1.trans ht.1, ht.2.trans (hb.2.trans (min_le_left _ _))⟩, hv,
              ht.2.trans (hb.2.trans (min_le_right _ _))⟩)
          (fun t ht ↦ (hKderiv t (hcdI ⟨ha.1.trans ht.1,
            ht.2.le.trans (hb.2.trans (min_le_left _ _))⟩) v hv
            (ht.2.trans_le (hb.2.trans (min_le_right _ _)))).hasDerivWithinAt)
          (fun t ht ↦ hK'le t ⟨ha.1.trans ht.1,
            ht.2.le.trans (hb.2.trans (min_le_left _ _))⟩ v hv
            (ht.2.le.trans (hb.2.trans (min_le_right _ _))))
          b ⟨hab, le_rfl⟩
      rw [Real.coe_nnabs, abs_of_nonneg hL0, ← sub_smul, norm_smul, norm_sub_rev (K a v) (K b v),
        norm_sub_rev a b, Real.norm_of_nonneg (sub_nonneg.2 hab)]
      calc ‖K b v - K a v‖ * ‖F v‖ ≤ (M₁ * Q v * (b - a)) * ‖F v‖ :=
            mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)
        _ = M₁ * (Q v * ‖F v‖) * (b - a) := by ring
    have hcomp := hKlip.comp ((LipschitzWith.id.min_const v).lipschitzOnWith (s := Ioo c d))
      fun x hx ↦ ⟨le_min hx.1.le hcv.le, min_le_min hx.2.le le_rfl⟩
    rw [mul_one] at hcomp
    have hfg : ∀ x, (Ioi x).indicator (fun u ↦ K x u • F u) v = K (min x v) v • F v := fun x ↦ by
      rcases lt_or_ge x v with hxv | hvx
      · rw [indicator_of_mem (mem_Ioi.2 hxv), min_eq_left hxv.le]
      · rw [indicator_of_notMem (notMem_Ioi.2 hvx), min_eq_right hvx, hKdiag v hv, zero_smul]
    intro x hx y hy
    simpa only [hfg, Function.comp_apply, id_eq] using hcomp hx hy

/-- Differentiating `x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ` under the integral sign on an open
set `I` when `μ` vanishes on singletons, `K x x = 0`, and `∂K/∂x = K'` satisfies
`‖K' x v‖ ≤ P₁ x * Q v`. Slice measurability of `K' x₀` is derived from left difference quotients
at `x₀`. -/
theorem hasDerivAt_integral_kernel_smul_inter_Ioi (hIopen : IsOpen I)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hKdiag : ∀ x ∈ I, K x x = 0)
    (hKderiv : ∀ x ∈ I, ∀ v ∈ I, x < v → HasDerivAt (fun t ↦ K t v) (K' x v) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hP₁ : ContinuousOn P₁ I) (hQ0 : ∀ v ∈ I, 0 ≤ Q v)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hK'le : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖K' x v‖ ≤ P₁ x * Q v)
    {F : ℝ → E} (hF : AEStronglyMeasurable F (μ.restrict I))
    (hFint : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖F v‖) (I ∩ Ioi x) μ) :
    HasDerivAt (fun x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ)
      (∫ v in I ∩ Ioi x₀, K' x₀ v • F v ∂μ) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIopen x₀ hx₀
  have hcx₀ : x₀ - ε / 2 < x₀ := by linarith
  have hx₀d : x₀ < x₀ + ε / 2 := by linarith
  have hcdI : Icc (x₀ - ε / 2) (x₀ + ε / 2) ⊆ I := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hcI : x₀ - ε / 2 ∈ I := hcdI ⟨le_rfl, (hcx₀.trans hx₀d).le⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP₁.mono hcdI)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ x₀ ⟨hcx₀.le, hx₀d.le⟩)
  have hImeas : MeasurableSet I := hIopen.measurableSet
  have hSmeas : MeasurableSet (I ∩ Ioi (x₀ - ε / 2)) := hImeas.inter measurableSet_Ioi
  have hK'x : AEStronglyMeasurable (K' x₀) (μ.restrict (I ∩ Ioi x₀)) := by
    let δ : ℕ → ℝ := fun n ↦ -((ε / 2) / ((n : ℝ) + 2))
    have hδ_neg : ∀ n, δ n < 0 := fun n ↦ neg_neg_of_pos (by positivity)
    have hδ_lim : Tendsto δ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [neg_zero] using ((tendsto_const_nhds (x := ε / 2)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).neg)
        (Eventually.of_forall fun n ↦ (hδ_neg n).ne)
    have hquot_meas : ∀ n : ℕ,
        AEStronglyMeasurable (fun v ↦ (δ n)⁻¹ • (K (x₀ + δ n) v - K x₀ v))
          (μ.restrict (I ∩ Ioi x₀)) := fun n ↦ by
      have hle : (ε / 2) / ((n : ℝ) + 2) ≤ ε / 2 :=
        div_le_self (by positivity) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      have hxn : x₀ + δ n ∈ I := hcdI ⟨by dsimp [δ]; linarith, by linarith [hδ_neg n]⟩
      have hsub : I ∩ Ioi x₀ ⊆ I ∩ Ioi (x₀ + δ n) :=
        inter_subset_inter_right I (Ioi_subset_Ioi (by linarith [hδ_neg n]))
      have h1 : AEStronglyMeasurable (K (x₀ + δ n)) (μ.restrict (I ∩ Ioi x₀)) :=
        (hK.aestronglyMeasurable_slice_inter_Ioi hImeas hxn).mono_set hsub
      have h2 : AEStronglyMeasurable (K x₀) (μ.restrict (I ∩ Ioi x₀)) :=
        hK.aestronglyMeasurable_slice_inter_Ioi hImeas hx₀
      exact (h1.sub h2).const_smul (δ n)⁻¹
    refine aestronglyMeasurable_of_tendsto_ae atTop hquot_meas ?_
    filter_upwards [ae_restrict_mem (hImeas.inter measurableSet_Ioi)] with v hv
    exact (hKderiv x₀ hx₀ v hv.1 hv.2).tendsto_slope_zero.comp hδ_lim
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun v ↦ (Ioi x).indicator (fun u ↦ K x u • F u) v)
        (μ.restrict (I ∩ Ioi (x₀ - ε / 2))) := by
    filter_upwards [Ioo_mem_nhds hcx₀ hx₀d] with x hx
    have hxI : x ∈ I := hcdI ⟨hx.1.le, hx.2.le⟩
    exact (integrableOn_indicator_kernel_smul_inter_Ioi hImeas (hKle x hxI)
      (hK.aestronglyMeasurable_slice_inter_Ioi hImeas hxI)
      (hF.mono_set inter_subset_left) hx.1.le (hFint x hxI)).aestronglyMeasurable
  have hF_int : IntegrableOn (fun v ↦ (Ioi x₀).indicator (fun u ↦ K x₀ u • F u) v)
      (I ∩ Ioi (x₀ - ε / 2)) μ :=
    integrableOn_indicator_kernel_smul_inter_Ioi hImeas (hKle x₀ hx₀)
      (hK.aestronglyMeasurable_slice_inter_Ioi hImeas hx₀)
      (hF.mono_set inter_subset_left) hcx₀.le (hFint x₀ hx₀)
  have hF'_meas : AEStronglyMeasurable (fun v ↦ (Ioi x₀).indicator (fun u ↦ K' x₀ u • F u) v)
      (μ.restrict (I ∩ Ioi (x₀ - ε / 2))) :=
    (integrableOn_indicator_kernel_smul_inter_Ioi hImeas (hK'le x₀ hx₀) hK'x
      (hF.mono_set inter_subset_left) hcx₀.le (hFint x₀ hx₀)).aestronglyMeasurable
  have h_lip : ∀ᵐ v ∂μ.restrict (I ∩ Ioi (x₀ - ε / 2)),
      LipschitzOnWith (Real.nnabs (M₁ * (Q v * ‖F v‖)))
        (fun x ↦ (Ioi x).indicator (fun u ↦ K x u • F u) v) (Ioo (x₀ - ε / 2) (x₀ + ε / 2)) := by
    filter_upwards [ae_restrict_mem hSmeas] with v hv
    exact lipschitzOnWith_indicator_kernel_smul hK hKdiag hKderiv hcdI hM₁0
      (fun t ht u hu htu ↦ (hK'le t (hcdI ht) u hu htu).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM₁ t ht)) (hQ0 u hu)))
      hv.1 (hQ0 v hv.1)
  have h_deriv : ∀ᵐ v ∂μ.restrict (I ∩ Ioi (x₀ - ε / 2)),
      HasDerivAt (fun x ↦ (Ioi x).indicator (fun u ↦ K x u • F u) v)
        ((Ioi x₀).indicator (fun u ↦ K' x₀ u • F u) v) x₀ := by
    filter_upwards [ae_restrict_mem hSmeas, ae_restrict_of_ae (Measure.ae_ne μ x₀)] with v hv hvne
    rcases hvne.lt_or_gt with hlt | hgt
    · rw [indicator_of_notMem (notMem_Ioi.2 hlt.le)]
      exact (hasDerivAt_const x₀ (0 : E)).congr_of_eventuallyEq
        (eventuallyEq_indicator_kernel_smul_zero_of_lt K F hlt)
    · rw [indicator_of_mem hgt]
      exact ((hKderiv x₀ hx₀ v hv.1 hgt).smul_const (F v)).congr_of_eventuallyEq
        (eventuallyEq_indicator_kernel_smul_of_gt K F hgt)
  have hderiv_ind := hasDerivAt_integral_of_dominated_loc_of_lip
    (Ioo_mem_nhds hcx₀ hx₀d) hF_meas hF_int hF'_meas h_lip ((hFint _ hcI).const_mul M₁) h_deriv
  have hres : HasDerivAt (fun x ↦ ∫ v in I ∩ Ioi x, K x v • F v ∂μ)
      (∫ v in I ∩ Ioi (x₀ - ε / 2), (Ioi x₀).indicator (fun u ↦ K' x₀ u • F u) v ∂μ) x₀ :=
    hderiv_ind.2.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hcx₀ hx₀d] with x hx
      exact setIntegral_indicator_Ioi_of_le (I := I) (μ := μ) (fun v ↦ K x v • F v) hx.1.le)
  rwa [← setIntegral_indicator_Ioi_of_le (I := I) (μ := μ) (fun v ↦ K' x₀ v • F v) hcx₀.le] at hres

end Differentiability

end TauCeti
