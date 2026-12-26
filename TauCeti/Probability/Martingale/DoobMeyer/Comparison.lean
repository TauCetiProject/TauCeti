/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.Stieltjes.Doleans
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Stieltjes.Convex
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Probability.Process.Predictable.Basic

/-!
# The comparison principle for predictable increasing processes

Let `A` and `B` be processes with nondecreasing right-continuous paths and integrable increments,
such that `B - A` is predictable, for instance because `A` and `B` are. If
`E[1_F (A t - A s)] ≤ E[1_F (B t - B s)]` for all times `s ≤ t` and all events `F` known at time
`s`, then almost surely `A t - A s ≤ B t - B s` for all `s ≤ t`: the inequality between expected
increments holds path by path. The hypothesis says that the Doléans measures of `A` and `B` are
ordered on the predictable σ-algebra, or that `B - A` is a submartingale if it is integrable.

Typically `A` is the predictable quadratic variation of a square-integrable martingale `Y`, for
which `E[1_F (A t - A s)] = E[1_F ‖Y t - Y s‖²]`. A predictable increasing process `B` which
controls the squared increments of `Y` in expectation then controls the increments of its quadratic
variation path by path.

The time index is any linear order with a bottom element, a second-countable order topology and
compact closed intervals. It may have gaps, as `ℕ` does, and it may have a last element. The
filtration need not be right-continuous nor complete.

## Main results

* `MeasureTheory.ae_monotone_sub_of_trim_doleansMeasureOfMono_le`: if the Doléans measure of `A` is
  at most the one of `B` on the predictable σ-algebra, then `B - A` is almost surely nondecreasing.
  The converse holds as well (`MeasureTheory.ae_monotone_sub_iff_trim_doleansMeasureOfMono_le`).
* `MeasureTheory.Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub`: a predictable
  submartingale `B - A` is almost surely nondecreasing.
* `MeasureTheory.Martingale.ae_monotone_sub_of_setIntegral_norm_sub_sq_le`: if `Y` is a
  square-integrable martingale, `‖Y‖² - A` is a martingale and
  `E[1_F ‖Y t - Y s‖²] ≤ E[1_F (K t - K s)]` for all `s ≤ t` and `F` known at time `s`, then `K - A`
  is almost surely nondecreasing.

## Proof

Fix `a ≤ b` and let `N t = (A - B) t - (A - B) a`. Let `f ≥ 0` be a convex function of class `C¹`
which vanishes at `0`, is positive on `(0, ∞)` and has a bounded nonnegative derivative. By the
convexity inequality for Stieltjes measures
(`ConvexOn.sub_le_setIntegral_deriv_stieltjesMeasureOfMono`),

`f (N b) ≤ ∫_{(a, b]} f' (N s) dA(s) - ∫_{(a, b]} f' (N s) dB(s)`.

The process `f' (N)` is bounded, nonnegative and predictable on `(a, b]`, so the expectation of the
right side is nonpositive if the Doléans measures are ordered. Hence `f (N b) = 0` almost surely,
that is, `N b ≤ 0`. Right-continuity then gives the inequalities at all times simultaneously.

The usual proof writes `A` as the integral with respect to `B` of a predictable density with values
in `[0, 1]`. Here neither densities nor the uniqueness of the Doob–Meyer decomposition are used; the
latter is a consequence of the comparison principle, applied in both directions.

## Provenance

The proof for two fixed times is a one-sided version of the proof of the uniqueness of the
Doob–Meyer decomposition in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyerUniqueness.lean` by Rémy Degenne, declaration
`ae_eq_top_of_martingale_sub`. There the test function is even and bounded, and an exact increment
formula replaces the convexity inequality.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §13 and §18.
* J. Jacod, A. N. Shiryaev, *Limit theorems for stochastic processes*, Springer, 2003, Chapter I,
  §3.
-/

public section

open Filter ProbabilityTheory Set TauCeti
open scoped Topology

namespace MeasureTheory

/-- There is a nonnegative convex function of class `C¹` which is positive on `(0, ∞)`, vanishes at
`0` together with its derivative, and has its derivative in `[0, 1]`. -/
private lemma exists_convexOn_contDiff_deriv_mem_Icc :
    ∃ f : ℝ → ℝ, ConvexOn ℝ univ f ∧ ContDiff ℝ 1 f ∧ (∀ x, deriv f x ∈ Icc 0 1) ∧
      f 0 = 0 ∧ deriv f 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, 0 < x → 0 < f x := by
  let g (x : ℝ) : ℝ := min (max x 0) 1
  let f (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, g t
  have hg : Continuous g := by fun_prop
  have hg_mono : Monotone g := fun x y hxy ↦ by dsimp only [g]; gcongr
  have hderiv : deriv f = g := funext fun x ↦ hg.deriv_integral g 0 x
  have hdiff : Differentiable ℝ f := fun x ↦
    (hg.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt
  have hpos (x : ℝ) (hx : 0 < x) : 0 < f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
      (fun t ht ↦ lt_min (lt_max_of_lt_left ht.1) one_pos) hx
  refine ⟨f, Monotone.convexOn_univ_of_deriv hdiff (by rwa [hderiv]),
    contDiff_one_iff_deriv.2 ⟨hdiff, by rwa [hderiv]⟩, fun x ↦ ?_,
    intervalIntegral.integral_same, by simp [hderiv, g], fun x ↦ ?_, hpos⟩
  · rw [hderiv]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · rcases le_or_gt x 0 with hx | hx
    · refine (intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ ?_)).ge
      rw [uIoc_of_ge hx] at ht
      simp [g, ht.2]
    · exact (hpos x hx).le

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

/-- If `X` is predictable and `g` is continuous with `g 0 = 0`, then the process equal to
`g (X t - X a)` for `t ∈ (a, b]` and to `0` elsewhere is predictable. -/
private lemma isStronglyPredictable_indicator_Ioc_comp_sub {X : ι → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) {g : ℝ → ℝ} (hg : Continuous g) (hg_zero : g 0 = 0)
    (a b : ι) :
    IsStronglyPredictable 𝓕 fun t ω ↦ (Ioc a b).indicator (fun s ↦ g (X s ω - X a ω)) t := by
  borelize ι
  have h := ((hX.indicator (measurableSet_predictable_Ioc_prod a b .univ)).sub
    (isStronglyPredictable_indicator_Ioc_mul (hX.stronglyAdapted a) b)).continuous_comp hg
  convert h using 3 with t ω
  by_cases ht : t ∈ Ioc a b <;> simp [ht, hg_zero, Function.curry]

variable [SecondCountableTopology ι] [CompactIccSpace ι]

section Doleans

variable [MeasurableSpace ι] [BorelSpace ι] [SFinite P]

/-- The comparison principle for two fixed times `a ≤ b`. -/
private lemma ae_sub_le_sub_of_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P)
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod) {a b : ι} (hab : a ≤ b) :
    ∀ᵐ ω ∂P, B a ω - A a ω ≤ B b ω - A b ω := by
  have hA (t : ι) : Measurable (A t) := by
    simpa using (hB t).sub ((hBA_pred.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hA_meas := measurable_stieltjesMeasureOfMono hA hA_mono hA_rc
  have hB_meas := measurable_stieltjesMeasureOfMono hB hB_mono hB_rc
  obtain ⟨f, hf_conv, hf_C1, hf_deriv, hf_zero, hf_deriv_zero, hf_nonneg, hf_pos⟩ :=
    exists_convexOn_contDiff_deriv_mem_Icc
  -- on `(a, b]`, `N` is the increment of `A - B` from time `a` on, and `H` is `f' (N)`
  let N (t : ι) (ω : Ω) : ℝ := (A - B) t ω - (A - B) a ω
  let H (t : ι) (ω : Ω) : ℝ := (Ioc a b).indicator (fun s ↦ deriv f (N s ω)) t
  have hH : IsStronglyPredictable 𝓕 H := isStronglyPredictable_indicator_Ioc_comp_sub
    (by simpa only [Pi.sub_def, Pi.sub_apply, neg_sub] using hBA_pred.neg)
    hf_C1.continuous_deriv_one hf_deriv_zero a b
  have hH_nonneg : 0 ≤ H := fun t ω ↦ indicator_nonneg (fun _ _ ↦ (hf_deriv _).1) t
  have hH_int : Integrable (Function.uncurry H) (P.doleansMeasureOfMono B) := by
    have h_incr : Integrable (fun ω ↦ B b ω - B a ω) P :=
      ((hB_int b).sub (hB_int a)).congr (ae_of_all _ fun ω ↦ by simp)
    refine (Measure.integrableOn_doleansMeasureOfMono_Ioc_prod_univ hB hB_mono hB_rc h_incr
      (hH.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable (C := 1)
      (ae_of_all _ fun p ↦ ?_)).integrable_of_forall_notMem_eq_zero fun p hp ↦ ?_
    · rw [Function.uncurry_def, Real.norm_of_nonneg (hH_nonneg _ _)]
      exact indicator_apply_le' (fun _ ↦ (hf_deriv _).2) fun _ ↦ zero_le_one
    · have hp' : p.1 ∉ Ioc a b := fun hp₁ ↦ hp ⟨hp₁, mem_univ _⟩
      simp [Function.uncurry_def, H, hp']
  have hH_intA := Measure.integrable_doleansMeasureOfMono_of_trim_le 𝓕.predictable_le_prod h
    hH.stronglyMeasurable_uncurry hH_int
  have hIA := hH_intA.integral_doleansMeasureOfMono hA_meas
  have hIB := hH_int.integral_doleansMeasureOfMono hB_meas
  have hle := Measure.integral_integral_stieltjesMeasureOfMono_le_of_trim_le 𝓕.predictable_le_prod h
    hA_meas hB_meas hH.stronglyMeasurable_uncurry hH_nonneg hH_int
  -- the pathwise inequality, whose right side has a nonpositive expectation
  have hpath (ω : Ω) : f (N b ω) ≤ (∫ t, H t ω ∂stieltjesMeasureOfMono (A · ω))
      - ∫ t, H t ω ∂stieltjesMeasureOfMono (B · ω) := by
    have hconv := hf_conv.sub_le_setIntegral_deriv_stieltjesMeasureOfMono hf_C1 (hA_mono ω)
      (hA_rc ω) (b := fun t ↦ B t ω - (B a ω - A a ω))
      (fun _ _ hst ↦ sub_le_sub_right (hB_mono ω hst) _) ((hB_rc ω).sub .const) hab
    have hN (t : ι) : A t ω - (B t ω - (B a ω - A a ω)) = N t ω := by
      simp only [N, Pi.sub_apply]
      ring
    have hN_zero : N a ω = 0 := sub_self _
    simpa only [hN, hN_zero, hf_zero, sub_zero, stieltjesMeasureOfMono_sub_const, H,
      integral_indicator measurableSet_Ioc] using hconv
  have hzero := (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hf_nonneg _).trans (hpath ω))
    (hIA.sub hIB)).1 <| le_antisymm ((integral_sub hIA hIB).trans_le (sub_nonpos.2 hle)) <|
      integral_nonneg fun ω ↦ (hf_nonneg _).trans (hpath ω)
  filter_upwards [hzero] with ω hω
  have hN : N b ω ≤ 0 := not_lt.1 fun hpos ↦ ((hf_pos _ hpos).trans_le (hpath ω)).ne' hω
  simp only [N, Pi.sub_apply] at hN
  linarith

/-- **Comparison principle for predictable increasing processes.** Let `A` and `B` have
nondecreasing right-continuous paths, where the increments `B t - B ⊥` are integrable, and suppose
that `B - A` is predictable. If the Doléans measure of `A` is at most the one of `B` on the
predictable σ-algebra, then almost surely the path of `B - A` is nondecreasing. -/
theorem ae_monotone_sub_of_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P)
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω :=
  Probability.ae_monotone_of_ae_le_of_isRightContinuous
    (fun _ _ hst ↦ ae_sub_le_sub_of_trim_doleansMeasureOfMono_le hBA_pred hA_mono hA_rc hB hB_mono
      hB_rc hB_int h hst)
    (ae_of_all _ fun ω ↦ (hB_rc ω).sub (hA_rc ω))

/-- Let `A` and `B` have nondecreasing right-continuous paths, where the increments `B t - B ⊥` are
integrable, and suppose that `B - A` is predictable. Then `B - A` is almost surely nondecreasing if
and only if the Doléans measure of `A` is at most the one of `B` on the predictable σ-algebra. -/
theorem ae_monotone_sub_iff_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P) :
    (∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω) ↔
      (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod := by
  have hA (t : ι) : Measurable (A t) := by
    simpa using (hB t).sub ((hBA_pred.stronglyAdapted t).mono (𝓕.le t)).measurable
  exact ⟨fun h ↦ trim_mono _ (Measure.doleansMeasureOfMono_le_of_ae_monotone_sub hA hA_mono
      hA_rc hB hB_mono hB_rc h),
    ae_monotone_sub_of_trim_doleansMeasureOfMono_le hBA_pred hA_mono hA_rc hB hB_mono hB_rc hB_int⟩

end Doleans

/-- A predictable submartingale `B - A`, where `A` and `B` have nondecreasing right-continuous paths
and the increments `B t - B ⊥` are integrable, is almost surely nondecreasing. -/
theorem Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hBA : Submartingale (B - A) 𝓕 P) (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  borelize ι
  exact ae_monotone_sub_of_trim_doleansMeasureOfMono_le hBA_pred hA_mono hA_rc hB hB_mono hB_rc
    hB_int (hBA.trim_doleansMeasureOfMono_le hA_mono hA_rc hB hB_mono hB_rc hB_int)

/-- **Comparison principle for square-integrable martingales.** Let `Y` be a square-integrable
martingale with values in a Hilbert space, and `A` a process with nondecreasing right-continuous
paths such that `‖Y‖² - A` is a martingale. Let `K` have nondecreasing right-continuous paths and
integrable increments `K t - K ⊥`, and suppose that `K - A` is predictable. If
`E[1_F ‖Y t - Y s‖²] ≤ E[1_F (K t - K s)]` for all times `s ≤ t` and all events `F` known at time
`s`, then `K - A` is almost surely nondecreasing. -/
theorem Martingale.ae_monotone_sub_of_setIntegral_norm_sub_sq_le [SigmaFiniteFiltration P 𝓕]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : ι → Ω → E} {K : ι → Ω → ℝ} (hY : Martingale Y 𝓕 P) (hY_sq : ∀ t, MemLp (Y t) 2 P)
    (hYA : Martingale (fun t ω ↦ ‖Y t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hKA_pred : IsStronglyPredictable 𝓕 (K - A)) (hK_mono : ∀ ω, Monotone (K · ω))
    (hK_rc : ∀ ω, IsRightContinuous (K · ω))
    (hK_int : ∀ t, Integrable (fun ω ↦ K t ω - K ⊥ ω) P)
    (h : ∀ ⦃s t : ι⦄, s ≤ t → ∀ ⦃F : Set Ω⦄, MeasurableSet[𝓕 s] F →
      ∫ ω in F, ‖Y t ω - Y s ω‖ ^ 2 ∂P ≤ ∫ ω in F, (K t ω - K s ω) ∂P) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ K t ω - A t ω := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  borelize ι
  have hY_int (t : ι) : Integrable (fun ω ↦ ‖Y t ω‖ ^ 2) P := (hY_sq t).norm.integrable_sq
  have hA_int (t : ι) : Integrable (A t) P :=
    ((hY_int t).sub (hYA.integrable t)).congr (ae_of_all _ fun ω ↦ by simp)
  have hA (t : ι) : Measurable (A t) := by
    have h_eq : A t = fun ω ↦ ‖Y t ω‖ ^ 2 - (‖Y t ω‖ ^ 2 - A t ω) := by ext ω; simp
    rw [h_eq]
    exact (((hY.stronglyAdapted t).mono (𝓕.le t)).norm.measurable.pow_const 2).sub
      ((hYA.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hK (t : ι) : Measurable (K t) := by
    simpa using ((hKA_pred.stronglyAdapted t).mono (𝓕.le t)).measurable.add (hA t)
  refine ae_monotone_sub_of_trim_doleansMeasureOfMono_le hKA_pred hA_mono hA_rc hK hK_mono hK_rc
    hK_int <| (Measure.trim_doleansMeasureOfMono_le_iff_setIntegral_le hA hA_mono hA_rc
      (fun t ↦ (hA_int t).sub (hA_int ⊥)) hK hK_mono hK_rc hK_int).2 fun s t hst F hF ↦ ?_
  refine Eq.trans_le ?_ (h hst hF)
  -- the increments of `A` and of `‖Y‖²` have the same conditional expectations
  rw [hY.setIntegral_norm_sub_sq hst (hY_sq t) hF,
    integral_sub (hA_int t).integrableOn (hA_int s).integrableOn,
    integral_sub (hY_int t).integrableOn (hY_int s).integrableOn]
  have hM := hYA.setIntegral_eq hst hF
  rw [integral_sub (hY_int t).integrableOn (hA_int t).integrableOn,
    integral_sub (hY_int s).integrableOn (hA_int s).integrableOn] at hM
  linarith

end MeasureTheory
