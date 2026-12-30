/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Doleans
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.Stieltjes.Convex
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Process.MonotoneAE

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
compact closed intervals. It may have gaps, as `ℕ` does, and it may have a last element. The measure
is assumed s-finite in the results on Doléans measures, and the filtration σ-finite in the
submartingale and martingale forms. The filtration need not be right-continuous nor complete.

## Main results

* `MeasureTheory.IsStronglyPredictable.ae_monotone_sub_of_trim_doleansMeasureOfMono_le`: if the
  Doléans measure of `A` is at most the one of `B` on the predictable σ-algebra, then `B - A` is
  almost surely nondecreasing. The converse holds as well
  (`MeasureTheory.IsStronglyPredictable.ae_monotone_sub_iff_trim_doleansMeasureOfMono_le`).
* `MeasureTheory.Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub`: a predictable
  submartingale `B - A` is almost surely nondecreasing.
* `MeasureTheory.Martingale.ae_monotone_sub_of_setIntegral_norm_sub_sq_le`: let `Y` be a
  square-integrable martingale such that `‖Y‖² - A` is a martingale, where `A` and `K` have
  nondecreasing right-continuous paths, `K` has integrable increments and `K - A` is predictable. If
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

If `A` and `B` are both predictable, the usual proof writes `A - A ⊥` as the integral with respect
to `B` of a predictable density with values in `[0, 1]`. Here only `B - A` needs to be predictable,
and neither densities nor the uniqueness of the Doob–Meyer decomposition are used; the latter is a
consequence of the comparison principle, applied in both directions.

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

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

variable [SecondCountableTopology ι] [CompactIccSpace ι]

section Doleans

variable [MeasurableSpace ι] [BorelSpace ι] [SFinite P]

/-- The comparison principle for two fixed times `a ≤ b`. -/
private lemma IsStronglyPredictable.ae_sub_le_sub_of_trim_doleansMeasureOfMono_le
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
  have hH : IsStronglyPredictable 𝓕 H := IsStronglyPredictable.indicator_Ioc_comp_sub
    (by simpa only [Pi.sub_def, Pi.sub_apply, neg_sub] using hBA_pred.neg)
    hf_C1.continuous_deriv_one hf_deriv_zero a b
  have hH_nonneg : 0 ≤ H := fun t ω ↦ indicator_nonneg (fun _ _ ↦ (hf_deriv _).1) t
  have hH_int : Integrable (Function.uncurry H) (P.doleansMeasureOfMono B) := by
    have h_incr : Integrable (fun ω ↦ B b ω - B a ω) P :=
      (hB_int b).sub_of_integrable_sub_right (hB_int a)
    refine (Measure.integrableOn_doleansMeasureOfMono_Ioc_prod_univ hB hB_mono hB_rc h_incr
      (hH.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable (C := 1)
      (ae_of_all _ fun p ↦ ?_)).integrable_of_forall_notMem_eq_zero fun p hp ↦ ?_
    · rw [Function.uncurry_def, Real.norm_of_nonneg (hH_nonneg _ _)]
      exact indicator_apply_le' (fun _ ↦ (hf_deriv _).2) fun _ ↦ zero_le_one
    · have hp' : p.1 ∉ Ioc a b := fun hp₁ ↦ hp ⟨hp₁, mem_univ _⟩
      simp [Function.uncurry_def, H, hp']
  have hH_intA := hH_int.of_trim_le_trim hH.stronglyMeasurable_uncurry 𝓕.predictable_le_prod h
  have hIA := hH_intA.integral_doleansMeasureOfMono hA_meas
  have hIB := hH_int.integral_doleansMeasureOfMono hB_meas
  have hle := Measure.integral_integral_stieltjesMeasureOfMono_le_of_trim_le 𝓕.predictable_le_prod h
    hA_meas hB_meas hH.stronglyMeasurable_uncurry (ae_of_all _ fun p ↦ hH_nonneg p.1 p.2) hH_int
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
theorem IsStronglyPredictable.ae_monotone_sub_of_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P)
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω :=
  Probability.ae_monotone_of_ae_le_of_isRightContinuous
    (fun _ _ hst ↦ hBA_pred.ae_sub_le_sub_of_trim_doleansMeasureOfMono_le hA_mono hA_rc hB hB_mono
      hB_rc hB_int h hst)
    (ae_of_all _ fun ω ↦ (hB_rc ω).sub (hA_rc ω))

/-- Let `A` and `B` have nondecreasing right-continuous paths, where the increments `B t - B ⊥` are
integrable, and suppose that `B - A` is predictable. Then `B - A` is almost surely nondecreasing if
and only if the Doléans measure of `A` is at most the one of `B` on the predictable σ-algebra. -/
theorem IsStronglyPredictable.ae_monotone_sub_iff_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P) :
    (∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω) ↔
      (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod :=
  ⟨fun h ↦ trim_mono _ (Measure.doleansMeasureOfMono_le_of_ae_monotone_sub hA_mono hA_rc hB hB_mono
      hB_rc h),
    hBA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA_mono hA_rc hB hB_mono hB_rc hB_int⟩

end Doleans

/-- A predictable submartingale `B - A` for a σ-finite filtration, where `A` and `B` have
nondecreasing right-continuous paths, `B` is measurable at each time and the increments `B t - B ⊥`
are integrable, is almost surely nondecreasing. -/
theorem Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hBA : Submartingale (B - A) 𝓕 P) (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  borelize ι
  exact hBA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA_mono hA_rc hB hB_mono hB_rc
    hB_int (hBA.trim_doleansMeasureOfMono_le hA_mono hA_rc hB hB_mono hB_rc hB_int)

/-- **Comparison principle for square-integrable martingales.** Let `Y` be a square-integrable
martingale with values in a Hilbert space, for a σ-finite filtration, and `A` a process with
nondecreasing right-continuous paths such that `‖Y‖² - A` is a martingale. Let `K` have
nondecreasing right-continuous paths and integrable increments `K t - K ⊥`, and suppose that `K - A`
is predictable. If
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
  have hA_int (t : ι) : Integrable (fun ω ↦ A t ω - A ⊥ ω) P :=
    ((hY_sq t).norm.integrable_sq.sub (hY_sq ⊥).norm.integrable_sq).sub_of_integrable_sub
      (hYA.integrable ⊥) (hYA.integrable t)
  have hA (t : ι) : Measurable (A t) := (hYA.stronglyMeasurable_of_sub
    (fun t ↦ ((hY.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hK (t : ι) : Measurable (K t) := by
    simpa using ((hKA_pred.stronglyAdapted t).mono (𝓕.le t)).measurable.add (hA t)
  refine hKA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA_mono hA_rc hK hK_mono hK_rc
    hK_int <| (Measure.trim_doleansMeasureOfMono_le_iff_setIntegral_le hA hA_mono hA_rc hA_int hK
      hK_mono hK_rc hK_int).2 fun s t hst F hF ↦ ?_
  exact (hY.setIntegral_sub_eq_setIntegral_norm_sub_sq hYA hst (hY_sq t) hF).trans_le (h hst hF)

end MeasureTheory
