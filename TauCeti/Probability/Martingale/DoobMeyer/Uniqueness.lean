/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.Stieltjes.Convex
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Uniqueness of the Doob–Meyer decomposition

A submartingale has at most one decomposition `M + A` into a martingale `M` and a predictable
process `A` with nondecreasing right-continuous paths and a given initial value. This is what makes
the compensator of a submartingale, for instance the predictable quadratic variation of a
square-integrable martingale, a well-defined process.

The uniqueness follows from a statement about martingales: if a martingale `N` is predictable and is
the difference `A - B` of two processes with nondecreasing right-continuous paths, then `N` is
constant in time. No usual conditions are needed on the filtration, and the time index is any linear
order with a bottom element, a second-countable order topology and compact closed intervals. It may
have gaps, as `ℕ` does, and it may have a last element.

## Main results

* `MeasureTheory.Martingale.indist_const_of_isStronglyPredictable_sub`: a predictable martingale
  `A - B`, where `A` and `B` have nondecreasing right-continuous paths, is indistinguishable from
  its initial value.
* `MeasureTheory.Martingale.indist_of_isStronglyPredictable_sub`: if moreover `A` and `B` have
  almost surely the same initial value, then they are indistinguishable.
* `MeasureTheory.doob_meyer_unique`, `MeasureTheory.doob_meyer_unique_of_integrable`: uniqueness of
  the Doob–Meyer decomposition.

## Proof

Suppose that `N = A - B` starts at `0`, and let `f x = √(1 + x ^ 2)`. This function is convex, and
its derivative `f'` is continuous and bounded by `1`. By the convexity inequality for Stieltjes
measures (`ConvexOn.sub_le_setIntegral_deriv_stieltjesMeasureOfMono`), for every time `b`,

`f (N b) - 1 ≤ ∫_{(⊥, b]} f' (N s) dA(s) - ∫_{(⊥, b]} f' (N s) dB(s)`.

The process `f' (N)` is bounded and predictable. Since `A - B` is a martingale, the two integrals
have the same expectation: this is the martingale property for the processes `1_{(s, t] × F}` with
`F ∈ 𝓕_s`, and these generate the predictable σ-algebra. So `E[f (N b)] ≤ 1`. As `f ≥ 1`, with
equality only at `0`, this gives `N b = 0` almost surely. Right-continuity then gives the equality
at all times simultaneously.

The usual proofs identify the jumps of `N` at predictable times, or use an exact change of variables
formula, which involves the left limits of `N`. Here convexity makes the present value of `N`
sufficient, so neither predictable times nor left limits appear.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:

* file `BrownianMotion/StochasticIntegral/DoobMeyerUniqueness.lean` by Rémy Degenne, declarations
  `ae_eq_top_of_martingale_sub`, `indistinguishable_of_martingale_sub`, `doob_meyer_unique` and
  `doob_meyer_unique_of_integrable`. The bounded test function `x ^ 2 / (1 + x ^ 2)` and the exact
  increment formula of that file are replaced here by a convex function and an inequality;
* file `BrownianMotion/StochasticIntegral/DoleansMeasureOfMono.lean` by Rémy Degenne, declarations
  `doleansMeasureOfMono_trim_eq_of_martingale` and
  `integral_integral_stieltjesMeasureOfMono_eq_of_martingale`, for the comparison of the expected
  integrals of predictable processes.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapters VI and VII.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, Section 1.4.
* M. Métivier, *Semimartingales*, de Gruyter, 1982, Section 13.
-/

public section

open Filter ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

/-! ### Expected integrals of predictable processes up to a fixed time -/

section Kernel

variable [MeasurableSpace ι] [BorelSpace ι]

/-- The Stieltjes measures of the paths of a process, restricted to `(⊥, b]`, as a kernel. -/
private lemma exists_kernel_stieltjesMeasureOfMono (hA : ∀ t, Measurable (A t))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (b : ι) :
    ∃ κ : Kernel Ω ι, IsSFiniteKernel κ ∧
      ∀ ω, κ ω = (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ b) := by
  have hfin (ω : Ω) :
      IsFiniteMeasure ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ b)) :=
    isFiniteMeasure_restrict.2 (by simp [(hA_mono ω).stieltjesMeasureOfMono_Ioc (hA_rc ω)])
  have hIoc (s t : ι) : Measurable fun ω ↦
      (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ b) (Ioc s t) := by
    simp_rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc,
      fun ω ↦ (hA_mono ω).stieltjesMeasureOfMono_Ioc (hA_rc ω)]
    exact ((hA _).sub (hA _)).ennreal_ofReal
  have hmeas : Measurable fun ω ↦ (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ b) := by
    refine .measure_of_isPiSystem ((BorelSpace.measurable_eq).trans (borel_eq_generateFrom_Ioc ι))
      (isPiSystem_Ioc id id) ?_ ?_
    · rintro _ ⟨s, t, -, rfl⟩
      exact hIoc s t
    · simpa [Measure.restrict_apply measurableSet_Ioc] using hIoc ⊥ b
  let κ : Kernel Ω ι := ⟨_, hmeas⟩
  have : ∀ ω, IsFiniteMeasure (κ ω) := hfin
  exact ⟨κ, κ.isSFiniteKernel_of_isFiniteMeasure, fun _ ↦ rfl⟩

omit [OrderBot ι] in
/-- If `A - B` is a martingale, then the expected masses which `dA` and `dB` give to `(s, b]` agree
on the events known at time `s`. -/
private lemma Martingale.setLIntegral_stieltjesMeasureOfMono_Ioc_eq [SigmaFiniteFiltration P 𝓕]
    (hAB : Martingale (A - B) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (A t) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (B t) P) (s b : ι) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    ∫⁻ ω in F, stieltjesMeasureOfMono (A · ω) (Ioc s b) ∂P
      = ∫⁻ ω in F, stieltjesMeasureOfMono (B · ω) (Ioc s b) ∂P := by
  rcases le_or_gt b s with hbs | hsb
  · simp [Ioc_eq_empty_of_le hbs]
  have key {X : ι → Ω → ℝ} (hX_mono : ∀ ω, Monotone (X · ω))
      (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX_int : ∀ t, Integrable (X t) P) :
      ∫⁻ ω in F, stieltjesMeasureOfMono (X · ω) (Ioc s b) ∂P
        = ENNReal.ofReal (∫ ω in F, X b ω ∂P - ∫ ω in F, X s ω ∂P) := by
    simp_rw [fun ω ↦ (hX_mono ω).stieltjesMeasureOfMono_Ioc (hX_rc ω)]
    rw [← integral_sub (hX_int b).integrableOn (hX_int s).integrableOn]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((hX_int b).integrableOn.sub (hX_int s).integrableOn)
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (hX_mono ω hsb.le))).symm
  have hmart := hAB.setIntegral_eq hsb.le hF
  simp only [Pi.sub_apply] at hmart
  rw [integral_sub (hA_int s).integrableOn (hB_int s).integrableOn,
    integral_sub (hA_int b).integrableOn (hB_int b).integrableOn] at hmart
  rw [key hA_mono hA_rc hA_int, key hB_mono hB_rc hB_int]
  congr 1
  linarith

omit [CompactIccSpace ι] in
/-- The masses which the measure `C ↦ E[∫_{(⊥, b]} 1_C(t, ω) dX_t(ω)]` gives to the generators of
the predictable σ-algebra and to the whole space. -/
private lemma map_swap_compProd_apply [SFinite P] (ξ : Kernel Ω ι) [IsSFiniteKernel ξ]
    {X : ι → Ω → ℝ} {b : ι}
    (hξ : ∀ ω, ξ ω = (stieltjesMeasureOfMono (X · ω)).restrict (Ioc ⊥ b)) :
    (∀ F, MeasurableSet F → ((P ⊗ₘ ξ).map Prod.swap) ({⊥} ×ˢ F) = 0) ∧
    (∀ s F, MeasurableSet F → ((P ⊗ₘ ξ).map Prod.swap) (Ioi s ×ˢ F)
      = ∫⁻ ω in F, stieltjesMeasureOfMono (X · ω) (Ioc s b) ∂P) ∧
    ((P ⊗ₘ ξ).map Prod.swap) univ = ∫⁻ ω, stieltjesMeasureOfMono (X · ω) (Ioc ⊥ b) ∂P := by
  have hprod {S : Set ι} (hS : MeasurableSet S) {F : Set Ω} (hF : MeasurableSet F) :
      ((P ⊗ₘ ξ).map Prod.swap) (S ×ˢ F)
        = ∫⁻ ω in F, stieltjesMeasureOfMono (X · ω) (S ∩ Ioc ⊥ b) ∂P := by
    rw [Measure.map_apply measurable_swap (hS.prod hF), preimage_swap_prod,
      Measure.compProd_apply_prod hF hS]
    simp_rw [hξ, Measure.restrict_apply hS]
  refine ⟨fun F hF ↦ ?_, fun s F hF ↦ ?_, ?_⟩
  · simp [hprod (measurableSet_singleton ⊥) hF]
  · simp_rw [hprod measurableSet_Ioi hF, inter_comm, Ioc_inter_Ioi, bot_sup_eq]
  · rw [← univ_prod_univ, hprod .univ .univ]
    simp

/-- If `A - B` is a martingale, then the measures `C ↦ E[∫_{(⊥, b]} 1_C(t, ω) dA_t(ω)]` and
`C ↦ E[∫_{(⊥, b]} 1_C(t, ω) dB_t(ω)]` are finite and agree on the predictable σ-algebra. -/
private lemma Martingale.trim_map_swap_compProd_eq [SigmaFiniteFiltration P 𝓕] [SFinite P]
    (hAB : Martingale (A - B) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (A t) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (B t) P) {b : ι}
    (κ η : Kernel Ω ι) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (hκ : ∀ ω, κ ω = (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ b))
    (hη : ∀ ω, η ω = (stieltjesMeasureOfMono (B · ω)).restrict (Ioc ⊥ b)) :
    IsFiniteMeasure ((P ⊗ₘ κ).map Prod.swap) ∧ IsFiniteMeasure ((P ⊗ₘ η).map Prod.swap) ∧
    ((P ⊗ₘ κ).map Prod.swap).trim 𝓕.predictable_le_prod
      = ((P ⊗ₘ η).map Prod.swap).trim 𝓕.predictable_le_prod := by
  obtain ⟨hκ_bot, hκ_Ioi, hκ_univ⟩ := map_swap_compProd_apply (P := P) κ hκ
  obtain ⟨hη_bot, hη_Ioi, hη_univ⟩ := map_swap_compProd_apply (P := P) η hη
  have heq (s : ι) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :=
    hAB.setLIntegral_stieltjesMeasureOfMono_Ioc_eq hA_mono hA_rc hA_int hB_mono hB_rc hB_int s b hF
  have huniv : ((P ⊗ₘ κ).map Prod.swap) univ = ((P ⊗ₘ η).map Prod.swap) univ := by
    simpa [hκ_univ, hη_univ] using heq ⊥ .univ
  have hκ_fin : IsFiniteMeasure ((P ⊗ₘ κ).map Prod.swap) := by
    refine ⟨?_⟩
    simp_rw [hκ_univ, fun ω ↦ (hA_mono ω).stieltjesMeasureOfMono_Ioc (hA_rc ω)]
    exact ((hA_int b).sub (hA_int ⊥)).lintegral_lt_top
  refine ⟨hκ_fin, ⟨huniv ▸ measure_lt_top _ _⟩, ?_⟩
  refine ext_of_generate_finite _ rfl 𝓕.isPiSystem_predictable_generators ?_ ?_
  · rintro _ (⟨F, hF, rfl⟩ | ⟨s, F, hF, rfl⟩)
    · have hS := measurableSet_predictable_singleton_bot_prod hF
      rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS, hκ_bot F (𝓕.le _ _ hF),
        hη_bot F (𝓕.le _ _ hF)]
    · have hS := measurableSet_predictable_Ioi_prod hF
      rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS, hκ_Ioi s F (𝓕.le _ _ hF),
        hη_Ioi s F (𝓕.le _ _ hF), heq s hF]
  · rw [trim_measurableSet_eq _ .univ, trim_measurableSet_eq _ .univ, huniv]

omit [SecondCountableTopology ι] [CompactIccSpace ι] in
/-- The expectation of the integrals of a bounded predictable process against a kernel is an
integral over the predictable σ-algebra. -/
private lemma IsStronglyPredictable.integral_integral_kernel_eq [SFinite P] {H : ι → Ω → ℝ}
    (hH : IsStronglyPredictable 𝓕 H) {C : ℝ} (hC : ∀ t ω, |H t ω| ≤ C)
    (ξ : Kernel Ω ι) [IsSFiniteKernel ξ] [IsFiniteMeasure ((P ⊗ₘ ξ).map Prod.swap)] :
    Integrable (fun ω ↦ ∫ t, H t ω ∂ξ ω) P ∧
    ∫ ω, ∫ t, H t ω ∂ξ ω ∂P
      = ∫ p, Function.uncurry H p ∂((P ⊗ₘ ξ).map Prod.swap).trim 𝓕.predictable_le_prod := by
  have hHm : StronglyMeasurable (Function.uncurry H) :=
    hH.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
  have hint : Integrable (fun p : Ω × ι ↦ H p.2 p.1) (P ⊗ₘ ξ) :=
    (Integrable.of_bound (μ := (P ⊗ₘ ξ).map Prod.swap) hHm.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC p.1 p.2)).comp_measurable measurable_swap
  refine ⟨?_, ?_⟩
  · simpa using Integrable.integral_compProd (κ := Kernel.const Unit P)
      (η := Kernel.prodMkLeft Unit ξ) (a := ()) hint
  · rw [← integral_trim _ hH.stronglyMeasurable_uncurry,
      integral_map measurable_swap.aemeasurable hHm.aestronglyMeasurable,
      ← Measure.integral_compProd hint]
    rfl

/-- If `A - B` is a martingale, then a bounded predictable process has the same expected integral
over `(⊥, b]` against `dA` and against `dB`. The pathwise integrals are integrable. -/
private lemma Martingale.integral_setIntegral_stieltjesMeasureOfMono_eq
    [SigmaFiniteFiltration P 𝓕] (hAB : Martingale (A - B) 𝓕 P)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_int : ∀ t, Integrable (B t) P)
    {H : ι → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H) {C : ℝ} (hC : ∀ t ω, |H t ω| ≤ C) (b : ι) :
    Integrable (fun ω ↦ ∫ t in Ioc ⊥ b, H t ω ∂stieltjesMeasureOfMono (A · ω)) P ∧
    Integrable (fun ω ↦ ∫ t in Ioc ⊥ b, H t ω ∂stieltjesMeasureOfMono (B · ω)) P ∧
    ∫ ω, ∫ t in Ioc ⊥ b, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫ ω, ∫ t in Ioc ⊥ b, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  obtain ⟨κ, _, hκ⟩ := exists_kernel_stieltjesMeasureOfMono hA hA_mono hA_rc b
  obtain ⟨η, _, hη⟩ := exists_kernel_stieltjesMeasureOfMono hB hB_mono hB_rc b
  obtain ⟨_, _, htrim⟩ :=
    hAB.trim_map_swap_compProd_eq hA_mono hA_rc hA_int hB_mono hB_rc hB_int κ η hκ hη
  obtain ⟨hIκ, hκ_eq⟩ := hH.integral_integral_kernel_eq (P := P) hC κ
  obtain ⟨hIη, hη_eq⟩ := hH.integral_integral_kernel_eq (P := P) hC η
  simp_rw [← hκ, ← hη]
  exact ⟨hIκ, hIη, by rw [hκ_eq, hη_eq, htrim]⟩

end Kernel

/-! ### Uniqueness -/

/-- A predictable martingale `A - B` which starts at `0`, where `A` and `B` have nondecreasing
right-continuous paths, vanishes almost surely at each time. -/
private lemma Martingale.ae_eq_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hAB : Martingale (A - B) 𝓕 P) (hAB_pred : IsStronglyPredictable 𝓕 (A - B))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h_bot : A ⊥ =ᵐ[P] B ⊥) (b : ι) :
    A b =ᵐ[P] B b := by
  borelize ι
  have hB (t : ι) : Measurable (B t) := by
    simpa using (hA t).sub ((hAB.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hB_int (t : ι) : Integrable (B t) P := by simpa using (hA_int t).sub (hAB.integrable t)
  have hderiv : deriv (fun x : ℝ ↦ √(1 + x ^ 2)) = fun x ↦ x / √(1 + x ^ 2) :=
    funext fun x ↦ (Real.hasDerivAt_sqrt_one_add_sq x).deriv
  have hC1 : ContDiff ℝ 1 fun x : ℝ ↦ √(1 + x ^ 2) := Real.contDiff_sqrt_one_add_sq
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ √(1 + x ^ 2) :=
    convexOn_univ_of_deriv2_nonneg (hC1.differentiable one_ne_zero)
      ((Real.contDiff_sqrt_one_add_sq (n := 2)).differentiable_deriv_two) fun x ↦ by
        rw [Real.iter_deriv_two_sqrt_one_add_sq]; positivity
  have hH : IsStronglyPredictable 𝓕 fun t ω ↦ (A - B) t ω / √(1 + (A - B) t ω ^ 2) :=
    hAB_pred.continuous_comp (g := fun x : ℝ ↦ x / √(1 + x ^ 2))
      (hderiv ▸ hC1.continuous_deriv_one)
  obtain ⟨hIA, hIB, heq⟩ := hAB.integral_setIntegral_stieltjesMeasureOfMono_eq hA hA_mono hA_rc
    hA_int hB hB_mono hB_rc hB_int hH (C := 1)
    (fun t ω ↦ by simpa [add_comm] using Real.abs_div_sqrt_sq_add_le_one zero_le_one _) b
  -- The pathwise inequality, whose right side has expectation `0`.
  have hpath : ∀ᵐ ω ∂P, √(1 + (A b ω - B b ω) ^ 2) - 1 ≤
      (∫ t in Ioc ⊥ b, (A - B) t ω / √(1 + (A - B) t ω ^ 2) ∂stieltjesMeasureOfMono (A · ω))
        - ∫ t in Ioc ⊥ b, (A - B) t ω / √(1 + (A - B) t ω ^ 2)
          ∂stieltjesMeasureOfMono (B · ω) := by
    filter_upwards [h_bot] with ω hω
    have h := hconv.sub_le_setIntegral_deriv_stieltjesMeasureOfMono hC1
      (hA_mono ω) (hA_rc ω) (hB_mono ω) (hB_rc ω) (bot_le : ⊥ ≤ b)
    simpa [hderiv, hω] using h
  have hnonneg (x : ℝ) : 0 ≤ √(1 + x ^ 2) - 1 :=
    sub_nonneg.2 (Real.one_le_sqrt_one_add_sq x)
  have hint : Integrable (fun ω ↦ √(1 + (A b ω - B b ω) ^ 2) - 1) P := by
    refine (hIA.sub hIB).mono' ?_ (hpath.mono fun ω hω ↦ ?_)
    · exact (((((hA b).sub (hB b)).pow_const 2).const_add 1).sqrt.sub_const 1).aestronglyMeasurable
    · rwa [Real.norm_of_nonneg (hnonneg _)]
  have hle : ∫ ω, (√(1 + (A b ω - B b ω) ^ 2) - 1) ∂P ≤ 0 := by
    refine (integral_mono_ae hint (hIA.sub hIB) hpath).trans_eq ?_
    rw [integral_sub' hIA hIB, heq, sub_self]
  have hzero := (integral_eq_zero_iff_of_nonneg (fun ω ↦ hnonneg _) hint).1
    (hle.antisymm (integral_nonneg fun ω ↦ hnonneg _))
  filter_upwards [hzero] with ω hω
  have h1 : √(1 + (A b ω - B b ω) ^ 2) = 1 := sub_eq_zero.1 hω
  rw [Real.sqrt_eq_one] at h1
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- Let `A` and `B` be processes with nondecreasing right-continuous paths and with almost surely
the same initial value, with `A` integrable. If `A - B` is a predictable martingale, then `A` and
`B` are indistinguishable. -/
theorem Martingale.indist_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hAB : Martingale (A - B) 𝓕 P) (hAB_pred : IsStronglyPredictable 𝓕 (A - B))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h_bot : A ⊥ =ᵐ[P] B ⊥) :
    A ≡ᵐ[P] B :=
  indist_of_ae_isRightContinuous (ae_of_all _ hA_rc) (ae_of_all _ hB_rc)
    (hAB.ae_eq_of_isStronglyPredictable_sub hAB_pred hA hA_mono hA_rc hA_int hB_mono hB_rc h_bot)

/-- A predictable martingale which is the difference `A - B` of two processes with nondecreasing
right-continuous paths, with `A` integrable, is constant in time: it is indistinguishable from its
initial value. -/
theorem Martingale.indist_const_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hAB : Martingale (A - B) 𝓕 P) (hAB_pred : IsStronglyPredictable 𝓕 (A - B))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    A - B ≡ᵐ[P] fun _ ↦ (A - B) ⊥ := by
  -- Apply the previous theorem to `A` and `B + (A - B) ⊥`.
  have h_bot : StronglyMeasurable[𝓕 ⊥] ((A - B) ⊥) := hAB.stronglyAdapted ⊥
  have h_eq : A - (B + fun _ ↦ (A - B) ⊥) = (A - B) - fun _ ↦ (A - B) ⊥ := sub_add_eq_sub_sub _ _ _
  have h := Martingale.indist_of_isStronglyPredictable_sub (P := P) (𝓕 := 𝓕) (A := A)
    (B := B + fun _ ↦ (A - B) ⊥)
    (h_eq ▸ hAB.sub (martingale_const_fun 𝓕 P h_bot (hAB.integrable ⊥)))
    (h_eq ▸ (StronglyMeasurable.sub hAB_pred (isStronglyPredictable_const_bot h_bot)))
    hA hA_mono hA_rc hA_int (fun ω ↦ (hB_mono ω).add_const _)
    (fun ω t ↦ (hB_rc ω t).add continuousWithinAt_const) (ae_of_all _ fun ω ↦ by simp)
  filter_upwards [h] with ω hω t
  have := hω t
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

/-- **Uniqueness of the Doob–Meyer decomposition.** If `M + A = M' + A'`, where `M` and `M'` are
martingales and `A` and `A'` are predictable processes with nondecreasing right-continuous paths and
almost surely the same initial value, with `A` integrable, then `A` and `A'` are indistinguishable,
and so are `M` and `M'`. -/
theorem doob_meyer_unique [SigmaFiniteFiltration P 𝓕] {M M' A A' : ι → Ω → ℝ}
    (h : M + A = M' + A') (hM : Martingale M 𝓕 P) (hM' : Martingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_mono : ∀ ω, Monotone (A' · ω))
    (hA'_rc : ∀ ω, IsRightContinuous (A' · ω)) (h_bot : A ⊥ =ᵐ[P] A' ⊥) :
    A ≡ᵐ[P] A' ∧ M ≡ᵐ[P] M' := by
  have h_sub : A - A' = M' - M := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h]
  borelize ι
  have hAA' : A ≡ᵐ[P] A' := Martingale.indist_of_isStronglyPredictable_sub (𝓕 := 𝓕)
    (h_sub ▸ hM'.sub hM) (StronglyMeasurable.sub hA hA')
    (fun t ↦ ((hA.stronglyAdapted t).mono (𝓕.le t)).measurable) hA_mono hA_rc hA_int
    hA'_mono hA'_rc h_bot
  refine ⟨hAA', ?_⟩
  filter_upwards [hAA'] with ω hω t
  have h_apply : M t ω + A t ω = M' t ω + A' t ω := congr_fun₂ h t ω
  rw [hω t] at h_apply
  exact add_right_cancel h_apply

/-- **Uniqueness of the Doob–Meyer decomposition** of an integrable process `S`. If
`S = M + A = M' + A'`, where `M` and `M'` are martingales and `A` and `A'` are predictable processes
with nondecreasing right-continuous paths and almost surely the same initial value, then `A` and
`A'` are indistinguishable, and so are `M` and `M'`. -/
theorem doob_meyer_unique_of_integrable [SigmaFiniteFiltration P 𝓕] {S M M' A A' : ι → Ω → ℝ}
    (hS_int : ∀ t, Integrable (S t) P) (hS : S = M + A) (hS' : S = M' + A')
    (hM : Martingale M 𝓕 P) (hM' : Martingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_mono : ∀ ω, Monotone (A' · ω))
    (hA'_rc : ∀ ω, IsRightContinuous (A' · ω)) (h_bot : A ⊥ =ᵐ[P] A' ⊥) :
    A ≡ᵐ[P] A' ∧ M ≡ᵐ[P] M' := by
  refine doob_meyer_unique (hS.symm.trans hS') hM hM' hA hA_mono hA_rc (fun t ↦ ?_) hA' hA'_mono
    hA'_rc h_bot
  simpa [hS] using (hS_int t).sub (hM.integrable t)

end MeasureTheory
