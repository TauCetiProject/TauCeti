/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Probability.StochasticIntegral.Extension.Path
import TauCeti.Probability.StochasticIntegral.Extension.RiemannSum
import TauCeti.Topology.Order.Cadlag.PartitionSum
import TauCeti.Topology.Order.FineGrid
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Paths of the quadratic variation for extensions of the elementary integral

Let `X` be an adapted process with càdlàg paths and values in a real inner product space, against
which the elementary integral extends to the predictable processes with locally bounded paths
(`TauCeti.IsElementaryIntegralExtension`). This file describes the paths of the quadratic variation
`‖X t‖² - ‖X ⊥‖² - 2 ∫_{(⊥, t]} ⟪X₋, dX⟫`, where `X₋` is the left-limit process
`MeasureTheory.leftLimProcess X`, and the jumps of `X`.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.exists_subseq_ae_tendsto_sum_leftStep`: along a
  subsequence of partitions, the Riemann sums of the integral of `g (X₋)` and the sums of squared
  increments of `X` converge almost surely at all times.
* `TauCeti.IsElementaryIntegralExtension.ae_forall_summable_norm_sub_leftLimProcess_sq`: almost
  surely, the squared jumps of `X` are summable on every `(⊥, t]`.
* `TauCeti.IsElementaryIntegralExtension.ae_monotone_and_isRightContinuous_norm_sq_sub`: almost
  surely, the quadratic variation is nondecreasing, right-continuous and vanishes at `⊥`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§25–26.
* P. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Springer, 2005,
  Chapter II, §6.

## Provenance

The main statements follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/Ito/QuadVariation.lean` by Rémy Degenne, where they are proved for semimartingales:
declarations `IsSemimartingale.exists_subseq_tendsto_sumSqIncrement`,
`IsSemimartingale.ae_jumpSqSum_lt_top`, `IsSemimartingale.ae_monotone_semimartQuadVariation`,
`IsSemimartingale.ae_isCadlag_semimartQuadVariation` and `semimartQuadVariation_bot`.

Here they are proved for an arbitrary extension of the elementary integral, and the Riemann sums of
the integral of `g (X₋)` converge along the same subsequence as the sums of squared increments.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : ι → Ω → F}
  {J : (ι → Ω → F) → ι → Ω → ℝ} {S' : Set (ι → Ω → F)}

/-- **Joint almost sure convergence of Riemann sums and of sums of squares.** Let `X` be an
adapted càdlàg process with values in `F`, let `g : F → E` be continuous, let `I` integrate
`E`-valued processes against `X` for the continuous bilinear map `B`, and let `J` integrate against
`X` for the inner product, both `I` and `J` being defined on the predictable processes with locally
bounded paths. Let `D n` be finite sets of times whose left steps at every time `t` are eventually
above each `a < t`. Then along a subsequence of `D n`, almost surely, at all times `t`, the Riemann
sums `∑ d, B (g (X d⁻)) (X d - X d⁻)` over the partitions of `[⊥, t]`, where `d⁻` is the left step
of `d`, converge to `∫_{(⊥, t]} g (X₋) dX`, and the sums of the squared increments of `X` converge
to `‖X t‖² - ‖X ⊥‖² - 2 ∫_{(⊥, t]} ⟪X₋, dX⟫`. -/
theorem exists_subseq_ae_tendsto_sum_leftStep {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {B : E →L[ℝ] F →L[ℝ] H}
    {I : (ι → Ω → E) → ι → Ω → H} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {g : F → E} (hg : Continuous g)
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun k ↦ ∑ d ∈ insert t ((D (φ k)).filter (· < t)),
          B (g (X ((D (φ k)).leftStep d) ω)) (X d ω - X ((D (φ k)).leftStep d) ω)) atTop
        (𝓝 (I (fun s ω ↦ g (leftLimProcess X s ω)) t ω)) ∧
      Tendsto (fun k ↦ ∑ d ∈ insert t ((D (φ k)).filter (· < t)),
          ‖X d ω - X ((D (φ k)).leftStep d) ω‖ ^ 2) atTop
        (𝓝 (‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) t ω)) := by
  have := isCountablyGenerated_atTop_of_eventually_le_leftStep hD
  have hleft (t : ι) (ω : Ω) :
      Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (leftLimProcess X t ω)) :=
    tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT t)
  have h₁ := hI.tendstoUcp_sum_leftStep_of_isCadlag hS (Y := fun s ω ↦ g (X s ω))
    (fun s ↦ hg.comp_stronglyMeasurable (hX s)) (fun ω ↦ (hXc ω).continuous_comp hg)
    (Y' := fun s ω ↦ g (leftLimProcess X s ω)) (by simp only [leftLimProcess_bot])
    (fun t ω ↦ (hg.tendsto _).comp (hleft t ω)) hD
  have h₂ := hJ.tendstoUcp_sum_norm_sub_leftStep_sq_of_isCadlag hS' hX hXc (leftLimProcess_bot X)
    hleft hD
  obtain ⟨φ, hφ, h⟩ := (h₁.prodMk h₂).exists_subseq_ae_tendstoUniformlyOn
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h] with ω hω t
  have h' := (hω t).tendsto_at self_mem_Iic
  exact ⟨h'.fst_nhds, h'.snd_nhds⟩

variable [SecondCountableTopology ι]

/-- Almost surely, at all times `t`, the squared jumps of the integrator over `(⊥, t]` are
summable. -/
theorem ae_forall_summable_norm_sub_leftLimProcess_sq
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t : ι, Summable fun s : Ioc ⊥ t ↦ ‖X s ω - leftLimProcess X s ω‖ ^ 2 := by
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  obtain ⟨φ, hφ, h⟩ := exists_subseq_ae_tendsto_sum_leftStep hJ hS' hJ hS' hX hXc
    continuous_id hD
  filter_upwards [h] with ω hω t
  obtain ⟨N, u, hu, huJ, -, -, hfine, hus, himg⟩ :=
    exists_monotone_grid_image_Iic_eq_insert_filter (D := fun k ↦ D (φ k))
      t (fun b _ a ha ↦ hφ.tendsto_atTop.eventually (hD b a ha))
  refine IsRightContinuous.summable_norm_sub_sq_of_frequently_sum_le (f := fun s ↦ X s ω)
    (g := fun s ↦ leftLimProcess X s ω) (hXc ω).isRightContinuous
    (fun s _ ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT s))
    (fun k ↦ (hu k).monotoneOn _) (fun k i _ ↦ huJ k i) hfine
    (C := ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) t ω + 1) ?_
  refine (((hω t).2.congr fun k ↦ ?_).eventually_le_const (lt_add_one _)).frequently
  exact (D (φ k)).sum_insert_filter_leftStep_eq_sum_range t (hus k) (himg k)
    (φ := fun p q ↦ ‖X q ω - X p ω‖ ^ 2) (by simp)

/-- **Paths of the quadratic variation.** Almost surely, the quadratic variation
`‖X t‖² - ‖X ⊥‖² - 2 ∫_{(⊥, t]} ⟪X₋, dX⟫` is nondecreasing and right-continuous in `t`, and
vanishes at `⊥`. -/
theorem ae_monotone_and_isRightContinuous_norm_sq_sub
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P,
      Monotone (fun s ↦ ‖X s ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) s ω) ∧
      IsRightContinuous (fun s ↦ ‖X s ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) s ω) ∧
      ‖X ⊥ ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) ⊥ ω = 0 := by
  have hpred := hX.isStronglyPredictable_leftLimProcess_of_isCadlag hXc
  have hmem : leftLimProcess X ∈ S' :=
    hS' _ hpred fun ω ↦ (hXc ω).bddAbove_norm_image_Iic_leftLimProcess
  have hrc := hJ.ae_isRightContinuous (.of_forall fun ω ↦ (hXc ω).isRightContinuous) hpred hmem
  have hmono : ∀ᵐ ω ∂P, Monotone fun s ↦ ‖X s ω‖ ^ 2 - 2 * J (leftLimProcess X) s ω := by
    refine Probability.ae_monotone_of_ae_le_of_isRightContinuous (fun s t hst ↦ ?_) ?_
    · exact hJ.ae_norm_sq_sub_two_mul_le hS' hX
        (fun ω ↦ (hXc ω).bddAbove_norm_image_Iic) (leftLimProcess_bot X)
        (fun t ω ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT t)) hst
    · filter_upwards [hrc] with ω hω s
      exact (((hXc ω).isRightContinuous s).norm.pow 2).sub ((hω s).const_mul 2)
  filter_upwards [hmono, hrc, hJ.apply_bot_ae_eq_zero hpred hmem] with ω hmonoω hrcω hbot
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_, ?_⟩
  · have := hmonoω hab
    dsimp only at this ⊢
    linarith
  · exact ((((hXc ω).isRightContinuous s).norm.pow 2).sub continuousWithinAt_const).sub
      ((hrcω s).const_mul 2)
  · simp [hbot]

end TauCeti.IsElementaryIntegralExtension
