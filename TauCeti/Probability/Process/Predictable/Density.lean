/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Process.FiniteVariation

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Measure.Stieltjes.Density
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation
import TauCeti.Probability.Process.Predictable.Variation
import TauCeti.Probability.Process.Stieltjes.Variation
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Predictable densities of processes of finite variation

Let `A` be a predictable process of finite variation, on a time axis which is a conditionally
complete linear order with a least element and a second-countable order topology. Let the values of
`A` be in a Banach space with the Radon–Nikodým property, and let `V` be the variation process of
`A`. Along each path, `dA` has a density for `dV`. This file shows that the densities of all the
paths can be chosen as one predictable process: there is a predictable `g` with `‖g‖ ≤ 1` and
`A t - A s = ∫ u in (s, t], g u dV` for all `s ≤ t`. More generally `V` can be replaced by every
predictable nondecreasing right-continuous process whose increments dominate those of `A`.

For a real process `X` the density is a sign. There is a predictable process `K` with values in
`{1, -1}` such that `dX = K dV` and `dV = K dX`, and a predictable set which carries the positive
variation of every path and whose complement carries the negative variation: a Hahn decomposition of
all the paths at once.

The statements hold for every `ω`. They need no probability measure and no assumption on the
filtration, and the time axis may have gaps, as `ℕ` does.

## Proof

By differentiation from the left for Stieltjes measures, for `dV`-almost every `t` the density at
`t` is given by the quotients `(A t - A s) / (V t - V s)`. If `t` has no immediate predecessor, it
is their limit as `s` converges to `t` strictly from the left. If `t` has an immediate predecessor
`p`, it is the quotient at `s = p`. The initial time has no mass for `dV`.

Take for `s` the left step of `t` along the sets of an increasing sequence of finite sets of times.
For a suitable sequence the left steps converge to `t` strictly from the left if `t ≠ ⊥` has no
predecessor, and are eventually equal to the predecessor if there is one, so the quotients converge
to the density in both cases. At `t = ⊥` the left step is `⊥` itself. The values of `A` and `V` at
the left steps are predictable, as they are sampled in the strict past for `t ≠ ⊥` and at the
initial time for `t = ⊥`, and the values at `t` are predictable by assumption. So the limit is a
predictable process.

## Main results

* `MeasureTheory.IsStronglyPredictable.exists_setIntegral_Ioc_eq_sub_of_norm_sub_le`: the
  predictable density for a dominating process.
* `MeasureTheory.IsStronglyPredictable.exists_setIntegral_Ioc_variationProcess_eq_sub`: the
  predictable density for the variation process.
* `MeasureTheory.IsStronglyPredictable.exists_sign_setIntegral_Ioc_variationProcess`: the
  predictable sign of a real process.
* `MeasureTheory.IsStronglyPredictable.exists_measurableSet_stieltjesMeasureOfMono_eq_restrict`: the
  predictable Hahn decomposition.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Proposition I.3.13, for the density process. The proof here is by differentiation along the paths.

## Provenance

The predictable density of a predictable process of finite variation was formalized before in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, directory `BrownianMotion/Compensator`, where it is
proved through compensators. The proof here, by differentiation along the paths, is different, and
no code was copied from there.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {m : MeasurableSpace Ω} {ℱ : Filtration ι m}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ι → Ω → F}

namespace MeasureTheory.IsStronglyPredictable

/-- **Predictable density for a dominating process.** Let `W` be a predictable process with
right-continuous paths, and let `A` be a predictable process with values in a space with the
Radon–Nikodým property, with `‖A t - A s‖ ≤ W t - W s` for `s ≤ t`, so that the paths of `W` are
nondecreasing. Then there is a predictable process `g`, bounded by one, with
`A t - A s = ∫ u in (s, t], g u dW` for all `s ≤ t` and for every `ω`. -/
theorem exists_setIntegral_Ioc_eq_sub_of_norm_sub_le (hF : HasRNP F)
    (hA : IsStronglyPredictable ℱ A) {W : ι → Ω → ℝ} (hW : IsStronglyPredictable ℱ W)
    (hW_rc : ∀ ω, IsRightContinuous (W · ω)) (hAW : ∀ ω s t, s ≤ t →
      ‖A t ω - A s ω‖ ≤ W t ω - W s ω) :
    ∃ g : ι → Ω → F, IsStronglyPredictable ℱ g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      ∀ ω s t, s ≤ t →
        ∫ u in Ioc s t, g u ω ∂stieltjesMeasureOfMono (W · ω) = A t ω - A s ω := by
  have := hF.completeSpace
  obtain ⟨S, -, hS, hS'⟩ := exists_seq_finset_tendsto_leftStep ι
  let q (n : ℕ) (t : ι) (ω : Ω) : F :=
    (W t ω - W ((S n).leftStep t) ω)⁻¹ • (A t ω - A ((S n).leftStep t) ω)
  have hq (n : ℕ) : IsStronglyPredictable ℱ (q n) :=
    (hW.sub (hW.stronglyAdapted.isStronglyPredictable_comp_leftStep (S n))).inv₀.smul
      (hA.sub (hA.stronglyAdapted.isStronglyPredictable_comp_leftStep (S n)))
  have hg : IsStronglyPredictable ℱ fun t ω ↦ limUnder atTop (q · t ω) := by
    let : MeasurableSpace (ι × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder hq
  refine ⟨_, hg.ite_norm_le 1, fun t ω ↦ ?_, fun ω s t hst ↦ ?_⟩
  · split_ifs with h <;> simp [h]
  · refine hF.setIntegral_Ioc_eq_sub_of_tendsto_inv_smul_sub (hW_rc ω) (hAW ω) hS
      (fun u hu ↦ hS' u (isMin_iff_eq_bot.not.1 hu)) (fun u c hc hu ↦ ?_) hst
    have h : limUnder atTop (q · u ω) = c := hu.limUnder_eq
    rw [h, ite_eq_left hc]

/-- **Predictable density for the variation process.** Let `A` be a predictable process of finite
variation with values in a space with the Radon–Nikodým property, and let `V` be its variation
process. Then there is a predictable process `g` with `‖g‖ ≤ 1` and
`A t - A s = ∫ u in (s, t], g u dV` for all `s ≤ t` and for every `ω`. Moreover `‖g‖ = 1` almost
everywhere for `dV`, along every path. -/
theorem exists_setIntegral_Ioc_variationProcess_eq_sub (hF : HasRNP F)
    (hA : IsStronglyPredictable ℱ A) (hA_fv : HasFiniteVariation A) :
    ∃ g : ι → Ω → F, IsStronglyPredictable ℱ g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      (∀ ω, ∀ᵐ t ∂stieltjesMeasureOfMono (variationProcess A ⊥ · ω), ‖g t ω‖ = 1) ∧
      ∀ ω s t, s ≤ t → ∫ u in Ioc s t, g u ω ∂stieltjesMeasureOfMono (variationProcess A ⊥ · ω) =
        A t ω - A s ω := by
  have hfv := hA_fv.locallyBoundedVariationOn
  have hc := hA_fv.isRightContinuous
  have hle (ω : Ω) (s t : ι) (hst : s ≤ t) :
      ‖A t ω - A s ω‖ ≤ variationProcess A ⊥ t ω - variationProcess A ⊥ s ω := by
    have h := (hfv ω).edist_le_ofReal_variationProcess_sub ⊥ hst
    rwa [edist_comm, edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff
      (sub_nonneg.2 ((hfv ω).monotone_variationProcess ⊥ hst))] at h
  obtain ⟨g, hg, hg1, hint⟩ := hA.exists_setIntegral_Ioc_eq_sub_of_norm_sub_le hF
    (hA.variationProcess hc) (fun ω ↦ (hfv ω).isRightContinuous_variationProcess (hc ω) ⊥)
    hle
  refine ⟨g, hg, hg1, fun ω ↦ ?_, hint⟩
  have h := hint ω
  simp only [variationProcess_apply] at h ⊢
  exact (hfv ω).ae_norm_eq_one_of_ae_norm_le_one_of_setIntegral_Ioc_variationOnFromTo
    hg.stronglyMeasurable_path.aestronglyMeasurable (.of_forall (hg1 · ω)) h

variable {X : ι → Ω → ℝ}

/-- A predictable sign, with the positive and negative variations it separates. -/
private theorem exists_sign (hX : IsStronglyPredictable ℱ X) (hX_fv : HasFiniteVariation X) :
    ∃ K : ι → Ω → ℝ, IsStronglyPredictable ℱ K ∧ (∀ t ω, K t ω = 1 ∨ K t ω = -1) ∧ ∀ ω,
      (∀ s t, s ≤ t → ∫ u in Ioc s t, K u ω ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) =
        X t ω - X s ω) ∧
      stieltjesMeasureOfMono (TauCeti.posVariationProcess X · ω) =
        (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict {t | K t ω = 1} ∧
      stieltjesMeasureOfMono (TauCeti.negVariationProcess X · ω) =
        (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict {t | K t ω = 1}ᶜ := by
  obtain ⟨g, hg, -, hg1, hint⟩ :=
    hX.exists_setIntegral_Ioc_variationProcess_eq_sub (hasRNP_rclike ℝ) hX_fv
  have hD : MeasurableSet[ℱ.predictable] {p : ι × Ω | 0 < g p.1 p.2} :=
    hg.measurable measurableSet_Ioi
  -- The density has values `1` and `-1` almost everywhere, so it agrees with its sign there.
  let K (t : ι) (ω : Ω) : ℝ := if 0 < g t ω then 1 else -1
  have hK : IsStronglyPredictable ℱ K := by
    unfold IsStronglyPredictable
    exact StronglyMeasurable.ite hD stronglyMeasurable_const stronglyMeasurable_const
  have hK1 (t : ι) (ω : Ω) : K t ω = 1 ∨ K t ω = -1 := ite_eq_or_eq _ _ _
  have hKint (ω : Ω) (s t : ι) (hst : s ≤ t) :
      ∫ u in Ioc s t, K u ω ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) =
        X t ω - X s ω := by
    rw [← hint ω s t hst]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hg1 ω] with u hu
    rcases eq_or_eq_neg_of_abs_eq hu with h | h <;> simp [K, h]
  have hKi (ω : Ω) (s t : ι) : IntegrableOn (K · ω) (Ioc s t)
      (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) :=
    .of_bound (stieltjesMeasureOfMono_Ioc_ne_top _ _ _).lt_top
      hK.stronglyMeasurable_path.aestronglyMeasurable 1
      (.of_forall fun u ↦ by rcases hK1 u ω with h | h <;> simp [h])
  have hfv := hX_fv.locallyBoundedVariationOn
  have hc := hX_fv.isRightContinuous
  exact ⟨K, hK, hK1, fun ω ↦ ⟨hKint ω,
    (hfv ω).stieltjesMeasureOfMono_posVariationProcess_eq_restrict (hc ω) (hKi ω) (hKint ω),
    (hfv ω).stieltjesMeasureOfMono_negVariationProcess_eq_restrict (hc ω) (hKi ω) (hKint ω)⟩⟩

/-- **Predictable sign of a process of finite variation.** Let `X` be a real predictable process of
finite variation, with variation process `V`. Then there is a predictable process `K` with values
`1` and `-1` such that, for every `ω` and all `s ≤ t`, `X t - X s = ∫ u in (s, t], K u dV` and
`V t - V s = ∫ u in (s, t], K u dX`. The last integral is the difference of the integrals against
the positive and the negative variation of `X`. -/
theorem exists_sign_setIntegral_Ioc_variationProcess (hX : IsStronglyPredictable ℱ X)
    (hX_fv : HasFiniteVariation X) :
    ∃ K : ι → Ω → ℝ, IsStronglyPredictable ℱ K ∧ (∀ t ω, K t ω = 1 ∨ K t ω = -1) ∧
      ∀ ω s t, s ≤ t →
        ∫ u in Ioc s t, K u ω ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) =
          X t ω - X s ω ∧
        ∫ u in Ioc s t, K u ω ∂stieltjesMeasureOfMono (TauCeti.posVariationProcess X · ω) -
          ∫ u in Ioc s t, K u ω ∂stieltjesMeasureOfMono (TauCeti.negVariationProcess X · ω) =
          variationProcess X ⊥ t ω - variationProcess X ⊥ s ω := by
  obtain ⟨K, hK, hK1, h⟩ := hX.exists_sign hX_fv
  refine ⟨K, hK, hK1, fun ω s t hst ↦ ⟨(h ω).1 s t hst, ?_⟩⟩
  obtain ⟨-, hpos, hneg⟩ := h ω
  set μ := stieltjesMeasureOfMono (variationProcess X ⊥ · ω)
  have hD : MeasurableSet {u | K u ω = 1} :=
    hK.stronglyMeasurable_path.measurable (measurableSet_singleton 1)
  have hfin : μ (Ioc s t) ≠ ∞ := stieltjesMeasureOfMono_Ioc_ne_top _ _ _
  have hfv := hX_fv.locallyBoundedVariationOn ω
  have hpos_int :
      ∫ u in Ioc s t, K u ω ∂stieltjesMeasureOfMono (TauCeti.posVariationProcess X · ω) =
        μ.real (Ioc s t ∩ {u | K u ω = 1}) := by
    rw [hpos, Measure.restrict_restrict measurableSet_Ioc,
      setIntegral_congr_fun (measurableSet_Ioc.inter hD) fun u hu ↦ hu.2]
    simp
  have hneg_int :
      ∫ u in Ioc s t, K u ω ∂stieltjesMeasureOfMono (TauCeti.negVariationProcess X · ω) =
        -μ.real (Ioc s t \ {u | K u ω = 1}) := by
    rw [hneg, Measure.restrict_restrict measurableSet_Ioc, ← sdiff_eq,
      setIntegral_congr_fun (measurableSet_Ioc.diff hD) fun u hu ↦ (hK1 u ω).resolve_left hu.2]
    simp
  calc _ = μ.real (Ioc s t ∩ {u | K u ω = 1}) + μ.real (Ioc s t \ {u | K u ω = 1}) := by
        rw [hpos_int, hneg_int, sub_neg_eq_add]
    _ = μ.real (Ioc s t) := measureReal_inter_add_sdiff hD hfin
    _ = _ := (hfv.monotone_variationProcess ⊥).measureReal_stieltjesMeasureOfMono_Ioc
        (hfv.isRightContinuous_variationProcess (hX_fv.isRightContinuous ω) ⊥) hst

/-- **Predictable Hahn decomposition.** Let `X` be a real predictable process of finite variation.
Then there is a predictable set `D` such that, along every path, the positive variation of `X` is
the restriction of its variation to `D`, and the negative variation is the restriction to the
complement of `D`. -/
theorem exists_measurableSet_stieltjesMeasureOfMono_eq_restrict (hX : IsStronglyPredictable ℱ X)
    (hX_fv : HasFiniteVariation X) :
    ∃ D : Set (ι × Ω), MeasurableSet[ℱ.predictable] D ∧ ∀ ω,
      stieltjesMeasureOfMono (TauCeti.posVariationProcess X · ω) =
        (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict {t | (t, ω) ∈ D} ∧
      stieltjesMeasureOfMono (TauCeti.negVariationProcess X · ω) =
        (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict {t | (t, ω) ∈ D}ᶜ := by
  obtain ⟨K, hK, -, h⟩ := hX.exists_sign hX_fv
  exact ⟨{p | K p.1 p.2 = 1}, hK.measurable (measurableSet_singleton 1), fun ω ↦ (h ω).2⟩

end MeasureTheory.IsStronglyPredictable
