/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.Predictable.Basic

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Measure.Stieltjes.Density
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Reflexive
import TauCeti.Probability.Process.Predictable.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Predictable densities of processes of finite variation

Let `A` be a predictable process of finite variation, with values in a Banach space with the
Radon–Nikodým property, and let `V` be its variation process. Along each path, `dA` has a density
for `dV`. This file shows that the densities of all the paths can be chosen as one predictable
process: there is a predictable `g` with `‖g‖ ≤ 1` and `A t - A s = ∫ u in (s, t], g u dV` for all
`s ≤ t`. More generally `V` can be replaced by every predictable nondecreasing right-continuous
process whose increments dominate those of `A`.

For a real process `X` the density is a sign. There is a predictable process `K` with values in
`{1, -1}` such that `dX = K dV` and `dV = K dX`, and a predictable set which carries the positive
variation of every path and whose complement carries the negative variation: a Hahn decomposition of
all the paths at once.

The statements hold for every `ω`. They need no probability measure and no assumption on the
filtration, and the time axis may have gaps, as `ℕ` does.

## Proof

By differentiation from the left for Stieltjes measures, the density at `t` is the limit of the
quotients `(A t - A s) / (V t - V s)` as `s` increases to `t`, for `dV`-almost every `t`. Take for
`s` the left steps of `t` along an increasing sequence of finite sets of times. The values of `A`
and `V` at `s` are then predictable, as they are sampled in the strict past, and the values at `t`
are predictable by assumption. So the limit is a predictable process.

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
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {m : MeasurableSpace Ω} {ℱ : Filtration ι m}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ι → Ω → F}

namespace LocallyBoundedVariationOn

variable {ω : Ω}

/-- **The density of a path for its variation has norm one.** Let `g` be a density of a
right-continuous path of locally bounded variation for its accumulated variation, with `‖g‖ ≤ 1`
almost everywhere. Then `‖g‖ = 1` almost everywhere. -/
theorem ae_norm_eq_one_of_setIntegral_Ioc_variationProcess
    (hA : LocallyBoundedVariationOn (A · ω) univ) (hc : IsRightContinuous (A · ω)) {g : ι → F}
    (hgm : AEStronglyMeasurable g (stieltjesMeasureOfMono (variationProcess A ⊥ · ω)))
    (hg : ∀ᵐ t ∂stieltjesMeasureOfMono (variationProcess A ⊥ · ω), ‖g t‖ ≤ 1)
    (hint : ∀ s t, s ≤ t → ∫ u in Ioc s t, g u ∂stieltjesMeasureOfMono (variationProcess A ⊥ · ω) =
      A t ω - A s ω) :
    ∀ᵐ t ∂stieltjesMeasureOfMono (variationProcess A ⊥ · ω), ‖g t‖ = 1 := by
  set V := (variationProcess A ⊥ · ω)
  set μ := stieltjesMeasureOfMono V
  have hV : Monotone V := hA.monotone_variationProcess ⊥
  have hV_rc : IsRightContinuous V := hA.isRightContinuous_variationProcess hc ⊥
  have hb (b : ι) : ∀ᵐ t ∂μ, t ∈ Ioc ⊥ b → ‖g t‖ = 1 := by
    have hfin : μ (Ioc ⊥ b) ≠ ∞ := stieltjesMeasureOfMono_Ioc_ne_top _ _ _
    have hgi : IntegrableOn g (Ioc ⊥ b) μ :=
      .of_bound hfin.lt_top hgm.restrict 1 (ae_restrict_of_ae hg)
    have h0 : 0 ≤ V b - V ⊥ := sub_nonneg.2 (hV bot_le)
    -- The variation of the path up to `b` is at most the integral of `‖g‖`.
    have hle : V b - V ⊥ ≤ ∫ t in Ioc ⊥ b, ‖g t‖ ∂μ := by
      refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 ?_
      rw [← hA.eVariationOn_Icc_eq_ofReal_variationProcess_sub ⊥ ⊥ b, Icc_bot]
      refine (eVariationOn.le_of_edist_le fun s _ t _ _ ↦ ?_).trans
        hgi.eVariationOn_integral_Ioc_le
      rw [hint _ _ bot_le, hint _ _ bot_le, edist_sub_right]
    have hone : ∫ t in Ioc ⊥ b, (1 - ‖g t‖) ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae (ae_restrict_of_ae ?_))
      · rw [integral_sub (integrableOn_const hfin) hgi.norm, setIntegral_const, measureReal_def,
          hV.stieltjesMeasureOfMono_Ioc hV_rc, ENNReal.toReal_ofReal h0, smul_eq_mul, mul_one]
        exact sub_nonpos.2 hle
      · filter_upwards [hg] with t ht using sub_nonneg.2 ht
    rw [integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (hg.mono fun t ht ↦ sub_nonneg.2 ht))
      ((integrableOn_const hfin).sub hgi.norm)] at hone
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hone] with t ht htb
    exact (sub_eq_zero.1 (ht htb)).symm
  obtain ⟨b, -, hbt⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun n ↦ hb (b n),
    measure_eq_zero_iff_ae_notMem.1 (stieltjesMeasureOfMono_singleton_bot V)] with t ht hbot
  obtain ⟨n, hn⟩ := (hbt.eventually_ge_atTop t).exists
  exact ht n ⟨bot_lt_iff_ne_bot.2 hbot, hn⟩

/-- If `K` is a sign, with values `1` and `-1`, and a density of a real path `X` for its accumulated
variation, then the positive variation is the restriction of the variation to `{K = 1}`. -/
private theorem stieltjesMeasureOfMono_posVariationProcess_eq_restrict {X : ι → Ω → ℝ}
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hc : IsRightContinuous (X · ω)) {K : ι → ℝ}
    (hKm : Measurable K) (hK : ∀ t, K t = 1 ∨ K t = -1)
    (hint : ∀ s t, s ≤ t → ∫ u in Ioc s t, K u ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) =
      X t ω - X s ω) :
    stieltjesMeasureOfMono (posVariationProcess X · ω) =
      (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict {t | K t = 1} := by
  have hV := hX.monotone_variationProcess ⊥
  have hD : MeasurableSet {t | K t = 1} := hKm (measurableSet_singleton 1)
  refine (hX.monotone_posVariationProcess.eq_stieltjesMeasureOfMono_of_measure_Ioc
    (hX.isRightContinuous_posVariationProcess hc) (fun a b hab ↦ ?_) ?_).symm
  · set μ := stieltjesMeasureOfMono (variationProcess X ⊥ · ω)
    have hfin : μ (Ioc a b) ≠ ∞ := stieltjesMeasureOfMono_Ioc_ne_top _ _ _
    have hKi : IntegrableOn K (Ioc a b) μ := .of_bound hfin.lt_top hKm.aestronglyMeasurable 1
      (.of_forall fun t ↦ by rcases hK t with h | h <;> simp [h])
    have h1 : μ.real ({t | K t = 1} ∩ Ioc a b) =
        posVariationProcess X b ω - posVariationProcess X a ω := calc
      μ.real ({t | K t = 1} ∩ Ioc a b)
        = ∫ t in Ioc a b, {t | K t = 1}.indicator 1 t ∂μ := by
          rw [integral_indicator_one hD, measureReal_restrict_apply hD]
      _ = ∫ t in Ioc a b, 2⁻¹ * (1 + K t) ∂μ := by
          congr 1 with t
          rcases hK t with h | h <;> simp [indicator_apply, h] <;> norm_num
      _ = 2⁻¹ * ((variationProcess X ⊥ b ω - variationProcess X ⊥ a ω) + (X b ω - X a ω)) := by
          rw [integral_const_mul, integral_add (integrableOn_const hfin) hKi, hint a b hab.le,
            setIntegral_const, measureReal_def, hV.stieltjesMeasureOfMono_Ioc
              (hX.isRightContinuous_variationProcess hc ⊥),
            ENNReal.toReal_ofReal (sub_nonneg.2 (hV hab.le)), smul_eq_mul, mul_one]
      _ = _ := by simp only [posVariationProcess_apply]; ring
    rw [Measure.restrict_apply measurableSet_Ioc, inter_comm, ← h1, ofReal_measureReal
      (measure_ne_top_of_subset inter_subset_right hfin)]
  · exact Measure.restrict_le_self _ |>.trans (stieltjesMeasureOfMono_botSet _).le |>.antisymm
      zero_le

end LocallyBoundedVariationOn

namespace MeasureTheory.IsStronglyPredictable

/-- **Predictable density for a dominating process.** Let `W` be a predictable process with
nondecreasing right-continuous paths, and let `A` be a predictable process with values in a space
with the Radon–Nikodým property, with `‖A t - A s‖ ≤ W t - W s` for `s ≤ t`. Then there is a
predictable process `g`, bounded by one, with `A t - A s = ∫ u in (s, t], g u dW` for all `s ≤ t`
and for every `ω`. -/
theorem exists_setIntegral_Ioc_eq_sub_of_norm_sub_le (hF : HasRNP F)
    (hA : IsStronglyPredictable ℱ A) {W : ι → Ω → ℝ} (hW : IsStronglyPredictable ℱ W)
    (hW_mono : ∀ ω, Monotone (W · ω)) (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hAW : ∀ ω s t, s ≤ t → ‖A t ω - A s ω‖ ≤ W t ω - W s ω) :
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
  · refine hF.setIntegral_Ioc_eq_sub_of_tendsto_leftStep (hW_mono ω) (hW_rc ω) (hAW ω) hS hS'
      (fun u c hc hu ↦ ?_) hst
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
    (hA.variationProcess hc) (fun ω ↦ (hfv ω).monotone_variationProcess ⊥)
    (fun ω ↦ (hfv ω).isRightContinuous_variationProcess (hc ω) ⊥) hle
  exact ⟨g, hg, hg1, fun ω ↦ (hfv ω).ae_norm_eq_one_of_setIntegral_Ioc_variationProcess (hc ω)
    hg.stronglyMeasurable_path.aestronglyMeasurable (.of_forall (hg1 · ω)) (hint ω), hint⟩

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
  refine ⟨K, hK, hK1, fun ω ↦ ⟨hKint ω, ?_, ?_⟩⟩
  · exact (hX_fv.locallyBoundedVariationOn ω).stieltjesMeasureOfMono_posVariationProcess_eq_restrict
      (hX_fv.isRightContinuous ω) hK.stronglyMeasurable_path.measurable (hK1 · ω) (hKint ω)
  · have h := (hX_fv.neg.locallyBoundedVariationOn ω)
      |>.stieltjesMeasureOfMono_posVariationProcess_eq_restrict (hX_fv.neg.isRightContinuous ω)
      (hK.neg.stronglyMeasurable_path (ω := ω)).measurable
      (fun t ↦ by rcases hK1 t ω with h | h <;> simp [h])
      fun s t hst ↦ by
        simp only [variationProcess_neg, Pi.neg_apply, integral_neg, hKint ω s t hst]
        ring
    rw [posVariationProcess_neg, variationProcess_neg] at h
    convert h using 2
    ext t
    rcases hK1 t ω with h | h <;> simp [h] <;> norm_num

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
  rw [hpos, hneg, Measure.restrict_restrict measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) (measurableSet_Ioc.inter hD) fun u hu ↦ hu.2,
    setIntegral_congr_fun (g := fun _ ↦ (-1 : ℝ)) (measurableSet_Ioc.inter hD.compl)
      fun u hu ↦ (hK1 u ω).resolve_left hu.2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_neg, mul_one, mul_one,
    sub_neg_eq_add, ← sdiff_eq, measureReal_inter_add_sdiff hD hfin, measureReal_def,
    (hfv.monotone_variationProcess ⊥).stieltjesMeasureOfMono_Ioc
      (hfv.isRightContinuous_variationProcess (hX_fv.isRightContinuous ω) ⊥),
    ENNReal.toReal_ofReal (sub_nonneg.2 (hfv.monotone_variationProcess ⊥ hst))]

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
