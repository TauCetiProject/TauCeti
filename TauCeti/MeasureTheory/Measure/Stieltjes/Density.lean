/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Ioc
import TauCeti.MeasureTheory.Measure.Stieltjes.Differentiation
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.BoundedDensity

/-!
# Densities with respect to a Stieltjes measure

Let `v` be a nondecreasing right-continuous real function on a time axis with compact closed
intervals, for instance `ℝ` or `ℝ≥0`, and let `f` be a function with values in a Banach space `F`
whose increments are dominated by those of `v`: `‖f t - f s‖ ≤ v t - v s` for `s ≤ t`. The main
example is a right-continuous function `f` of locally bounded variation and its accumulated
variation `v`. If `F` has the Radon–Nikodým property, then `f` has a density `h` for the Stieltjes
measure `dv`, bounded by one: `f t - f s = ∫ u in (s, t], h u dv`. The time axis is a linear order
with a second-countable order topology, and it may have gaps.

If moreover the order is conditionally complete, the density is a derivative, by the results of
`TauCeti/MeasureTheory/Measure/Stieltjes/Differentiation.lean`. For `dv`-almost every `t`, the
difference quotients `(v t - v s)⁻¹ • (f t - f s)` converge to `h t` as `s` increases to `t`, and
the quotient at the immediate predecessor of `t`, if there is one, equals `h t`. So `h` can be
computed along times which approximate `t` from the left, for instance the left steps of finite sets
of times which fill the time axis. This last form is the one used for processes: the quotients of
two strongly predictable processes along a fixed sequence of finite sets are strongly predictable,
so that the densities of all the paths can be chosen as one strongly predictable process.

## Main results

* `TauCeti.HasRNP.exists_setIntegral_Ioc_stieltjesMeasureOfMono_eq_sub`: existence of the density.
* `TauCeti.HasRNP.setIntegral_Ioc_eq_sub_of_tendsto_inv_smul_sub`: every limit of difference
  quotients from the left is a density.

## References

* J. Diestel, J. J. Uhl, *Vector Measures*, Chapter III, for the Radon–Nikodým property.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Proposition I.3.13, for the application to processes.

## Provenance

The construction of the vector measure of a function stopped outside an interval in the proof of
`TauCeti.HasRNP.exists_setIntegral_Ioc_stieltjesMeasureOfMono_eq_sub`, by extension of the additive
content of the increments on the intervals `(a, b]` under a dominating Stieltjes measure, follows
`BoundedVariationOn.exists_vectorMeasure_le_stieltjesMeasureOfMono` in
`TauCeti/MeasureTheory/VectorMeasure/BoundedVariation/Gaps.lean`, whose sources are listed there. -/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace TauCeti

namespace HasRNP

section Existence

variable {ι F : Type*} [LinearOrder ι] [TopologicalSpace ι] [CompactIccSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → F} {v : ι → ℝ}

/-- Existence of the density on an interval `(a, b]`. -/
private theorem exists_setIntegral_Ioc_eq_sub_of_mem_Icc (hF : HasRNP F)
    (hv_rc : IsRightContinuous v) (hfv : ∀ s t, s ≤ t → ‖f t - f s‖ ≤ v t - v s) (a b : ι) :
    ∃ h : ι → F, StronglyMeasurable h ∧ (∀ t, ‖h t‖ ≤ 1) ∧
      ∀ s t, a ≤ s → s ≤ t → t ≤ b →
        ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s := by
  have : Nonempty ι := ⟨a⟩
  have hv := monotone_of_norm_sub_le hfv
  set μ := (stieltjesMeasureOfMono v).restrict (Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, lt_top_iff_ne_top]⟩
  -- The function `f` stopped at `b` and constant before `a`.
  let c (t : ι) : ι := max a (min t b)
  have hle : ∀ s ∈ {s | ∃ a b, a ≤ b ∧ s = Ioc a b},
      ‖AddContent.onIoc (fun t ↦ f (c t)) s‖ₑ ≤ μ s := by
    rintro _ ⟨s, t, hst, rfl⟩
    rw [AddContent.onIoc_apply hst, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc,
      hv.stieltjesMeasureOfMono_Ioc hv_rc, ← ofReal_norm]
    rcases le_or_gt (min t b) (max s a) with h | h
    · have hc : c t = c s := by grind
      simp [hc]
    · have hs : c s = max s a := by grind
      have ht : c t = min t b := by grind
      rw [hs, ht]
      exact ENNReal.ofReal_le_ofReal (hfv _ _ h.le)
  have := hF.completeSpace
  obtain ⟨ν, hν, hν_le⟩ :=
    VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure IsSetSemiring.Ioc hle
      (by rintro _ ⟨s, t, -, rfl⟩; exact measurableSet_Ioc)
  obtain ⟨h, hm, h1, rfl⟩ :=
    hF.exists_withDensityᵥ_eq_of_forall_eNorm_le μ ν fun s _ ↦ hν_le s
  have hi : Integrable h μ := .of_bound hm.aestronglyMeasurable 1 (.of_forall h1)
  refine ⟨h, hm, h1, fun s t has hst htb ↦ ?_⟩
  have := hν _ ⟨s, t, hst, rfl⟩
  rw [AddContent.onIoc_apply hst, withDensityᵥ_apply hi measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc has htb)] at this
  rw [this, show c t = t by grind, show c s = s by grind]

/-- **Density with respect to a Stieltjes measure.** On a linear order with compact closed intervals
and a second-countable order topology, let `v` be right-continuous, and let `f` take values in a
space with the Radon–Nikodým property, with `‖f t - f s‖ ≤ v t - v s` for `s ≤ t`, so that `v` is
nondecreasing. Then there is a strongly measurable function `h`, bounded by one, with
`f t - f s = ∫ u in (s, t], h u dv` for all `s ≤ t`. The function `v` can be unbounded, and the
order need not have a least element. -/
theorem exists_setIntegral_Ioc_stieltjesMeasureOfMono_eq_sub (hF : HasRNP F)
    (hv_rc : IsRightContinuous v) (hfv : ∀ s t, s ≤ t → ‖f t - f s‖ ≤ v t - v s) :
    ∃ h : ι → F, StronglyMeasurable h ∧ (∀ t, ‖h t‖ ≤ 1) ∧
      ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s := by
  have := hF.completeSpace
  cases isEmpty_or_nonempty ι
  · exact ⟨0, stronglyMeasurable_zero, isEmptyElim, isEmptyElim⟩
  obtain ⟨a, ham, ha⟩ := exists_seq_antitone_tendsto_atTop_atBot ι
  obtain ⟨b, hbm, hb⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  choose h hm h1 hint using fun n ↦
    hF.exists_setIntegral_Ioc_eq_sub_of_mem_Icc hv_rc hfv (a n) (b n)
  have hi (n : ℕ) (s t : ι) : IntegrableOn (h n) (Ioc s t) (stieltjesMeasureOfMono v) :=
    .of_bound (stieltjesMeasureOfMono_Ioc_ne_top _ _ _).lt_top (hm n).aestronglyMeasurable 1
      (.of_forall (h1 n))
  -- The densities on two of the intervals agree almost everywhere on the smaller one.
  have key : ∀ᵐ t ∂stieltjesMeasureOfMono v, ∀ n m, n ≤ m →
      t ∈ Ioc (a n) (b n) → h m t = h n t := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ ?_
    by_cases hnm : n ≤ m
    · have := ae_eq_on_Iic_of_forall_setIntegral_Ioc_eq
        (μ := (stieltjesMeasureOfMono v).restrict (Ioi (a n))) (b := b n)
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self
          (stieltjesMeasureOfMono_botSet v))
        (fun s ↦ (hi m s (b n)).mono_measure Measure.restrict_le_self)
        (fun s ↦ (hi n s (b n)).mono_measure Measure.restrict_le_self) fun s t _ ht ↦ by
          rw [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi]
          rcases le_total t (s ⊔ a n) with hts | hst
          · simp [Ioc_eq_empty_of_le hts]
          · rw [hint m _ t ((ham hnm).trans le_sup_right) hst (ht.trans (hbm hnm)),
              hint n _ t le_sup_right hst ht]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 this] with t ht _ hab
        using ht hab.1 hab.2
    · exact .of_forall fun t h ↦ absurd h hnm
  set g : ι → F := fun t ↦ limUnder atTop (h · t)
  have hg : StronglyMeasurable g := StronglyMeasurable.limUnder hm
  refine ⟨fun t ↦ if ‖g t‖ ≤ 1 then g t else 0,
    .ite (measurableSet_le hg.norm.measurable measurable_const) hg stronglyMeasurable_zero,
    fun t ↦ by dsimp only; split_ifs with ht <;> simp [ht], fun s t hst ↦ ?_⟩
  obtain ⟨n, has, htb⟩ := ((ha.eventually_le_atBot s).and (hb.eventually_ge_atTop t)).exists
  rw [← hint n s t has hst htb]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [key] with u hu hust
  have hgu : g u = h n u := (tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono
    fun m hm ↦ (hu n m hm (Ioc_subset_Ioc has htb hust)).symm).limUnder_eq
  rw [hgu, ite_eq_left (h1 n u)]

end Existence

section Limit

variable {ι F α : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → F} {v : ι → ℝ} {l : Filter α}

/-- **The density as a limit of difference quotients.** On a conditionally complete linear order
with a second-countable order topology, let `v` be right-continuous, and let `f` take values in a
space with the Radon–Nikodým property, with `‖f t - f s‖ ≤ v t - v s` for `s ≤ t`, so that `v` is
nondecreasing. Let `p n t` be times approximating `t` along a filter. Assume that `p n t` is
eventually the immediate predecessor of `t` if there is one, and that it converges to `t` strictly
from the left if `t` is not minimal and has no predecessor. Nothing is assumed at the initial time,
if there is one. Examples are the left steps of `t` along finite sets of times which fill the time
axis, and on `ℝ≥0` the backward shifts `t - ε n`, with `ε n > 0` converging to `0`.

If `g t` is the limit of `(v t - v (p n t))⁻¹ • (f t - f (p n t))` whenever this limit exists and
has norm at most one, then `f t - f s = ∫ u in (s, t], g u dv` for all `s ≤ t`. The value of `g` at
the other times is not constrained: they form a null set for `dv`. -/
theorem setIntegral_Ioc_eq_sub_of_tendsto_inv_smul_sub (hF : HasRNP F)
    (hv_rc : IsRightContinuous v) (hfv : ∀ s t, s ≤ t → ‖f t - f s‖ ≤ v t - v s)
    {p : α → ι → ι} (hp : ∀ q t, q ⋖ t → ∀ᶠ n in l, p n t = q)
    (hp' : ∀ t, ¬ IsMin t → (∀ q, ¬ q ⋖ t) → Tendsto (p · t) l (𝓝[<] t))
    {g : ι → F} (hg : ∀ t c, ‖c‖ ≤ 1 →
      Tendsto (fun n ↦ (v t - v (p n t))⁻¹ • (f t - f (p n t))) l (𝓝 c) → g t = c)
    {s t : ι} (hst : s ≤ t) :
    ∫ u in Ioc s t, g u ∂stieltjesMeasureOfMono v = f t - f s := by
  have := hF.completeSpace
  have hv := monotone_of_norm_sub_le hfv
  obtain ⟨h, hm, h1, hint⟩ := hF.exists_setIntegral_Ioc_stieltjesMeasureOfMono_eq_sub hv_rc hfv
  have hloc : LocallyIntegrable h (stieltjesMeasureOfMono v) :=
    (memLp_top_of_bound hm.aestronglyMeasurable 1 (.of_forall h1)).locallyIntegrable le_top
  rw [← hint s t hst]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hv.ae_tendsto_inv_smul_sub_nhdsLT hv_rc hloc hint,
    hv.ae_inv_smul_sub_eq_of_covBy hv_rc fun q t hq ↦ hint q t hq.le] with u hu hup hus
  refine hg u _ (h1 u) ?_
  by_cases hcov : ∃ q, q ⋖ u
  · obtain ⟨q, hq⟩ := hcov
    refine tendsto_const_nhds.congr' ((hp q u hq).mono fun n hn ↦ ?_)
    simp only [hn, hup q hq]
  · exact hu.comp (hp' u hus.1.not_isMin (not_exists.1 hcov))

end Limit

end HasRNP

end TauCeti
