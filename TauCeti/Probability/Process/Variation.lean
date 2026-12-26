/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.StopIndicator
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.Order.WithBot
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination
import TauCeti.Topology.EMetricSpace.BoundedVariation.LeftApproximation
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous
import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# The variation process of a stochastic process

For a process `X` indexed by a linear order and a starting time `a`, the variation process
`TauCeti.variationProcess X a` is the real process whose value at time `t ≥ a` is the variation of
the path of `X` on `[a, t]` when that variation is finite, and `0` when it is infinite. When the
paths have locally bounded variation it is nondecreasing, its increments are the variations of the
path between two times and dominate the increments of the path, it has the same total variation as
`X`, and it is right-continuous (continuous) when the paths of `X` are. Stopping commutes with
taking the variation process from the initial time (`TauCeti.variationProcess_stopIndicator`), and
preserves locally bounded variation of the paths (`LocallyBoundedVariationOn.stopIndicator`).
If the variation process is at most `c` before a time `t`, then its value at `t` is bounded in terms
of `c` and of the increment of the path between times `⊥` and `t`
(`LocallyBoundedVariationOn.variationProcess_bot_le_of_forall_lt`).

Let the time index be second-countable with its order topology, and let `X` be strongly adapted with
paths that are right-continuous on the set of times where the variation is taken. Taking the
variation does not introduce future information, for the raw filtration:

* for every starting time `a`, the extended variation on `[a, t]` is strongly adapted
  (`MeasureTheory.StronglyAdapted.eVariationOn_Icc`);
* the real variation process from `a` is measurable at every time `t ≥ a` with respect to the
  information at time `t` (`MeasureTheory.StronglyAdapted.measurable_variationProcess`). Before `a`
  it depends on the path up to `a`, so strong adaptedness is proved only for the process starting
  at `⊥`, on an index with a least element (`MeasureTheory.StronglyAdapted.variationProcess`).

This right continuity is required for every path; an arbitrary modification on a null set need not
remain adapted to an incomplete filtration.

On `ℝ≥0`, if the paths are continuous with locally bounded variation, the variation process is
moreover predictable, and a real process decomposes, after subtracting its initial value, as the
difference of two continuous increasing predictable processes starting at zero. Their sum is the
accumulated variation. The construction uses Mathlib's `variationOnFromTo.add_self_monotoneOn` and
`variationOnFromTo.sub_self_monotoneOn`.

## References

* Philip Protter, *Stochastic Integration and Differential Equations*, second edition, Chapter I.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §23.2.

## Provenance

The definition of `variationProcess` follows brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/VariationProcess.lean` by Yongxi Lin. No code was copied from
that file. The statement and the case analysis of `variationProcess_stopIndicator` are adapted from
`BrownianMotion/FiniteVariation/Process.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne.
`eVariationOn_le_eVariationOn_variationProcess` is adapted from the declaration of the same name in
`BrownianMotion/Semimartingale/Special.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section VariationProcess

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E] {X : ι → Ω → E} {a t : ι} {ω : Ω}

/-- The variation process of `X` from the starting time `a`: at a time `t ≥ a`, its value is the
variation of the path of `X` on `[a, t]`, as a real number, and at a time `t ≤ a` it is minus the
variation on `[t, a]`. When that variation is infinite, the value is `0`. -/
noncomputable def variationProcess (X : ι → Ω → E) (a : ι) : ι → Ω → ℝ :=
  fun t ω ↦ variationOnFromTo (X · ω) univ a t

/-- The variation process is the signed variation `variationOnFromTo` of the paths, which is `0`
between two times where the variation is infinite. -/
theorem variationProcess_apply (X : ι → Ω → E) (a t : ι) (ω : Ω) :
    variationProcess X a t ω = variationOnFromTo (X · ω) univ a t := (rfl)

/-- After the starting time, the variation process is the accumulated variation of the path if it is
finite, and `0` otherwise. -/
theorem variationProcess_of_le (h : a ≤ t) :
    variationProcess X a t ω = (eVariationOn (X · ω) (Icc a t)).toReal := by
  rw [variationProcess_apply, variationOnFromTo.eq_of_le _ _ h, univ_inter]

/-- Before the starting time, the variation process is minus the variation of the path between the
current time and the starting time if it is finite, and `0` otherwise. -/
theorem variationProcess_of_ge (h : t ≤ a) :
    variationProcess X a t ω = -(eVariationOn (X · ω) (Icc t a)).toReal := by
  rw [variationProcess_apply, variationOnFromTo.eq_of_ge _ _ h, univ_inter]

/-- The variation process from the initial time is the variation of the path up to the current time
if it is finite, and `0` otherwise. -/
theorem variationProcess_bot_apply [OrderBot ι] (X : ι → Ω → E) (t : ι) (ω : Ω) :
    variationProcess X ⊥ t ω = (eVariationOn (X · ω) (Iic t)).toReal := by
  rw [variationProcess_of_le bot_le, Icc_bot]

/-- The variation process vanishes at the starting time. -/
@[simp]
theorem variationProcess_self (X : ι → Ω → E) (a : ι) : variationProcess X a a = 0 := by
  ext ω
  exact variationOnFromTo.self _ _ _

/-- The variation process is nonnegative after the starting time. -/
theorem variationProcess_nonneg (h : a ≤ t) : 0 ≤ variationProcess X a t ω :=
  variationOnFromTo.nonneg_of_le _ _ h

/-- The variation process is nonpositive before the starting time. -/
theorem variationProcess_nonpos (h : t ≤ a) : variationProcess X a t ω ≤ 0 :=
  variationOnFromTo.nonpos_of_ge _ _ h

/-- The variation process is bounded by the total variation of the path. -/
theorem ofReal_variationProcess_le (X : ι → Ω → E) (a t : ι) (ω : Ω) :
    ENNReal.ofReal (variationProcess X a t ω) ≤ eVariationOn (X · ω) univ := by
  rcases le_total a t with h | h
  · rw [variationProcess_of_le h]
    exact ENNReal.ofReal_toReal_le.trans (eVariationOn.mono _ (subset_univ _))
  · rw [ENNReal.ofReal_of_nonpos (variationProcess_nonpos h)]
    exact zero_le

/-- The variation process of a nondecreasing real path is its increment from the starting time. -/
theorem _root_.Monotone.variationProcess_eq_sub {X : ι → Ω → ℝ} (hX : Monotone (X · ω)) (a t : ι) :
    variationProcess X a t ω = X t ω - X a ω := by
  rcases le_total a t with h | h
  · rw [variationProcess_of_le h, ← univ_inter (Icc a t),
      (hX.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _),
      ENNReal.toReal_ofReal (sub_nonneg.2 (hX h))]
  · rw [variationProcess_of_ge h, ← univ_inter (Icc t a),
      (hX.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _),
      ENNReal.toReal_ofReal (sub_nonneg.2 (hX h)), neg_sub]

/-- Stopping commutes with taking the variation process from the initial time. -/
theorem variationProcess_stopIndicator [OrderBot ι] [Zero E] (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    variationProcess (stopIndicator τ X) ⊥ = stopIndicator τ (variationProcess X ⊥) := by
  ext t ω
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · simp only [variationProcess_bot_apply, stopIndicator_apply_of_eq_bot h]
    rw [(eVariationOn.eq_zero_iff _).2 fun _ _ _ _ ↦ edist_self _,
      ENNReal.toReal_zero]
  let φ (s : ι) : ι := (min (s : WithTop ι) (τ ω)).untopA
  have hφ : Monotone φ := (τ ω).monotone_untopA_min_coe
  have himage : φ '' Iic t = Iic (φ t) := by
    refine hφ.image_Iic_subset.antisymm fun s hs ↦ ?_
    have hs' := le_min_iff.1 ((WithTop.le_untopA_iff
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))).1 hs)
    refine ⟨s, WithTop.coe_le_coe.1 hs'.1, ?_⟩
    simp only [φ, min_eq_left hs'.2, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  simp only [stopIndicator_apply, h, ↓reduceIte, variationProcess_bot_apply]
  rw [← himage, ← eVariationOn.comp_eq_of_monotoneOn (X · ω) φ (hφ.monotoneOn _)]
  rfl

end VariationProcess

end TauCeti

namespace LocallyBoundedVariationOn

open TauCeti

variable {ι Ω E : Type*} [LinearOrder ι]

section WeakPseudoEMetricSpace

variable [TopologicalSpace E] [WeakPseudoEMetricSpace E] {X : ι → Ω → E} {s t : ι} {ω : Ω}

/-- If a path of `X` has locally bounded variation, so does the same path of `stopIndicator τ X`,
for every random time `τ`. -/
protected theorem stopIndicator [OrderBot ι] [Zero E] {τ : Ω → WithTop ι}
    (hX : LocallyBoundedVariationOn (X · ω) univ) :
    LocallyBoundedVariationOn (MeasureTheory.stopIndicator τ X · ω) univ :=
  prop_stopIndicator_of_prop (p := (LocallyBoundedVariationOn · univ))
    (fun _ _ _ _ ↦ (eVariationOn.constant_on (subsingleton_of_forall_eq 0 (by simp))).trans_ne
      ENNReal.zero_ne_top)
    (fun _ u _ hf ↦ hf.comp_min_const u) hX

/-- The variation process of a path of locally bounded variation is nondecreasing. -/
theorem monotone_variationProcess (hX : LocallyBoundedVariationOn (X · ω) univ) (a : ι) :
    Monotone (variationProcess X a · ω) :=
  monotoneOn_univ.1 (variationOnFromTo.monotoneOn hX (mem_univ a))

/-- For a path of locally bounded variation, the increment from `s` to `t` of the variation process
does not depend on the starting time: it is the value at `t` of the variation process from `s`. -/
theorem variationProcess_sub_variationProcess (hX : LocallyBoundedVariationOn (X · ω) univ)
    (a s t : ι) :
    variationProcess X a t ω - variationProcess X a s ω = variationProcess X s t ω :=
  variationOnFromTo.sub_right hX (mem_univ a) (mem_univ t) (mem_univ s)

/-- For a path of locally bounded variation, the variation on `[s, t]` is the increment of the
variation process from `s` to `t`. If `t < s`, both sides are `0`. -/
theorem eVariationOn_Icc_eq_ofReal_variationProcess_sub
    (hX : LocallyBoundedVariationOn (X · ω) univ) (a s t : ι) :
    eVariationOn (X · ω) (Icc s t) =
      ENNReal.ofReal (variationProcess X a t ω - variationProcess X a s ω) := by
  rcases lt_or_ge t s with hst | hst
  · rw [eVariationOn.subsingleton _ (subsingleton_Icc_of_ge hst.le),
      ENNReal.ofReal_of_nonpos (sub_nonpos.2 (hX.monotone_variationProcess a hst.le))]
  have hfin := hX s t (mem_univ _) (mem_univ _)
  rw [univ_inter] at hfin
  rw [hX.variationProcess_sub_variationProcess, variationProcess_of_le hst,
    ENNReal.ofReal_toReal hfin]

/-- For a path of locally bounded variation, the increments of the variation process dominate those
of the path. -/
theorem edist_le_ofReal_variationProcess_sub (hX : LocallyBoundedVariationOn (X · ω) univ) (a : ι)
    (hst : s ≤ t) :
    edist (X s ω) (X t ω) ≤
      ENNReal.ofReal (variationProcess X a t ω - variationProcess X a s ω) :=
  hX.edist_le_ofReal_variationOnFromTo_sub (mem_univ a) (mem_univ s) (mem_univ t) hst

/-- For a real path of locally bounded variation, the increments of the variation process bound the
absolute values of those of the path. -/
theorem abs_sub_le_variationProcess_sub {X : ι → Ω → ℝ}
    (hX : LocallyBoundedVariationOn (X · ω) univ) (a : ι) (hst : s ≤ t) :
    |X t ω - X s ω| ≤ variationProcess X a t ω - variationProcess X a s ω :=
  variationOnFromTo.abs_sub_le_sub_of_le hX (mem_univ a) (mem_univ s) (mem_univ t) hst

/-- On every set of times, the variation of a path of locally bounded variation is at most that of
its variation process. -/
theorem eVariationOn_le_eVariationOn_variationProcess
    (hX : LocallyBoundedVariationOn (X · ω) univ) (a : ι) (u : Set ι) :
    eVariationOn (X · ω) u ≤ eVariationOn (variationProcess X a · ω) u := by
  refine eVariationOn.le_of_edist_le fun x _ y _ hxy ↦ ?_
  rw [edist_comm (variationProcess X a x ω),
    Real.edist_eq_ofReal_sub_of_le (hX.monotone_variationProcess a hxy)]
  exact hX.edist_le_ofReal_variationProcess_sub a hxy

/-- The variation process of a path of locally bounded variation has the same total variation as
the path. -/
theorem eVariationOn_variationProcess (hX : LocallyBoundedVariationOn (X · ω) univ) (a : ι) :
    eVariationOn (variationProcess X a · ω) univ = eVariationOn (X · ω) univ := by
  rw [eVariationOn.eq_biSup_inter_Icc, eVariationOn.eq_biSup_inter_Icc]
  refine iSup_congr fun p ↦ iSup_congr fun _ ↦ ?_
  rw [((hX.monotone_variationProcess a).monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _),
    univ_inter, hX.eVariationOn_Icc_eq_ofReal_variationProcess_sub a]

end WeakPseudoEMetricSpace

/-- If the variation process of a path of locally bounded variation is at most `c` strictly before a
time `t`, then at time `t` it is at most `2 * c` plus the distance between the values of the path at
times `⊥` and `t`. The path may jump at time `t`, so no bound in terms of `c` alone is possible. -/
theorem variationProcess_bot_le_of_forall_lt [OrderBot ι] [PseudoMetricSpace E] {X : ι → Ω → E}
    {ω : Ω} {t : ι} {c : ℝ} (hX : LocallyBoundedVariationOn (X · ω) univ) (hc : 0 ≤ c)
    (h : ∀ s < t, variationProcess X ⊥ s ω ≤ c) :
    variationProcess X ⊥ t ω ≤ 2 * c + dist (X ⊥ ω) (X t ω) := by
  have hV (s : ι) :
      eVariationOn (X · ω) (univ ∩ Iic s) = ENNReal.ofReal (variationProcess X ⊥ s ω) := by
    rw [univ_inter, ← Icc_bot, hX.eVariationOn_Icc_eq_ofReal_variationProcess_sub ⊥,
      variationProcess_self, Pi.zero_apply, sub_zero]
  by_contra! hlt
  have hlt' : ENNReal.ofReal (2 * c + dist (X ⊥ ω) (X t ω)) <
      eVariationOn (X · ω) (univ ∩ Iic t) := by
    rw [hV]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hlt
  obtain ⟨s, hs, hst⟩ := eVariationOn.exists_lt_inter_Iic_add_edist hlt'
  refine hst.not_ge ?_
  have hedist : edist (X ⊥ ω) (X s ω) ≤ ENNReal.ofReal c := by
    refine (hX.edist_le_ofReal_variationProcess_sub ⊥ bot_le).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa using h s hs.2
  calc eVariationOn (X · ω) (univ ∩ Iic s) + edist (X s ω) (X t ω)
      ≤ ENNReal.ofReal c + (ENNReal.ofReal c + edist (X ⊥ ω) (X t ω)) := by
        rw [hV]
        gcongr
        · exact h s hs.2
        · exact (edist_triangle_left _ _ _).trans (by gcongr)
    _ = ENNReal.ofReal (2 * c + dist (X ⊥ ω) (X t ω)) := by
        rw [edist_dist, ← add_assoc, ← ENNReal.ofReal_add hc hc,
          ← ENNReal.ofReal_add (by positivity) dist_nonneg, two_mul]

variable [PseudoEMetricSpace E] [TopologicalSpace ι] [OrderTopology ι] {X : ι → Ω → E} {ω : Ω}

/-- If a path of locally bounded variation is right-continuous, so is its variation process. -/
theorem isRightContinuous_variationProcess
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hc : IsRightContinuous (X · ω)) (a : ι) :
    IsRightContinuous (variationProcess X a · ω) :=
  hX.isRightContinuous_variationOnFromTo hc a

/-- If a path of locally bounded variation is continuous, so is its variation process. -/
theorem continuous_variationProcess
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hc : Continuous (X · ω)) (a : ι) :
    Continuous (variationProcess X a · ω) :=
  continuousOn_univ.1 fun t _ ↦
    (hX.continuousWithinAt_variationOnFromTo_iff (mem_univ a) (mem_univ t)).2
      hc.continuousWithinAt

end LocallyBoundedVariationOn

namespace MeasureTheory.StronglyAdapted

section Variation

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {m : MeasurableSpace Ω} {ℱ : Filtration ι m}
  [PseudoEMetricSpace E] {X : ι → Ω → E}

/-- The extended variation accumulated from time `a` by a strongly adapted process whose paths are
right-continuous on `[a, ∞)` is strongly adapted, without any finiteness assumption on the
variation. -/
theorem eVariationOn_Icc (hX : StronglyAdapted ℱ X) {a : ι}
    (hc : ∀ ω, IsRightContinuousOn (X · ω) (Ici a)) :
    StronglyAdapted ℱ fun t ω ↦ eVariationOn (X · ω) (Icc a t) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (TauCeti.measurable_eVariationOn_of_isRightContinuousOn
    (fun _ (hs : _ ∈ Icc a t) ↦ hX.stronglyMeasurable_le hs.2)
    fun ω ↦ (hc ω).mono Icc_subset_Ici_self).stronglyMeasurable

/-- The variation process from any starting time `a` of a strongly adapted process is measurable at
a time `t ≥ a` with respect to the information at time `t`, when the paths are right-continuous on
`[a, t]`. -/
theorem measurable_variationProcess (hX : StronglyAdapted ℱ X) {a t : ι}
    (hc : ∀ ω, IsRightContinuousOn (X · ω) (Icc a t)) (h : a ≤ t) :
    Measurable[ℱ t] (TauCeti.variationProcess X a t) := by
  let : MeasurableSpace Ω := ℱ t
  simpa only [← TauCeti.variationProcess_of_le (X := X) h] using
    (TauCeti.measurable_eVariationOn_of_isRightContinuousOn
      (fun _ (hs : _ ∈ Icc a t) ↦ hX.stronglyMeasurable_le hs.2) hc).ennreal_toReal

/-- The variation process from the initial time of a strongly adapted process with right-continuous
paths is strongly adapted. For paths of locally bounded variation its values are the finite
variations of the path, not an infinite-value fallback. -/
theorem variationProcess [OrderBot ι] (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) :
    StronglyAdapted ℱ (TauCeti.variationProcess X ⊥) :=
  fun _ ↦ (hX.measurable_variationProcess (fun ω ↦ (hc ω).isRightContinuousOn)
    bot_le).stronglyMeasurable

/-- The variation process, starting at time zero, of a continuous strongly adapted process with
locally bounded variation is predictable on the original filtration. No usual-conditions hypothesis
is needed. -/
theorem isStronglyPredictable_variationProcess {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (X · ω))
    (hv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) :
    IsStronglyPredictable ℱ (TauCeti.variationProcess X 0) :=
  (hX.variationProcess fun ω ↦ (hc ω).isRightContinuous).isStronglyPredictable_of_continuous
    fun ω ↦ (hv ω).continuous_variationProcess (hc ω) 0

end Variation

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → ℝ}

/-- The positive and negative variation parts of a continuous adapted locally BV process can
be chosen continuously and predictably on its raw filtration. Both start at zero; their sum
is the accumulated variation, and their difference is the process minus its initial value. -/
theorem exists_stieltjesFunction_sub_stieltjesFunction (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t => X t ω))
    (hv : ∀ ω, LocallyBoundedVariationOn (fun t => X t ω) univ) :
    ∃ p q : Ω → StieltjesFunction ℝ≥0,
      (∀ ω, Continuous (p ω)) ∧ (∀ ω, Continuous (q ω)) ∧
      IsStronglyPredictable ℱ (fun t ω => p ω t) ∧
      IsStronglyPredictable ℱ (fun t ω => q ω t) ∧
      (∀ ω, p ω 0 = 0 ∧ q ω 0 = 0) ∧
      (∀ t ω, X t ω - X 0 ω = p ω t - q ω t) ∧
      ∀ t ω, p ω t + q ω t = TauCeti.variationProcess X 0 t ω := by
  let V := TauCeti.variationProcess X 0
  have hVc (ω) : Continuous (fun t => V t ω) :=
    (hv ω).continuous_variationProcess (hc ω) 0
  -- The canonical signed-variation parts preserve adaptation, unlike arbitrary pathwise choices.
  have hpc (ω) : Continuous (fun t => (V t ω + X t ω - X 0 ω) / 2) :=
    (((hVc ω).add (hc ω)).sub continuous_const).div_const 2
  have hqc (ω) : Continuous (fun t => (V t ω - X t ω + X 0 ω) / 2) :=
    (((hVc ω).sub (hc ω)).add continuous_const).div_const 2
  let p : Ω → StieltjesFunction ℝ≥0 := fun ω =>
    { toFun := fun t => (V t ω + X t ω - X 0 ω) / 2
      mono' := fun s t hst => by
        have h := variationOnFromTo.add_self_monotoneOn (hv ω) (mem_univ 0)
          (mem_univ s) (mem_univ t) hst
        dsimp only [Pi.add_apply] at h
        simp only [V, TauCeti.variationProcess_apply]
        linarith
      right_continuous' := fun _ => (hpc ω).continuousAt.continuousWithinAt }
  let q : Ω → StieltjesFunction ℝ≥0 := fun ω =>
    { toFun := fun t => (V t ω - X t ω + X 0 ω) / 2
      mono' := fun s t hst => by
        have h := variationOnFromTo.sub_self_monotoneOn (hv ω) (mem_univ 0)
          (mem_univ s) (mem_univ t) hst
        dsimp only [Pi.sub_apply] at h
        simp only [V, TauCeti.variationProcess_apply]
        linarith
      right_continuous' := fun _ => (hqc ω).continuousAt.continuousWithinAt }
  -- Transfer the fixed-time variation measurability to the parts, then use their continuity.
  have hVa : StronglyAdapted ℱ V := hX.variationProcess fun ω => (hc ω).isRightContinuous
  have hp : StronglyAdapted ℱ (fun t ω => p ω t) := fun t =>
    ((((hVa t).add (hX t)).sub ((hX 0).mono (ℱ.mono (bot_le : 0 ≤ t)))).measurable.div_const
      2).stronglyMeasurable
  have hq : StronglyAdapted ℱ (fun t ω => q ω t) := fun t =>
    ((((hVa t).sub (hX t)).add ((hX 0).mono (ℱ.mono (bot_le : 0 ≤ t)))).measurable.div_const
      2).stronglyMeasurable
  have hpa (ω t) : p ω t = (V t ω + X t ω - X 0 ω) / 2 := rfl
  have hqa (ω t) : q ω t = (V t ω - X t ω + X 0 ω) / 2 := rfl
  refine ⟨p, q, hpc, hqc, hp.isStronglyPredictable_of_continuous hpc,
    hq.isStronglyPredictable_of_continuous hqc, ?_, ?_, ?_⟩
  · intro ω
    simp [hpa, hqa, V]
  · intro t ω
    rw [hpa, hqa]
    ring
  · intro t ω
    rw [hpa, hqa]
    simp only [V]
    ring

end MeasureTheory.StronglyAdapted
