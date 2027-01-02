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
import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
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
If the variation process is at most `c ≥ 0` before a time `t`, then its value at `t` is bounded in
terms of `c` and of the increment of the path between times `⊥` and `t`
(`TauCeti.variationProcess_bot_le_of_forall_lt`).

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
remain adapted to an incomplete filtration. Without a filtration, but still with a second-countable
order topology on the time index, `variationProcess X a t` is measurable for all `a` and `t` if the
values of `X` between `a` and `t` are strongly measurable and the paths are right-continuous there
(`TauCeti.measurable_variationProcess`).

A real process `A` on an index with a least element has a positive and a negative variation process,
`TauCeti.posVariationProcess A = (Var(A) + (A - A_⊥)) / 2` and
`TauCeti.negVariationProcess A = (Var(A) - (A - A_⊥)) / 2`. They vanish at `⊥`, their difference is
`A - A_⊥` and their sum is `Var(A)`. On a path of locally bounded variation they are nondecreasing,
nonnegative and at most `Var(A)`, and they inherit the right continuity (continuity) of the path; a
right-continuous path makes them Stieltjes functions
(`LocallyBoundedVariationOn.posVariationStieltjesFunction`,
`LocallyBoundedVariationOn.negVariationStieltjesFunction`). They are strongly adapted when `A` is
strongly adapted with right-continuous paths, and stopping commutes with both.

If the paths are continuous with locally bounded variation and their values at `s` and `t` are at
distance zero whenever `t` covers `s`, a condition that is void on a densely ordered index such as
`ℝ≥0`, then the variation process of a strongly adapted process is predictable
(`MeasureTheory.StronglyAdapted.isStronglyPredictable_variationProcess`), and so are the positive
and negative variation processes of a real one. Continuity alone is not enough: on `ℕ` every path is
continuous, and an adapted process need not be predictable.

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
The definitions of `posVariationProcess` and `negVariationProcess`, and the statements and proofs of
their algebraic, order, right-continuity, adaptedness and stopping properties, are adapted from
`BrownianMotion/Compensator/Basic.lean`, and those of
`MeasureTheory.IsStronglyPredictable.posVariationProcess` and its negative counterpart from
`BrownianMotion/Compensator/PredictableVariation.lean`, both Copyright (c) 2026 Rémy Degenne, by
Rémy Degenne.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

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

/-- If the values of a path at a time `s` and at a time `t` covering it are at distance zero, in
particular if they are equal, then its variation process takes the same value at `s` and `t`. This
holds without any assumption on the variation of the path. -/
theorem _root_.CovBy.variationProcess_eq {s : ι} (hst : s ⋖ t) (h : edist (X s ω) (X t ω) = 0)
    (a : ι) :
    variationProcess X a t ω = variationProcess X a s ω := by
  have h0 : eVariationOn (X · ω) (univ ∩ Icc s t) = 0 := by
    rw [univ_inter, hst.Icc_eq, eVariationOn.pair, h]
  rcases le_or_gt a s with has | hsa
  · rw [variationProcess_of_le (has.trans hst.le), variationProcess_of_le has,
      ← univ_inter (Icc a t), ← eVariationOn.Icc_add_Icc _ has hst.le (mem_univ s), h0, add_zero,
      univ_inter]
  · have hta : t ≤ a := hst.ge_of_gt hsa
    rw [variationProcess_of_ge hta, variationProcess_of_ge hsa.le,
      ← univ_inter (Icc s a), ← eVariationOn.Icc_add_Icc _ hst.le hta (mem_univ t), h0, zero_add,
      univ_inter]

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

/-- A process and its negative have the same variation process. -/
@[simp]
theorem variationProcess_neg {E : Type*} [AddGroup E] [PseudoEMetricSpace E]
    [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E] (X : ι → Ω → E) (a : ι) :
    variationProcess (-X) a = variationProcess X a := by
  ext t ω
  have h (u : Set ι) : eVariationOn (fun s ↦ (-X) s ω) u = eVariationOn (X · ω) u :=
    eVariationOn.neg (f := (X · ω))
  rcases le_total a t with hat | hta
  · rw [variationProcess_of_le hat, variationProcess_of_le hat, h]
  · rw [variationProcess_of_ge hta, variationProcess_of_ge hta, h]

/-- Stopping commutes with taking the variation process from the initial time. -/
theorem variationProcess_stopIndicator [OrderBot ι] [Zero E] (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    variationProcess (stopIndicator τ X) ⊥ = stopIndicator τ (variationProcess X ⊥) := by
  ext t ω
  rw [variationProcess_bot_apply, eVariationOn_stopIndicator τ X ω (IsLowerSet.Iic t)]
  rcases stopIndicator_path_cases τ (variationProcess X ⊥) ω with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨a, h, hp⟩ <;>
    rw [congrFun hp t, h]
  · rw [eVariationOn.subsingleton, ENNReal.toReal_zero, Pi.zero_apply]
    exact subsingleton_singleton.anti fun s hs ↦ (by simpa using hs.2 : s = ⊥)
  · simp [variationProcess_bot_apply]
  · simp only [WithTop.coe_le_coe, Iic_def, Iic_inter_Iic, variationProcess_bot_apply]

end VariationProcess

/-- Let `c` be nonnegative. If the variation process of a path is at most `c` strictly before a
time `t`, then at time `t` it is at most `2 * c` plus the distance between the values of the path at
times `⊥` and `t`. The path may jump at time `t`, so no bound in terms of `c` alone is possible. The
variation of the path may be infinite. -/
theorem variationProcess_bot_le_of_forall_lt {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [PseudoMetricSpace E] {X : ι → Ω → E} {ω : Ω} {t : ι} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s < t, variationProcess X ⊥ s ω ≤ c) :
    variationProcess X ⊥ t ω ≤ 2 * c + dist (X ⊥ ω) (X t ω) := by
  rw [variationProcess_bot_apply]
  -- If the variation up to time `t` is infinite, then the left side is `0`.
  by_cases htop : eVariationOn (X · ω) (Iic t) = ∞
  · rw [htop, ENNReal.toReal_top]
    positivity
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hV (s : ι) (hs : s < t) : eVariationOn (X · ω) (Iic s) ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top htop
      (eVariationOn.mono _ (Iic_subset_Iic.2 hs.le))), ← variationProcess_bot_apply]
    exact ENNReal.ofReal_le_ofReal (h s hs)
  have hle := eVariationOn.inter_Iic_le_add_of_edist_le (s := univ) (x := t)
    (C := ENNReal.ofReal c + edist (X ⊥ ω) (X t ω))
    (fun s hs ↦ (univ_inter (Iic s)).symm ▸ hV s hs.2) fun s hs ↦
      (edist_triangle_left _ _ (X ⊥ ω)).trans <| add_le_add_left
        ((eVariationOn.edist_le (X · ω) bot_le self_mem_Iic).trans (hV s hs.2)) _
  rw [univ_inter] at hle
  refine hle.trans_eq ?_
  rw [edist_dist, ← add_assoc, ← ENNReal.ofReal_add hc hc,
    ← ENNReal.ofReal_add (by positivity) dist_nonneg, two_mul]

section VariationParts

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {A : ι → Ω → ℝ} {ω : Ω}

/-- The positive variation process `A⁺ = (Var(A) + (A - A_⊥)) / 2` of a real process `A`, where
`Var(A)` is the variation process of `A` from the initial time. On a path of locally bounded
variation it accumulates the increases of the path. -/
noncomputable def posVariationProcess (A : ι → Ω → ℝ) : ι → Ω → ℝ :=
  fun t ω ↦ (variationProcess A ⊥ t ω + (A t ω - A ⊥ ω)) / 2

/-- The negative variation process `A⁻ = (Var(A) - (A - A_⊥)) / 2` of a real process `A`, where
`Var(A)` is the variation process of `A` from the initial time. On a path of locally bounded
variation it accumulates the decreases of the path. -/
noncomputable def negVariationProcess (A : ι → Ω → ℝ) : ι → Ω → ℝ :=
  fun t ω ↦ (variationProcess A ⊥ t ω - (A t ω - A ⊥ ω)) / 2

/-- The value of the positive variation process. -/
theorem posVariationProcess_apply (A : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    posVariationProcess A t ω = (variationProcess A ⊥ t ω + (A t ω - A ⊥ ω)) / 2 := (rfl)

/-- The value of the negative variation process. -/
theorem negVariationProcess_apply (A : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    negVariationProcess A t ω = (variationProcess A ⊥ t ω - (A t ω - A ⊥ ω)) / 2 := (rfl)

/-- The positive variation process vanishes at the initial time. -/
@[simp]
theorem posVariationProcess_bot (A : ι → Ω → ℝ) : posVariationProcess A ⊥ = 0 := by
  ext ω
  simp [posVariationProcess_apply]

/-- The negative variation process vanishes at the initial time. -/
@[simp]
theorem negVariationProcess_bot (A : ι → Ω → ℝ) : negVariationProcess A ⊥ = 0 := by
  ext ω
  simp [negVariationProcess_apply]

/-- The difference of the positive and negative variation processes is the process minus its initial
value. This holds without any assumption on the paths. -/
theorem posVariationProcess_sub_negVariationProcess (A : ι → Ω → ℝ) :
    posVariationProcess A - negVariationProcess A = A - fun _ ↦ A ⊥ := by
  ext t ω
  simp only [Pi.sub_apply, posVariationProcess_apply, negVariationProcess_apply]
  ring

/-- The sum of the positive and negative variation processes is the variation process. This holds
without any assumption on the paths. -/
theorem posVariationProcess_add_negVariationProcess (A : ι → Ω → ℝ) :
    posVariationProcess A + negVariationProcess A = variationProcess A ⊥ := by
  ext t ω
  simp only [Pi.add_apply, posVariationProcess_apply, negVariationProcess_apply]
  ring

/-- The positive variation process of `-A` is the negative variation process of `A`. -/
@[simp]
theorem posVariationProcess_neg (A : ι → Ω → ℝ) :
    posVariationProcess (-A) = negVariationProcess A := by
  ext t ω
  simp only [posVariationProcess_apply, negVariationProcess_apply, variationProcess_neg,
    Pi.neg_apply]
  ring

/-- The negative variation process of `-A` is the positive variation process of `A`. -/
@[simp]
theorem negVariationProcess_neg (A : ι → Ω → ℝ) :
    negVariationProcess (-A) = posVariationProcess A := by
  rw [← posVariationProcess_neg, neg_neg]

/-- The positive variation process of a nondecreasing path is its increment from the initial
time. -/
theorem _root_.Monotone.posVariationProcess_eq_sub (hA : Monotone (A · ω)) (t : ι) :
    posVariationProcess A t ω = A t ω - A ⊥ ω := by
  rw [posVariationProcess_apply, hA.variationProcess_eq_sub, add_self_div_two]

/-- The negative variation process of a nondecreasing path vanishes. -/
theorem _root_.Monotone.negVariationProcess_eq_zero (hA : Monotone (A · ω)) (t : ι) :
    negVariationProcess A t ω = 0 := by
  rw [negVariationProcess_apply, hA.variationProcess_eq_sub, sub_self, zero_div]

/-- If a path takes the same value at a time `s` and at a time `t` covering it, so does its positive
variation process. This holds without any assumption on the variation of the path. -/
theorem _root_.CovBy.posVariationProcess_eq {s t : ι} (hst : s ⋖ t) (h : A t ω = A s ω) :
    posVariationProcess A t ω = posVariationProcess A s ω := by
  rw [posVariationProcess_apply, posVariationProcess_apply, h,
    hst.variationProcess_eq (by rw [h, edist_self]) ⊥]

/-- If a path takes the same value at a time `s` and at a time `t` covering it, so does its negative
variation process. This holds without any assumption on the variation of the path. -/
theorem _root_.CovBy.negVariationProcess_eq {s t : ι} (hst : s ⋖ t) (h : A t ω = A s ω) :
    negVariationProcess A t ω = negVariationProcess A s ω := by
  rw [negVariationProcess_apply, negVariationProcess_apply, h,
    hst.variationProcess_eq (by rw [h, edist_self]) ⊥]

/-- Stopping commutes with taking the positive variation process. -/
theorem posVariationProcess_stopIndicator (τ : Ω → WithTop ι) (A : ι → Ω → ℝ) :
    posVariationProcess (stopIndicator τ A) = stopIndicator τ (posVariationProcess A) := by
  ext t ω
  rw [posVariationProcess_apply, variationProcess_stopIndicator, stopIndicator_bot]
  by_cases h : ⊥ < τ ω <;> simp [stopIndicator_apply, posVariationProcess_apply, h]

/-- Stopping commutes with taking the negative variation process. -/
theorem negVariationProcess_stopIndicator (τ : Ω → WithTop ι) (A : ι → Ω → ℝ) :
    negVariationProcess (stopIndicator τ A) = stopIndicator τ (negVariationProcess A) := by
  rw [← posVariationProcess_neg, ← posVariationProcess_neg, ← posVariationProcess_stopIndicator,
    stopIndicator_neg]

end VariationParts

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

/-- When `t` covers `s`, the variation process of a path of locally bounded variation increases from
`s` to `t` by the distance between the two values of the path. -/
theorem variationProcess_sub_variationProcess_of_covBy
    (hX : LocallyBoundedVariationOn (X · ω) univ) (a : ι) (hst : s ⋖ t) :
    variationProcess X a t ω - variationProcess X a s ω = (edist (X s ω) (X t ω)).toReal := by
  rw [hX.variationProcess_sub_variationProcess, variationProcess_of_le hst.le, hst.Icc_eq,
    eVariationOn.pair]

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

section VariationParts

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {A : ι → Ω → ℝ} {ω : Ω}

/-- The positive variation process of a path of locally bounded variation is nondecreasing. -/
theorem monotone_posVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ) :
    Monotone (posVariationProcess A · ω) := fun s t hst ↦ by
  have h := variationOnFromTo.add_self_monotoneOn hA (mem_univ ⊥) (mem_univ s) (mem_univ t) hst
  simp only [Pi.add_apply, ← variationProcess_apply] at h
  simp only [posVariationProcess_apply]
  linarith

/-- The negative variation process of a path of locally bounded variation is nondecreasing. -/
theorem monotone_negVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ) :
    Monotone (negVariationProcess A · ω) := fun s t hst ↦ by
  have h := variationOnFromTo.sub_self_monotoneOn hA (mem_univ ⊥) (mem_univ s) (mem_univ t) hst
  simp only [Pi.sub_apply, ← variationProcess_apply] at h
  simp only [negVariationProcess_apply]
  linarith

/-- The positive variation process of a path of locally bounded variation is nonnegative. -/
theorem posVariationProcess_nonneg (hA : LocallyBoundedVariationOn (A · ω) univ) (t : ι) :
    0 ≤ posVariationProcess A t ω := by
  simpa using hA.monotone_posVariationProcess (bot_le (a := t))

/-- The negative variation process of a path of locally bounded variation is nonnegative. -/
theorem negVariationProcess_nonneg (hA : LocallyBoundedVariationOn (A · ω) univ) (t : ι) :
    0 ≤ negVariationProcess A t ω := by
  simpa using hA.monotone_negVariationProcess (bot_le (a := t))

/-- The positive variation process of a path of locally bounded variation is at most its variation
process. -/
theorem posVariationProcess_le_variationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (t : ι) : posVariationProcess A t ω ≤ variationProcess A ⊥ t ω := by
  rw [← posVariationProcess_add_negVariationProcess]
  exact le_add_of_nonneg_right (hA.negVariationProcess_nonneg t)

/-- The negative variation process of a path of locally bounded variation is at most its variation
process. -/
theorem negVariationProcess_le_variationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (t : ι) : negVariationProcess A t ω ≤ variationProcess A ⊥ t ω := by
  rw [← posVariationProcess_add_negVariationProcess]
  exact le_add_of_nonneg_left (hA.posVariationProcess_nonneg t)

variable [TopologicalSpace ι] [OrderTopology ι]

/-- If a path of locally bounded variation is right-continuous, so is its positive variation
process. -/
theorem isRightContinuous_posVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : IsRightContinuous (A · ω)) : IsRightContinuous (posVariationProcess A · ω) := fun t ↦
  ((hA.isRightContinuous_variationProcess hc ⊥ t).add
    ((hc t).sub continuousWithinAt_const)).div_const 2

/-- If a path of locally bounded variation is right-continuous, so is its negative variation
process. -/
theorem isRightContinuous_negVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : IsRightContinuous (A · ω)) : IsRightContinuous (negVariationProcess A · ω) := fun t ↦
  ((hA.isRightContinuous_variationProcess hc ⊥ t).sub
    ((hc t).sub continuousWithinAt_const)).div_const 2

/-- If a path of locally bounded variation is continuous, so is its positive variation process. -/
theorem continuous_posVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : Continuous (A · ω)) : Continuous (posVariationProcess A · ω) :=
  ((hA.continuous_variationProcess hc ⊥).add (hc.sub continuous_const)).div_const 2

/-- If a path of locally bounded variation is continuous, so is its negative variation process. -/
theorem continuous_negVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : Continuous (A · ω)) : Continuous (negVariationProcess A · ω) :=
  ((hA.continuous_variationProcess hc ⊥).sub (hc.sub continuous_const)).div_const 2

/-- The path of the positive variation process, as a Stieltjes function, for a right-continuous path
of locally bounded variation. -/
noncomputable def posVariationStieltjesFunction (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : IsRightContinuous (A · ω)) : StieltjesFunction ι :=
  .ofMonotone hA.monotone_posVariationProcess (hA.isRightContinuous_posVariationProcess hc)

/-- The path of the negative variation process, as a Stieltjes function, for a right-continuous path
of locally bounded variation. -/
noncomputable def negVariationStieltjesFunction (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : IsRightContinuous (A · ω)) : StieltjesFunction ι :=
  .ofMonotone hA.monotone_negVariationProcess (hA.isRightContinuous_negVariationProcess hc)

/-- The values of `posVariationStieltjesFunction` are those of the positive variation process. -/
@[simp]
theorem posVariationStieltjesFunction_apply (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : IsRightContinuous (A · ω)) (t : ι) :
    hA.posVariationStieltjesFunction hc t = posVariationProcess A t ω := by
  rw [posVariationStieltjesFunction, StieltjesFunction.coe_ofMonotone]

/-- The values of `negVariationStieltjesFunction` are those of the negative variation process. -/
@[simp]
theorem negVariationStieltjesFunction_apply (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : IsRightContinuous (A · ω)) (t : ι) :
    hA.negVariationStieltjesFunction hc t = negVariationProcess A t ω := by
  rw [negVariationStieltjesFunction, StieltjesFunction.coe_ofMonotone]

end VariationParts

end LocallyBoundedVariationOn

namespace MeasureTheory.IsStronglyPredictable

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {m : MeasurableSpace Ω} {ℱ : Filtration ι m}
  {A : ι → Ω → ℝ}

/-- If a process and its variation process are predictable, so is its positive variation process. -/
theorem posVariationProcess (hA : IsStronglyPredictable ℱ A)
    (hV : IsStronglyPredictable ℱ (TauCeti.variationProcess A ⊥)) :
    IsStronglyPredictable ℱ (TauCeti.posVariationProcess A) := by
  have hbot := isStronglyPredictable_const_bot (hA.stronglyMeasurable_apply ⊥)
  convert (hV.add (hA.sub hbot)).const_mul 2⁻¹ using 3 with t ω
  rw [TauCeti.posVariationProcess_apply, div_eq_inv_mul]

/-- If a process and its variation process are predictable, so is its negative variation process. -/
theorem negVariationProcess (hA : IsStronglyPredictable ℱ A)
    (hV : IsStronglyPredictable ℱ (TauCeti.variationProcess A ⊥)) :
    IsStronglyPredictable ℱ (TauCeti.negVariationProcess A) := by
  have hbot := isStronglyPredictable_const_bot (hA.stronglyMeasurable_apply ⊥)
  convert (hV.sub (hA.sub hbot)).const_mul 2⁻¹ using 3 with t ω
  rw [TauCeti.negVariationProcess_apply, div_eq_inv_mul]

end MeasureTheory.IsStronglyPredictable

namespace TauCeti

/-- On a time index with a second-countable order topology, the variation process from any starting
time `a` is measurable at every time `t`, before or after `a`, when the values of the process at the
times between `a` and `t` are strongly measurable and its paths are right-continuous on this
interval. The variation may be infinite. -/
theorem measurable_variationProcess {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {X : ι → Ω → E} {a t : ι} (hX : ∀ s ∈ uIcc a t, StronglyMeasurable (X s))
    (hc : ∀ ω, IsRightContinuousOn (X · ω) (uIcc a t)) :
    Measurable (variationProcess X a t) := by
  have h := (measurable_eVariationOn_of_isRightContinuousOn hX hc).ennreal_toReal
  rcases le_total a t with hat | hta
  · simpa only [uIcc_of_le hat, ← variationProcess_of_le (X := X) hat] using h
  · rw [uIcc_of_ge hta] at h
    rw [show variationProcess X a t = _ from funext fun _ ↦ variationProcess_of_ge hta]
    exact h.neg

end TauCeti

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
  rw [← uIcc_of_le h] at hc
  exact TauCeti.measurable_variationProcess
    (fun _ hs ↦ hX.stronglyMeasurable_le (uIcc_of_le h ▸ hs).2) hc

/-- The variation process from the initial time of a strongly adapted process with right-continuous
paths is strongly adapted. For paths of locally bounded variation its values are the finite
variations of the path, not an infinite-value fallback. -/
theorem variationProcess [OrderBot ι] (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) :
    StronglyAdapted ℱ (TauCeti.variationProcess X ⊥) :=
  fun _ ↦ (hX.measurable_variationProcess (fun ω ↦ (hc ω).isRightContinuousOn)
    bot_le).stronglyMeasurable

/-- The variation process from the initial time of a strongly adapted process with continuous paths
of locally bounded variation whose values at `s` and `t` are at distance zero whenever `t` covers
`s` is predictable. The condition on covering times is void when the index is densely ordered. No
condition on the filtration is needed. -/
theorem isStronglyPredictable_variationProcess [OrderBot ι] (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (X · ω)) (hcov : ∀ ω s t, s ⋖ t → edist (X s ω) (X t ω) = 0)
    (hv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) :
    IsStronglyPredictable ℱ (TauCeti.variationProcess X ⊥) :=
  (hX.variationProcess fun ω ↦ (hc ω).isRightContinuous)
    |>.isStronglyPredictable_of_isLeftContinuous_of_covBy
      (fun ω ↦ ((hv ω).continuous_variationProcess (hc ω) ⊥).isLeftContinuous)
      fun ω s t hst ↦ hst.variationProcess_eq (hcov ω s t hst) ⊥

end Variation

section VariationParts

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {A : ι → Ω → ℝ}

/-- The positive variation process of a strongly adapted process with right-continuous paths is
strongly adapted. -/
theorem posVariationProcess (hA : StronglyAdapted ℱ A) (hc : ∀ ω, IsRightContinuous (A · ω)) :
    StronglyAdapted ℱ (TauCeti.posVariationProcess A) := fun t ↦
  ((hA.variationProcess hc t).add ((hA t).sub (hA.stronglyMeasurable_le bot_le))).div
    stronglyMeasurable_const

/-- The negative variation process of a strongly adapted process with right-continuous paths is
strongly adapted. -/
theorem negVariationProcess (hA : StronglyAdapted ℱ A) (hc : ∀ ω, IsRightContinuous (A · ω)) :
    StronglyAdapted ℱ (TauCeti.negVariationProcess A) := fun t ↦
  ((hA.variationProcess hc t).sub ((hA t).sub (hA.stronglyMeasurable_le bot_le))).div
    stronglyMeasurable_const

/-- The positive variation process of a strongly adapted process with continuous paths of locally
bounded variation that take the same value at `s` and `t` whenever `t` covers `s` is predictable.
The condition on covering times is void when the index is densely ordered. -/
theorem isStronglyPredictable_posVariationProcess (hA : StronglyAdapted ℱ A)
    (hc : ∀ ω, Continuous (A · ω)) (hcov : ∀ ω s t, s ⋖ t → A t ω = A s ω)
    (hv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) :
    IsStronglyPredictable ℱ (TauCeti.posVariationProcess A) :=
  (hA.isStronglyPredictable_of_isLeftContinuous_of_covBy (fun ω ↦ (hc ω).isLeftContinuous)
    hcov).posVariationProcess <| hA.isStronglyPredictable_variationProcess hc
      (fun ω s t hst ↦ by rw [hcov ω s t hst, edist_self]) hv

/-- The negative variation process of a strongly adapted process with continuous paths of locally
bounded variation that take the same value at `s` and `t` whenever `t` covers `s` is predictable.
The condition on covering times is void when the index is densely ordered. -/
theorem isStronglyPredictable_negVariationProcess (hA : StronglyAdapted ℱ A)
    (hc : ∀ ω, Continuous (A · ω)) (hcov : ∀ ω s t, s ⋖ t → A t ω = A s ω)
    (hv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) :
    IsStronglyPredictable ℱ (TauCeti.negVariationProcess A) :=
  (hA.isStronglyPredictable_of_isLeftContinuous_of_covBy (fun ω ↦ (hc ω).isLeftContinuous)
    hcov).negVariationProcess <| hA.isStronglyPredictable_variationProcess hc
      (fun ω s t hst ↦ by rw [hcov ω s t hst, edist_self]) hv

end VariationParts

end MeasureTheory.StronglyAdapted
