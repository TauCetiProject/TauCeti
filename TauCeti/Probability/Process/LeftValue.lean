/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.Basic.ENNReal.Real
import TauCeti.Order.Filter.AtTopBot.CompleteLattice
import TauCeti.Topology.Order.LeftRight

/-!
# The left value of a process at a random time

For a real process `A` and a random time `τ : Ω → WithTop ι`, the *left value*
`A_{τ-}(ω) = sup {max (A_t(ω), 0) : t < τ(ω)}` is a supremum in `[0, ∞]`, equal to `0` when
there is no time before `τ(ω)`. It only sees the positive part of `A` strictly before `τ`: for a
nondecreasing path at a time `t` approached from the left it is the positive part `max (A_{t-}, 0)`
of the left limit (`Monotone.leftValue_eq_ofReal_leftLim`), and at a time `t` with an immediate
predecessor `s`, as `n + 1` on `ℕ`, it is `max (A_s, 0)` (`Monotone.leftValue_eq_ofReal_of_covBy`).
For a nonnegative path these are `A_{t-}` and `A_s` themselves.

Left values enter the definition of control processes in Métivier's construction of the stochastic
integral. For a control process `A` of `X`, the expectation of the supremum over `t < τ` of the
squared norm of the elementary integral of `V` against `X` is at most the expectation of `A_{τ-}`
times the `dA`-integral of `‖V‖²` over `(⊥, τ)`, for every simple process `V` and stopping time `τ`.
Taking `A_{τ-}` rather than `A_τ` is what makes the hitting time `τ` of `[k, ∞]` by `A` satisfy
`A_{τ-} ≤ k`, even when `A` jumps above `k` at `τ` (`TauCeti.leftValue_hittingAfter_Ici_le`).

For a single path `a` with values in `ℝ≥0∞`, the left value at a time `t` is written `⨆ s < t, a s`,
and the jump at `t` is `a t - ⨆ s < t, a s`. For a real path the left value is written
`⨆ s : Iio t, a s`, and the jump is `a t - ⨆ s : Iio t, a s`: in `ℝ` the expression `⨆ s < t, a s`
also takes the value `0` of the empty suprema at the times `s ≥ t` into account.

## Main definitions

* `TauCeti.leftValue A τ ω`: the left value `A_{τ-}(ω) ∈ [0, ∞]`.

## Main statements

* `TauCeti.le_leftValue`, `TauCeti.leftValue_le_iff`: `A_{τ-}` is the least upper bound of the
  `A_t ∨ 0`, `t < τ`.
* `TauCeti.leftValue_mono`, `TauCeti.leftValue_mono_right`, `TauCeti.leftValue_const_mul`: `A_{τ-}`
  is monotone in `A` and in `τ`, and positively homogeneous in `A`.
* `Monotone.leftValue_eq_ofReal_leftLim`, `Monotone.leftValue_eq_ofReal_of_covBy`: for a
  nondecreasing path, the left value is the positive part of the left limit, or of the value at the
  predecessor.
* `TauCeti.leftValue_hittingAfter_Ici_le`: the left value of `A` at the hitting time of `[c, ∞]` by
  a process dominating `A ∨ 0` is at most `c`.
* `TauCeti.measurable_leftValue`: if `A` has measurable values and right-continuous paths and `τ` is
  measurable, then `ω ↦ A_{τ-}(ω)` is measurable.
* `TauCeti.stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le_leftValue`: the Stieltjes measure of a
  path with `A_⊥ ≥ 0` gives mass at most `A_{τ-}` to `(⊥, τ)`.
* `TauCeti.le_add_iSup_jump_of_le_hittingAfter`: up to and including the hitting time of `[c, ∞]`, a
  path is at most `c` plus its largest jump.
* `Monotone.ofReal_sub_iSup_ofReal_le`: the jump of the positive part of a nondecreasing real path
  is at most the positive part of its jump.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§23–24.

## Provenance

The definition of `leftValue` and the statements of `le_leftValue`, `leftValue_le_iff`,
`leftValue_mono`, `leftValue_mono_right` and `leftValue_const_mul` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne): file `BrownianMotion/Integral/ControlProcess.lean`
by Rémy Degenne. Here `leftValue_mono` only compares the processes before `τ`.
The statement of `measurable_leftValue` is adapted from the file
`BrownianMotion/Integral/ControlMeasure.lean` by Rémy Degenne at the same commit, where `τ` is a
stopping time; the proof is different.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace TauCeti

section Preorder

variable {ι Ω : Type*} [Preorder ι] {A A' : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {ω : Ω}

/-- The **left value** `A_{τ-}(ω) = sup_{t < τ(ω)} (A_t(ω) ∨ 0)` of a real process `A` at a random
time `τ`, as an extended nonnegative real: the supremum of `ENNReal.ofReal (A t ω)` over the times
`t < τ ω`. It is `0` when there is no such time, for instance when `τ ω = ⊥`. -/
noncomputable def leftValue (A : ι → Ω → ℝ) (τ : Ω → WithTop ι) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (A t ω)

/-- The left value as a supremum over the times strictly before `τ`. -/
theorem leftValue_def :
    leftValue A τ ω = ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (A t ω) := (rfl)

/-- The left value at `τ` bounds the values `A_t ∨ 0` at all times `t < τ`. -/
theorem le_leftValue {t : ι} (ht : (t : WithTop ι) < τ ω) :
    ENNReal.ofReal (A t ω) ≤ leftValue A τ ω := by
  rw [leftValue_def]
  exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦ ENNReal.ofReal (A t ω)) t ht

/-- The left value at `τ` is the least upper bound of the values `A_t ∨ 0` at times `t < τ`. -/
theorem leftValue_le_iff {c : ℝ≥0∞} :
    leftValue A τ ω ≤ c ↔ ∀ t : ι, (t : WithTop ι) < τ ω → ENNReal.ofReal (A t ω) ≤ c := by
  rw [leftValue_def, iSup₂_le_iff]

/-- The left value is monotone in the process: it only depends on the values before `τ`. -/
theorem leftValue_mono (h : ∀ t : ι, (t : WithTop ι) < τ ω → A t ω ≤ A' t ω) :
    leftValue A τ ω ≤ leftValue A' τ ω :=
  leftValue_le_iff.2 fun t ht ↦ (ENNReal.ofReal_le_ofReal (h t ht)).trans (le_leftValue ht)

/-- The left value is monotone in the random time. -/
theorem leftValue_mono_right (h : τ ω ≤ σ ω) : leftValue A τ ω ≤ leftValue A σ ω :=
  leftValue_le_iff.2 fun _ ht ↦ le_leftValue (ht.trans_le h)

/-- The left value is positively homogeneous: `(cA)_{τ-} = c A_{τ-}` for `c ≥ 0`. -/
theorem leftValue_const_mul {c : ℝ} (hc : 0 ≤ c) :
    leftValue (fun t ω ↦ c * A t ω) τ ω = ENNReal.ofReal c * leftValue A τ ω := by
  simp only [leftValue_def, ENNReal.ofReal_mul hc, ENNReal.mul_iSup]

/-- There is no time strictly before `⊥`, so the left value at `⊥` is `0`. -/
@[simp]
theorem leftValue_of_eq_bot [OrderBot ι] (h : τ ω = ⊥) : leftValue A τ ω = 0 := by
  simp [leftValue_def, h]

/-- The jump of the positive part of a nondecreasing real path is at most the positive part of its
jump. -/
theorem _root_.Monotone.ofReal_sub_iSup_ofReal_le {a : ι → ℝ} (ha : Monotone a) (t : ι) :
    ENNReal.ofReal (a t) - ⨆ s < t, ENNReal.ofReal (a s) ≤
      ENNReal.ofReal (a t - ⨆ s : Iio t, a s) := by
  have hbdd : BddAbove (range fun s : Iio t ↦ a s) :=
    ⟨a t, by rintro _ ⟨s, rfl⟩; exact ha s.property.le⟩
  have hsup : ⨆ s < t, ENNReal.ofReal (a s) = ENNReal.ofReal (⨆ s : Iio t, a s) := by
    rw [ENNReal.ofReal_iSup hbdd]
    exact iSup_subtype'
  rw [hsup, tsub_le_iff_left]
  simpa only [add_sub_cancel] using
    ENNReal.ofReal_add_le (p := ⨆ s : Iio t, a s) (q := a t - ⨆ s : Iio t, a s)

end Preorder

section LinearOrder

variable {ι Ω : Type*} [LinearOrder ι] {A : ι → Ω → ℝ} {τ : Ω → WithTop ι} {ω : Ω} {s t : ι}

/-- At a time `t` with an immediate predecessor `s`, the left value of a nondecreasing path is the
positive part of its value at `s`. On `ℕ`, the left value at `n + 1` is the positive part of the
value at `n`. -/
theorem _root_.Monotone.leftValue_eq_ofReal_of_covBy (hA : Monotone (A · ω)) (hτ : τ ω = t)
    (hst : s ⋖ t) : leftValue A τ ω = ENNReal.ofReal (A s ω) := by
  simp only [leftValue_def, hτ, WithTop.coe_lt_coe, hst.lt_iff_le_left]
  exact biSup_le_eq_of_monotone (ENNReal.ofReal_mono.comp hA) s

variable [TopologicalSpace ι] [OrderTopology ι]

/-- At a time `t` approached from the left, the left value of a nondecreasing path is the positive
part of its left limit. -/
theorem _root_.Monotone.leftValue_eq_ofReal_leftLim (hA : Monotone (A · ω)) (hτ : τ ω = t)
    [(𝓝[<] t).NeBot] : leftValue A τ ω = ENNReal.ofReal (Function.leftLim (A · ω) t) := by
  have h_lim := (ENNReal.continuous_ofReal.tendsto _).comp (hA.tendsto_leftLim t)
  rw [tendsto_nhds_unique h_lim ((ENNReal.ofReal_mono.comp hA).tendsto_nhdsLT t), sSup_image,
    leftValue_def, hτ]
  simp only [WithTop.coe_lt_coe, mem_Iio, Function.comp_apply]

end LinearOrder

section HittingTime

variable {ι Ω : Type*} [ConditionallyCompleteLattice ι] [OrderBot ι] {A : ι → Ω → ℝ} {ω : Ω}

/-- Let `τ` be the infimum of the times at which a process `Y` dominating `A ∨ 0` is in `[c, ∞]`,
with `τ = ⊤` if there are none. Then the left value of `A` at `τ` is at most `c`, even if `Y` jumps
above `c` at `τ`. The infimum need not be attained. -/
theorem leftValue_hittingAfter_Ici_le {Y : ι → Ω → ℝ≥0∞}
    (hAY : ∀ t, ENNReal.ofReal (A t ω) ≤ Y t ω) (c : ℝ≥0∞) :
    leftValue A (fun ω ↦ Function.hittingAfter (Y · ω) (Ici c) ⊥) ω ≤ c :=
  leftValue_le_iff.2 fun t ht ↦
    (hAY t).trans (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le ht)).le

/-- Up to and including the first time at which a path `a` reaches `[c, ∞]`, the path is at most
`c` plus its largest jump. -/
theorem le_add_iSup_jump_of_le_hittingAfter {a : ι → ℝ≥0∞} {c : ℝ≥0∞} {u T : ι}
    (huT : u ≤ T) (hu : u ≤ Function.hittingAfter a (Ici c) ⊥) :
    a u ≤ c + ⨆ t ≤ T, (a t - ⨆ s < t, a s) := by
  have hlt (s : ι) (hs : s < u) : a s ≤ c :=
    (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le
      ((WithTop.coe_lt_coe.2 hs).trans_le hu))).le
  calc a u ≤ (⨆ s < u, a s) + (a u - ⨆ s < u, a s) := le_add_tsub
    _ ≤ c + ⨆ t ≤ T, (a t - ⨆ s < t, a s) :=
      add_le_add (iSup₂_le hlt) (le_iSup₂_of_le u huT le_rfl)

end HittingTime

section Measurability

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {A : ι → Ω → ℝ} {τ : Ω → WithTop ι}

/-- If `A` has measurable values and right-continuous paths, its left value at a measurable random
time, for instance at a stopping time, is measurable. -/
@[fun_prop]
theorem measurable_leftValue (hA : ∀ t, Measurable (A t))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hτ : Measurable τ) :
    Measurable (leftValue A τ) := by
  cases isEmpty_or_nonempty ι
  · simp [funext fun ω ↦ leftValue_def (A := A) (τ := τ) (ω := ω)]
  -- `Y` is `A ∨ 0` strictly before `τ` and `0` from `τ` on, a right-continuous process
  let Y (t : ι) (ω : Ω) : ℝ≥0∞ :=
    {ω | (t : WithTop ι) < τ ω}.indicator (fun ω ↦ ENNReal.ofReal (A t ω)) ω
  have hY (t : ι) : Measurable (Y t) :=
    (hA t).ennreal_ofReal.indicator (measurableSet_lt measurable_const hτ)
  have hY_rc (ω : Ω) (t : ι) : ContinuousWithinAt (Y · ω) (Ioi t) t := by
    rcases lt_or_ge (t : WithTop ι) (τ ω) with ht | ht
    · refine (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (hA_rc ω t)).congr_of_eventuallyEq ?_ (by simp [Y, ht])
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (WithTop.continuous_coe.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht))] with s hs
      exact indicator_of_mem (s := {ω | (s : WithTop ι) < τ ω}) hs _
    · have h_zero {s : ι} (hs : t ≤ s) : Y s ω = 0 :=
        indicator_of_notMem (s := {ω | (s : WithTop ι) < τ ω})
          (not_lt.2 (ht.trans (WithTop.coe_le_coe.2 hs))) _
      exact continuousWithinAt_const.congr (fun s hs ↦ h_zero (le_of_lt hs)) (h_zero le_rfl)
  -- the supremum of `Y` is a countable supremum of running suprema, and each of them is a supremum
  -- over a countable set
  obtain ⟨u, -, -, hu⟩ := exists_seq_iSup_eq_iSup_biSup_le Y
  choose S hS_count _ hS using fun n ↦
    TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) (u n)
  have h_eq : leftValue A τ = fun ω ↦ ⨆ n, ⨆ s ∈ S n, Y s ω := by
    ext ω
    have h_iSup : leftValue A τ ω = ⨆ t, Y t ω := by
      rw [leftValue_def]
      refine iSup_congr fun t ↦ ?_
      by_cases ht : (t : WithTop ι) < τ ω <;> simp [Y, ht]
    simp_rw [hS _ fun t _ ↦ hY_rc ω t]
    simpa only [h_iSup, iSup_apply] using congrFun hu ω
  rw [h_eq]
  exact .iSup fun n ↦ .biSup _ (hS_count n) fun s _ ↦ hY s

end Measurability

section Stieltjes

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {A : ι → Ω → ℝ} {ω : Ω}

/-- If the path of `A` is nonnegative at `⊥`, its Stieltjes measure gives mass at most the left
value `A_{τ-}` to the times strictly between `⊥` and `τ`. The path need not be monotone or
right-continuous: its Stieltjes measure is `0` if it is not. -/
theorem stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le_leftValue (hA : 0 ≤ A ⊥ ω)
    (τ : Ω → WithTop ι) :
    stieltjesMeasureOfMono (A · ω) {s | ⊥ < s ∧ (s : WithTop ι) < τ ω} ≤ leftValue A τ ω :=
  (stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le (A · ω) (τ ω)).trans <| iSup₂_le fun _ ht ↦
    (ENNReal.ofReal_le_ofReal (sub_le_self _ hA)).trans (le_leftValue ht)

end Stieltjes

end TauCeti
