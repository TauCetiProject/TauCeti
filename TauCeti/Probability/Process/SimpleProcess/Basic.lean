/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.SingleJump.Basic
public import TauCeti.Topology.Order.HasNoJumps
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Normed.Group.Indicator
import TauCeti.Data.Finsupp.Single
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.Algebra.Order.Interval.Increment
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.LeftRightLim

/-!
# Simple processes and the elementary integral

A *simple process* `V : SimpleProcess E 𝓕`, for a filtration `𝓕` on a time index `ι` with a
least element `⊥`, is the data of a value `valueBot` at `⊥`, strongly measurable for `𝓕 ⊥`,
and of finitely many heights `value (s, t)` on intervals `(s, t]` with `s ≤ t`, each strongly
measurable for `𝓕 s`; all of them are bounded uniformly in `ω`. The heights take values in an
arbitrary real normed space `E`, with no separability, so that operator-valued integrands
`E = F →L[ℝ] G` are covered. The process it defines is
`V t ω = 1_{t = ⊥} valueBot ω + ∑_{(s, t')} 1_{(s, t']}(t) value (s, t') ω`.

A simple process is a *presentation*, not a process: the intervals may overlap (their heights
then add up) and the coercion to processes is not injective. The algebraic operations act on the
data, which makes `SimpleProcess E 𝓕` a real vector space and the coercion to processes additive
and homogeneous.

The *elementary integral* of `V` against a process `X : ι → Ω → F`, paired by a continuous
bilinear map `B : E →L[ℝ] F →L[ℝ] G`, is
`(V ●[B] X) t ω = ∑_{(s, t')} B (value (s, t') ω) (X (min t' t) ω - X (min s t) ω)`,
with the notation `V ● X` for real `V` and `X` and `B` the multiplication, and `V ●L X` for
operator-valued `V` and `B` the evaluation. The value at `⊥` plays no role. These are the
integrands and the integral which the stochastic integrals against martingales and
semimartingales extend.

## Main definitions

* `TauCeti.SimpleProcess E 𝓕`: simple processes with values in `E`.
* `TauCeti.SimpleProcess.toFun`: the process of a simple process (a coercion).
* `TauCeti.SimpleProcess.ofLE h V`: the simple process `V`, seen in a larger filtration.
* `TauCeti.SimpleProcess.piecewise`: the pasting of two simple processes along an event known
  before their intervals start.
* `TauCeti.SimpleProcess.integral B V X`: the elementary integral `V ●[B] X`.
* `TauCeti.SimpleProcess.integralEval V X`: the elementary integral `V ●L X` of an
  operator-valued simple process, paired with `X` by evaluation.
* `TauCeti.SimpleProcess.ofFamily I a b c`: the simple process `∑ i ∈ I, c i 1_{(a i, b i]}`.
* `TauCeti.SimpleProcess.ofNat`: on `ℕ`, the simple process of a sequence of heights on the
  intervals `(k, k + 1]`.

## Main statements

* `TauCeti.SimpleProcess.coe_add`, `coe_smul`: the coercion to processes is linear.
* `TauCeti.SimpleProcess.integral_add_left`, `integral_add_right`, …: the elementary integral is
  bilinear in the simple process and in the integrator.
* `TauCeti.SimpleProcess.integral_of_intertwining`: if `B' e (L x) = M (B e x)`, then the
  elementary integral for `B'` against `L ∘ X` is `M ∘ (V ●[B] X)`.
* `TauCeti.SimpleProcess.integral_ite_le_apply`: the elementary integral against a process with one
  jump `ξ` at a time `s > ⊥` is `1_{s ≤ t} B (V s) ξ`;
  `TauCeti.SimpleProcess.integral_singleJump` is the version for `MeasureTheory.singleJump`.
* `TauCeti.SimpleProcess.integral_apply_congr`: `(V ●[B] X) t ω` depends only on the path of `X`
  at `ω` up to time `t`, and `TauCeti.SimpleProcess.integral_apply_congr_ae` is its almost sure
  version.
* `TauCeti.SimpleProcess.integral_apply_min_of_forall_snd_le`: the elementary integral is constant
  after the right endpoints of the intervals of the simple process.
* `TauCeti.SimpleProcess.integral_apply_eq_of_sub_bot`: it depends only on the increments of that
  path from `⊥`.
* `TauCeti.SimpleProcess.integral_apply_sub_integral_apply_eq_sum`: the increments of the elementary
  integral over `(s, t]` only involve the increments of `X` inside `(s, t]`.
* `TauCeti.SimpleProcess.stoppedProcess_integral`, `TauCeti.SimpleProcess.stopIndicator_integral`:
  the elementary integral commutes with stopping at any random time `τ`, with or without the
  indicator of `{⊥ < τ}`.
* `TauCeti.SimpleProcess.stronglyAdapted_integral`,
  `TauCeti.SimpleProcess.isRightContinuous_integral`: the elementary integral of an adapted
  (resp. right-continuous) process is adapted (resp. right-continuous).
* `TauCeti.SimpleProcess.aemeasurable_iSup_lt_eNorm_integral_sq`: against a right-continuous
  process, the supremum of the squared norm of the elementary integral strictly before a stopping
  time is almost everywhere measurable.
* `TauCeti.SimpleProcess.tendsto_integral_of_forall_lt`: the limit of the elementary integral along
  times `< t` which eventually pass every `u < t`.
* `TauCeti.SimpleProcess.tendsto_nhdsLT_integral`: if the path of `X` tends to `l` from the left of
  `t`, the path of `V ●[B] X` tends to `(V ●[B] X) t ω - B (V t ω) (X t ω - l)`.
* `TauCeti.SimpleProcess.isCadlag_integral`, `TauCeti.SimpleProcess.continuous_integral`: the
  elementary integral of a process with càdlàg (resp. continuous) paths has càdlàg
  (resp. continuous) paths.
* `TauCeti.SimpleProcess.hasNoJumps_integral`: the elementary integral of a process whose paths have
  no jumps has no jumps.
* `TauCeti.SimpleProcess.memLp_integral_apply`: if `X s` is in `L^p` for every `s ≤ t`, so is
  `(V ●[B] X) t`; `TauCeti.SimpleProcess.integrable_integral_apply` is the case `p = 1`, and
  `TauCeti.SimpleProcess.memLp_integral_apply_sub` is the version for increments.
* `TauCeti.SimpleProcess.isStronglyPredictable`: simple processes are strongly predictable, hence
  jointly strongly measurable in time and outcome
  (`TauCeti.SimpleProcess.stronglyMeasurable_uncurry`).
* `TauCeti.SimpleProcess.integral_ofFamily_apply`: the elementary integral of `ofFamily I a b c` is
  `∑ i ∈ I, B (c i) (X (b i ∧ t) - X (a i ∧ t))`.
* `TauCeti.SimpleProcess.integral_apply_eq_sum_range`: on `ℕ`, the elementary integral at time `t`
  is `∑_{k < t} B (V (k + 1)) (X (k + 1) - X k)`.
* `TauCeti.SimpleProcess.integral_ofNat_apply`: on `ℕ`, the elementary integral is the discrete
  martingale transform `∑_{k < min n t} B (W (k + 1)) (X (k + 1) - X k)`.
* `TauCeti.SimpleProcess.integral_real_ofNat`, `integral_real_ofNat_apply`,
  `integral_real_ofNat_apply_self`: for real heights and a real integrator, this is the transform
  `∑_{k < min n t} W (k + 1) (X (k + 1) - X k)` of `MeasureTheory.Submartingale.sum_mul_sub'`.
* `TauCeti.SimpleProcess.exists_eq_sum_indicator_and_norm_le_of_disjoint`: heights held up to a
  common time, with pairwise disjoint supports, form a simple process with the same bound.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The definitions of `SimpleProcess`, of its vector space structure, of `toFun`, `integral` and
`ofNat` follow brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/SimpleProcess.lean`, by Rémy Degenne and Thomas Zhu. Here the
integral is written with `min` rather than with a process stopped at a constant time, and the
heights of `ofNat` are a finite sum of single intervals. The statements and proofs about them
were written for this file from the mathematics. The definition `ofFamily` and the lemmas about it
are adapted from the file `BrownianMotion/BichtelerDellacherie/Grid.lean` of the same commit, by
Rémy Degenne. The definition `ofLE` and the lemmas about it are adapted from the file
`BrownianMotion/BichtelerDellacherie/Corollaries.lean` of the same commit, by Rémy Degenne.

The same repository has prior formalizations, by Rémy Degenne, of properties of the elementary
integral: `BrownianMotion/StochasticIntegral/ElementaryIntegralJump.lean` proves the existence of
its left limits and its jump formula (compare `exists_tendsto_nhdsLT_integral` and
`tendsto_nhdsLT_integral`), and `BrownianMotion/StochasticIntegral/ElementaryIntegral.lean` proves
that the integral of a martingale is a martingale, including its integrability (compare
`memLp_integral_apply`). The proofs here were written independently of those files.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

section Defs

variable {ι Ω : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}

/-- A **simple process**: a value at `⊥` and a finitely supported family of heights on intervals
`(s, t]` with `s ≤ t`, the height on `(s, t]` being strongly measurable for `𝓕 s`, all bounded
uniformly in `ω`. This is a presentation of a process: the intervals need not be disjoint, and
different simple processes can define the same process. -/
@[ext]
structure SimpleProcess (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓕 : Filtration ι mΩ) where
  /-- The value at `⊥`. -/
  valueBot : Ω → E
  /-- The height on each interval `(s, t]`. The intervals are not necessarily disjoint. -/
  value : ι × ι →₀ Ω → E
  /-- Every interval `(s, t]` of the support has `s ≤ t`. -/
  le_of_mem_support_value : ∀ p ∈ value.support, p.1 ≤ p.2
  /-- The value at `⊥` is known at time `⊥`. -/
  stronglyMeasurable_valueBot : StronglyMeasurable[𝓕 ⊥] valueBot
  /-- The height on `(s, t]` is known at time `s`. -/
  stronglyMeasurable_value' : ∀ p ∈ value.support, StronglyMeasurable[𝓕 p.1] (value p)
  /-- The value at `⊥` is bounded. -/
  bounded_valueBot : ∃ C : ℝ, ∀ ω, ‖valueBot ω‖ ≤ C
  /-- The heights are bounded, uniformly over the intervals. -/
  bounded_value : ∃ C : ℝ, ∀ p ∈ value.support, ∀ ω, ‖value p ω‖ ≤ C

namespace SimpleProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}

/-- The height of a simple process on any interval `(s, t]`, in or out of the support, is
strongly measurable for `𝓕 s`. -/
theorem stronglyMeasurable_value (V : SimpleProcess E 𝓕) (p : ι × ι) :
    StronglyMeasurable[𝓕 p.1] (V.value p) := by
  by_cases hp : p ∈ V.value.support
  · exact V.stronglyMeasurable_value' p hp
  · rw [Finsupp.notMem_support_iff.1 hp]
    exact stronglyMeasurable_const

/-- The heights of a simple process, in or out of the support, have a common bound. -/
theorem exists_norm_value_le (V : SimpleProcess E 𝓕) : ∃ C, ∀ p ω, ‖V.value p ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := V.bounded_value
  refine ⟨max 0 C, fun p ω ↦ ?_⟩
  by_cases hp : p ∈ V.value.support
  · exact (hC p hp ω).trans (le_max_right _ _)
  · simp [Finsupp.notMem_support_iff.1 hp]

/-! ### The vector space structure -/

instance instZero : Zero (SimpleProcess E 𝓕) where
  zero :=
    { valueBot := 0
      value := 0
      le_of_mem_support_value := by simp
      stronglyMeasurable_valueBot := stronglyMeasurable_const
      stronglyMeasurable_value' := by simp
      bounded_valueBot := ⟨0, by simp⟩
      bounded_value := ⟨0, by simp⟩ }

instance instNeg : Neg (SimpleProcess E 𝓕) where
  neg V :=
    { valueBot := -V.valueBot
      value := -V.value
      le_of_mem_support_value := by simpa using V.le_of_mem_support_value
      stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.neg
      stronglyMeasurable_value' p _ := (V.stronglyMeasurable_value p).neg
      bounded_valueBot := V.bounded_valueBot.imp fun _ hC ω ↦ by simpa using hC ω
      bounded_value := V.bounded_value.imp fun _ hC p hp ω ↦ by
        simpa using hC p (by simpa using hp) ω }

instance instAdd : Add (SimpleProcess E 𝓕) where
  add V W :=
    { valueBot := V.valueBot + W.valueBot
      value := V.value + W.value
      le_of_mem_support_value p hp := by
        classical
        exact (Finset.mem_union.1 (Finsupp.support_add hp)).elim
          (V.le_of_mem_support_value p) (W.le_of_mem_support_value p)
      stronglyMeasurable_valueBot :=
        V.stronglyMeasurable_valueBot.add W.stronglyMeasurable_valueBot
      stronglyMeasurable_value' p _ :=
        (V.stronglyMeasurable_value p).add (W.stronglyMeasurable_value p)
      bounded_valueBot := by
        obtain ⟨C, hC⟩ := V.bounded_valueBot
        obtain ⟨D, hD⟩ := W.bounded_valueBot
        exact ⟨C + D, fun ω ↦ (norm_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩
      bounded_value := by
        obtain ⟨C, hC⟩ := V.exists_norm_value_le
        obtain ⟨D, hD⟩ := W.exists_norm_value_le
        exact ⟨C + D, fun p _ ω ↦ (norm_add_le _ _).trans (add_le_add (hC p ω) (hD p ω))⟩ }

instance instSMul : SMul ℝ (SimpleProcess E 𝓕) where
  smul c V :=
    { valueBot := c • V.valueBot
      value := c • V.value
      le_of_mem_support_value p hp := V.le_of_mem_support_value p (Finsupp.support_smul hp)
      stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.const_smul c
      stronglyMeasurable_value' p _ := (V.stronglyMeasurable_value p).const_smul c
      bounded_valueBot := by
        obtain ⟨C, hC⟩ := V.bounded_valueBot
        exact ⟨‖c‖ * C, fun ω ↦ by
          rw [Pi.smul_apply, norm_smul]
          exact mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg c)⟩
      bounded_value := by
        obtain ⟨C, hC⟩ := V.exists_norm_value_le
        exact ⟨‖c‖ * C, fun p _ ω ↦ by
          simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC p ω) (norm_nonneg c)⟩ }

@[simp] theorem valueBot_zero : (0 : SimpleProcess E 𝓕).valueBot = 0 := (rfl)

@[simp] theorem value_zero : (0 : SimpleProcess E 𝓕).value = 0 := (rfl)

@[simp] theorem valueBot_neg (V : SimpleProcess E 𝓕) : (-V).valueBot = -V.valueBot := (rfl)

@[simp] theorem value_neg (V : SimpleProcess E 𝓕) : (-V).value = -V.value := (rfl)

@[simp] theorem valueBot_add (V W : SimpleProcess E 𝓕) :
    (V + W).valueBot = V.valueBot + W.valueBot := (rfl)

@[simp] theorem value_add (V W : SimpleProcess E 𝓕) : (V + W).value = V.value + W.value := (rfl)

@[simp] theorem valueBot_smul (c : ℝ) (V : SimpleProcess E 𝓕) :
    (c • V).valueBot = c • V.valueBot := (rfl)

@[simp] theorem value_smul (c : ℝ) (V : SimpleProcess E 𝓕) : (c • V).value = c • V.value := (rfl)

instance instAddCommGroup : AddCommGroup (SimpleProcess E 𝓕) where
  add_assoc U V W := by ext <;> simp [add_assoc]
  add_comm U V := by ext <;> simp [add_comm]
  zero_add V := by ext <;> simp
  add_zero V := by ext <;> simp
  neg_add_cancel V := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem valueBot_sub (V W : SimpleProcess E 𝓕) :
    (V - W).valueBot = V.valueBot - W.valueBot := by
  rw [sub_eq_add_neg, valueBot_add, valueBot_neg, sub_eq_add_neg]

@[simp] theorem value_sub (V W : SimpleProcess E 𝓕) : (V - W).value = V.value - W.value := by
  rw [sub_eq_add_neg, value_add, value_neg, sub_eq_add_neg]

instance instModule : Module ℝ (SimpleProcess E 𝓕) where
  zero_smul V := by ext <;> simp
  smul_zero c := by ext <;> simp
  add_smul r s V := by ext <;> simp [add_smul]
  smul_add c V W := by ext <;> simp [smul_add]
  one_smul V := by ext <;> simp
  mul_smul r s V := by ext <;> simp [mul_smul]

/-! ### The process of a simple process -/

/-- The process defined by a simple process:
`V t ω = 1_{t = ⊥} valueBot ω + ∑_{(s, t')} 1_{(s, t']}(t) value (s, t') ω`.
This coercion is not injective. -/
@[coe] def toFun (V : SimpleProcess E 𝓕) (t : ι) (ω : Ω) : E :=
  ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) t
    + V.value.sum fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t

instance instCoeFun : CoeFun (SimpleProcess E 𝓕) (fun _ ↦ ι → Ω → E) where
  coe := toFun

/-- The process of a simple process, with the sum over the intervals of its support. -/
theorem coe_apply (V : SimpleProcess E 𝓕) (t : ι) (ω : Ω) :
    V t ω = ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) t
      + ∑ p ∈ V.value.support, (Set.Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) t :=
  (rfl)

/-- At `⊥`, the process of a simple process is its value at `⊥`. -/
@[simp]
theorem apply_bot (V : SimpleProcess E 𝓕) (ω : Ω) : V ⊥ ω = V.valueBot ω := by
  rw [coe_apply, Set.indicator_of_mem rfl, Finset.sum_eq_zero, add_zero]
  exact fun p _ ↦ Set.indicator_of_notMem (fun h : ⊥ ∈ Set.Ioc p.1 p.2 ↦ not_lt_bot h.1) _

/-- Away from `⊥`, the process of a simple process is the sum of the heights of the intervals
containing the time. -/
theorem apply_of_ne_bot (V : SimpleProcess E 𝓕) {t : ι} (ht : t ≠ ⊥) (ω : Ω) :
    V t ω = ∑ p ∈ V.value.support, (Set.Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) t := by
  rw [coe_apply, Set.indicator_of_notMem ht, zero_add]

/-- Away from `⊥`, the value of a simple process at `ω` only depends on the heights at `ω`. -/
theorem apply_congr_of_ne_bot {𝓖 : Filtration ι mΩ} {V : SimpleProcess E 𝓕}
    {W : SimpleProcess E 𝓖} {t : ι} {ω : Ω} (ht : t ≠ ⊥)
    (h : ∀ p, V.value p ω = W.value p ω) : V t ω = W t ω := by
  classical
  rw [apply_of_ne_bot _ ht, apply_of_ne_bot _ ht]
  refine Finset.sum_congr_of_eq_on_inter (fun p _ hp ↦ ?_) (fun p _ hp ↦ ?_) fun p _ _ ↦ by rw [h p]
  · simp [h p, Finsupp.notMem_support_iff.1 hp]
  · simp [← h p, Finsupp.notMem_support_iff.1 hp]

@[simp]
theorem coe_zero : ⇑(0 : SimpleProcess E 𝓕) = 0 := by
  ext t ω
  simp [coe_apply]

@[simp]
theorem coe_add (V W : SimpleProcess E 𝓕) : ⇑(V + W) = ⇑V + ⇑W := by
  ext t ω
  simp only [Pi.add_apply, toFun, valueBot_add, value_add, Set.indicator_add]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ congrFun (Set.indicator_add _ _ _) _]
  abel

@[simp]
theorem coe_neg (V : SimpleProcess E 𝓕) : ⇑(-V) = -⇑V := by
  have h : ⇑(-V + V) = 0 := by rw [neg_add_cancel, coe_zero]
  rw [coe_add] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem coe_sub (V W : SimpleProcess E 𝓕) : ⇑(V - W) = ⇑V - ⇑W := by
  rw [sub_eq_add_neg, coe_add, coe_neg, sub_eq_add_neg]

@[simp]
theorem coe_smul (c : ℝ) (V : SimpleProcess E 𝓕) : ⇑(c • V) = c • ⇑V := by
  ext t ω
  simp only [Pi.smul_apply]
  rw [toFun, toFun, valueBot_smul, value_smul,
    Finsupp.sum_smul_index' (fun _ ↦ by simp), smul_add, Finsupp.smul_sum]
  simp only [Pi.smul_apply]
  congr 1
  · exact Set.indicator_const_smul_apply _ c _ t
  · exact Finsupp.sum_congr fun p _ ↦ Set.indicator_const_smul_apply _ c _ t

/-- The process of a simple process is bounded, uniformly in time and in `ω`. -/
theorem exists_norm_coe_le (V : SimpleProcess E 𝓕) : ∃ C, ∀ t ω, ‖V t ω‖ ≤ C := by
  obtain ⟨C₀, h₀⟩ := V.bounded_valueBot
  obtain ⟨C, h⟩ := V.exists_norm_value_le
  refine ⟨C₀ + V.value.support.card * C, fun t ω ↦ ?_⟩
  rw [coe_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_indicator_le_norm_self _ _).trans (h₀ ω)
  · refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p _ ↦
      (norm_indicator_le_norm_self _ _).trans (h p ω)

/-- A simple process vanishes after the right endpoints of its intervals. -/
theorem apply_eq_zero_of_forall_snd_lt (V : SimpleProcess E 𝓕) {t : ι} (ht : t ≠ ⊥)
    (h : ∀ p ∈ V.value.support, p.2 < t) : V t = 0 := by
  ext ω
  rw [apply_of_ne_bot _ ht]
  exact Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem
    (fun hpt : t ∈ Set.Ioc p.1 p.2 ↦ (h p hp).not_ge hpt.2) _

/-- The process of a simple process vanishes after some time, which does not depend on `ω`. -/
theorem exists_forall_lt_apply_eq_zero {ι : Type*} [LinearOrder ι] [OrderBot ι]
    {𝓕 : Filtration ι mΩ} (V : SimpleProcess E 𝓕) : ∃ T, ∀ t ω, T < t → V t ω = 0 :=
  ⟨V.value.support.sup Prod.snd, fun _ ω ht ↦ congrFun (V.apply_eq_zero_of_forall_snd_lt
    (bot_le.trans_lt ht).ne' fun _ hp ↦ (Finset.le_sup (f := Prod.snd) hp).trans_lt ht) ω⟩

/-! ### Larger filtrations -/

section OfLE

variable {𝓖 : Filtration ι mΩ}

/-- A simple process for a filtration `𝓖`, seen as a simple process for a larger filtration `𝓕`,
with the same intervals and heights. -/
def ofLE (h : 𝓖 ≤ 𝓕) (V : SimpleProcess E 𝓖) : SimpleProcess E 𝓕 where
  valueBot := V.valueBot
  value := V.value
  le_of_mem_support_value := V.le_of_mem_support_value
  stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.mono (h ⊥)
  stronglyMeasurable_value' p hp := (V.stronglyMeasurable_value' p hp).mono (h p.1)
  bounded_valueBot := V.bounded_valueBot
  bounded_value := V.bounded_value

@[simp] theorem valueBot_ofLE (h : 𝓖 ≤ 𝓕) (V : SimpleProcess E 𝓖) :
    (V.ofLE h).valueBot = V.valueBot := (rfl)

@[simp] theorem value_ofLE (h : 𝓖 ≤ 𝓕) (V : SimpleProcess E 𝓖) :
    (V.ofLE h).value = V.value := (rfl)

/-- Enlarging the filtration does not change the process of a simple process. -/
@[simp]
theorem coe_ofLE (h : 𝓖 ≤ 𝓕) (V : SimpleProcess E 𝓖) : ⇑(V.ofLE h) = ⇑V := by
  ext t ω
  simp only [coe_apply, valueBot_ofLE, value_ofLE]

end OfLE

/-! ### The simple process of a finite family of intervals -/

section OfFamily

variable {κ : Type*}

/-- The simple process `∑ i ∈ I, c i 1_{(a i, b i]}` of a finite family of intervals, with value `0`
at `⊥`, for uniformly bounded heights `c i` known at time `a i`. The heights of overlapping
intervals add up. -/
def ofFamily (I : Finset κ) (a b : κ → ι) (c : κ → Ω → E) (hab : ∀ i ∈ I, a i ≤ b i)
    (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i)) (hC : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C) :
    SimpleProcess E 𝓕 where
  valueBot := 0
  value := ∑ i ∈ I, Finsupp.single (a i, b i) (c i)
  le_of_mem_support_value p hp := by
    classical
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _ hp)
    exact hab i hi
  stronglyMeasurable_valueBot := stronglyMeasurable_zero
  stronglyMeasurable_value' p _ := by
    classical
    rw [_root_.sum_apply]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hc i hi
    · exact stronglyMeasurable_zero
  bounded_valueBot := ⟨0, by simp⟩
  bounded_value := by
    classical
    obtain ⟨C, hC⟩ := hC
    refine ⟨∑ _i ∈ I, max 0 C, fun p _ ω ↦ ?_⟩
    rw [_root_.sum_apply, Finset.sum_apply]
    refine norm_sum_le_of_le _ fun i hi ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact (hC i hi ω).trans (le_max_right _ _)
    · simp

variable {I : Finset κ} {a b : κ → ι} {c : κ → Ω → E} (hab : ∀ i ∈ I, a i ≤ b i)
  (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i)) (hC : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C)

@[simp] theorem valueBot_ofFamily : (ofFamily I a b c hab hc hC).valueBot = 0 := (rfl)

@[simp] theorem value_ofFamily :
    (ofFamily I a b c hab hc hC).value = ∑ i ∈ I, Finsupp.single (a i, b i) (c i) := (rfl)

/-- The intervals of `ofFamily I a b c` are among the intervals `(a i, b i]`. -/
theorem exists_eq_of_mem_support_ofFamily {p : ι × ι}
    (hp : p ∈ (ofFamily I a b c hab hc hC).value.support) : ∃ i ∈ I, (a i, b i) = p := by
  classical
  exact Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _ hp)

/-- The process of `ofFamily I a b c` is `∑ i ∈ I, c i 1_{(a i, b i]}`. -/
theorem ofFamily_apply (t : ι) (ω : Ω) :
    ofFamily I a b c hab hc hC t ω =
      ∑ i ∈ I, (Set.Ioc (a i) (b i)).indicator (fun _ ↦ c i ω) t := by
  simp only [coe_apply, valueBot_ofFamily, Pi.zero_apply, Set.indicator_zero, zero_add]
  exact Finsupp.sum_finsetSum_single_index (a := fun i ↦ (a i, b i)) (m := c)
    (g := fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t) (fun _ ↦ by simp)
    fun _ _ _ ↦ congrFun (Set.indicator_add _ _ _) _

end OfFamily

/-! ### Pasting along an event -/

section Piecewise

variable {s : ι} {S : Set Ω} [∀ ω, Decidable (ω ∈ S)]

/-- **Pasting** of two simple processes `V` and `W` whose intervals start at or after `s`, along an
event `S` known at time `s`: the heights are those of `V` on `S` and those of `W` outside of `S`.
The value at `⊥` is `0`, since `S` need not be known at time `⊥`. -/
def piecewise (hS : MeasurableSet[𝓕 s] S) (V W : SimpleProcess E 𝓕)
    (hV : ∀ p ∈ V.value.support, s ≤ p.1) (hW : ∀ p ∈ W.value.support, s ≤ p.1) :
    SimpleProcess E 𝓕 where
  valueBot := 0
  value := Finsupp.zipWith (fun f g ↦ S.piecewise f g) (S.piecewise_same (0 : Ω → E))
    V.value W.value
  le_of_mem_support_value p hp := by
    classical
    exact (Finset.mem_union.1 (Finsupp.support_zipWith hp)).elim
      (V.le_of_mem_support_value p) (W.le_of_mem_support_value p)
  stronglyMeasurable_valueBot := stronglyMeasurable_zero
  stronglyMeasurable_value' p hp := by
    classical
    exact (V.stronglyMeasurable_value p).piecewise
      (𝓕.mono ((Finset.mem_union.1 (Finsupp.support_zipWith hp)).elim (hV p) (hW p)) _ hS)
      (W.stronglyMeasurable_value p)
  bounded_valueBot := ⟨0, by simp⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := V.exists_norm_value_le
    obtain ⟨D, hD⟩ := W.exists_norm_value_le
    refine ⟨max C D, fun p _ ω ↦ ?_⟩
    by_cases hω : ω ∈ S
    · simpa [hω] using Or.inl (hC p ω)
    · simpa [hω] using Or.inr (hD p ω)

variable (hS : MeasurableSet[𝓕 s] S) {V W : SimpleProcess E 𝓕}
  (hV : ∀ p ∈ V.value.support, s ≤ p.1) (hW : ∀ p ∈ W.value.support, s ≤ p.1)

@[simp] theorem valueBot_piecewise : (piecewise hS V W hV hW).valueBot = 0 := (rfl)

@[simp] theorem value_piecewise (p : ι × ι) :
    (piecewise hS V W hV hW).value p = S.piecewise (V.value p) (W.value p) := (rfl)

/-- The intervals of the pasting of `V` and `W` are intervals of `V` or of `W`. -/
theorem support_value_piecewise_subset [DecidableEq ι] :
    (piecewise hS V W hV hW).value.support ⊆ V.value.support ∪ W.value.support :=
  Finsupp.support_zipWith

/-- Away from `⊥`, the process of the pasting of `V` and `W` is that of `V` on the event and that of
`W` outside of it. -/
theorem piecewise_apply_of_ne_bot {t : ι} (ht : t ≠ ⊥) :
    piecewise hS V W hV hW t = S.piecewise (V t) (W t) := by
  ext ω
  by_cases hω : ω ∈ S
  · simpa [hω] using apply_congr_of_ne_bot ht fun p ↦ by simp [hω]
  · simpa [hω] using apply_congr_of_ne_bot ht fun p ↦ by simp [hω]

end Piecewise

end SimpleProcess

end Defs

/-! ### The elementary integral -/

namespace SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ}

/-- The **elementary integral** of a simple process `V` against a process `X`, paired by a
continuous bilinear map `B`:
`(V ●[B] X) t ω = ∑_{(s, t')} B (value (s, t') ω) (X (min t' t) ω - X (min s t) ω)`.
The value of `V` at `⊥` plays no role. -/
def integral (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ι → Ω → G :=
  fun t ω ↦ V.value.sum fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω)

@[inherit_doc]
scoped notation:25 V " ●[" B "] " X => integral B V X

/-- The elementary integral of a real simple process against a real process. -/
scoped notation:25 V " ● " X => integral (ContinuousLinearMap.mul ℝ ℝ) V X

/-- The elementary integral of an operator-valued simple process `V` against a process `X`,
paired by evaluation: `(V ●L X) t ω = ∑_{(s, t')} value (s, t') ω (X (min t' t) ω - X (min s t) ω)`.
-/
abbrev integralEval (V : SimpleProcess (E →L[ℝ] F) 𝓕) (X : ι → Ω → E) : ι → Ω → F :=
  V ●[ContinuousLinearMap.id ℝ (E →L[ℝ] F)] X

@[inherit_doc]
scoped notation:25 V " ●L " X => integralEval V X

variable {B : E →L[ℝ] F →L[ℝ] G}

/-- The elementary integral is the finite sum, over the intervals `(s, t']` of `V`, of the
heights paired with the increments of `X` over `(s ∧ t, t' ∧ t]`. -/
theorem integral_apply (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (V ●[B] X) t ω =
      ∑ p ∈ V.value.support, B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) :=
  (rfl)

/-- The elementary integral of an operator-valued simple process is the finite sum, over the
intervals `(s, t']` of `V`, of the heights applied to the increments of `X` over `(s ∧ t, t' ∧ t]`.
-/
theorem integralEval_apply (V : SimpleProcess (E →L[ℝ] F) 𝓕) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    (V ●L X) t ω = ∑ p ∈ V.value.support, V.value p ω (X (min p.2 t) ω - X (min p.1 t) ω) := by
  simp only [integralEval, integral_apply, ContinuousLinearMap.id_apply]

/-- The elementary integral vanishes at `⊥`. -/
@[simp]
theorem integral_bot (V : SimpleProcess E 𝓕) (X : ι → Ω → F) : (V ●[B] X) ⊥ = 0 := by
  ext ω
  simp [integral_apply]

/-- Enlarging the filtration does not change the elementary integral. -/
@[simp]
theorem integral_ofLE {𝓖 : Filtration ι mΩ} (h : 𝓖 ≤ 𝓕) (V : SimpleProcess E 𝓖)
    (X : ι → Ω → F) : (V.ofLE h ●[B] X) = (V ●[B] X) := by
  ext t ω
  simp only [integral_apply, value_ofLE]

/-! #### Linearity in the simple process -/

@[simp]
theorem integral_zero_left (X : ι → Ω → F) : ((0 : SimpleProcess E 𝓕) ●[B] X) = 0 := by
  ext t ω
  simp [integral_apply]

@[simp]
theorem integral_add_left (V W : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((V + W) ●[B] X) = (V ●[B] X) + (W ●[B] X) := by
  ext t ω
  simp only [integral, Pi.add_apply, value_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by simp

@[simp]
theorem integral_neg_left (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((-V) ●[B] X) = -(V ●[B] X) := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add_left, neg_add_cancel, integral_zero_left]

@[simp]
theorem integral_sub_left (V W : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((V - W) ●[B] X) = (V ●[B] X) - (W ●[B] X) := by
  rw [sub_eq_add_neg, integral_add_left, integral_neg_left, sub_eq_add_neg]

@[simp]
theorem integral_smul_left (c : ℝ) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((c • V) ●[B] X) = c • (V ●[B] X) := by
  ext t ω
  simp only [integral, Pi.smul_apply, value_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  simp

/-! #### Linearity in the integrator -/

/-- The elementary integral of a process constant in time vanishes. -/
@[simp]
theorem integral_const_right (V : SimpleProcess E 𝓕) (C : Ω → F) :
    (V ●[B] fun _ ↦ C) = 0 := by
  ext t ω
  simp [integral_apply]

@[simp]
theorem integral_zero_right (V : SimpleProcess E 𝓕) : (V ●[B] (0 : ι → Ω → F)) = 0 :=
  integral_const_right V 0

@[simp]
theorem integral_add_right (V : SimpleProcess E 𝓕) (X Y : ι → Ω → F) :
    (V ●[B] (X + Y)) = (V ●[B] X) + (V ●[B] Y) := by
  ext t ω
  simp only [integral_apply, Pi.add_apply, ← Finset.sum_add_distrib, ← map_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by abel_nf

@[simp]
theorem integral_neg_right (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    (V ●[B] (-X)) = -(V ●[B] X) := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add_right, neg_add_cancel, integral_zero_right]

@[simp]
theorem integral_sub_right (V : SimpleProcess E 𝓕) (X Y : ι → Ω → F) :
    (V ●[B] (X - Y)) = (V ●[B] X) - (V ●[B] Y) := by
  rw [sub_eq_add_neg, integral_add_right, integral_neg_right, sub_eq_add_neg]

@[simp]
theorem integral_smul_right (c : ℝ) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    (V ●[B] (c • X)) = c • (V ●[B] X) := by
  ext t ω
  simp only [integral_apply, Pi.smul_apply, Finset.smul_sum, ← smul_sub, map_smul]

/-- The elementary integral does not see an additive term constant in time. -/
@[simp]
theorem integral_add_const_right (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (C : Ω → F) :
    (V ●[B] fun t ω ↦ X t ω + C ω) = (V ●[B] X) := by
  ext t ω
  simp [integral_apply]

/-- The elementary integral does not see a subtracted term constant in time. -/
@[simp]
theorem integral_sub_const_right (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (C : Ω → F) :
    (V ●[B] fun t ω ↦ X t ω - C ω) = (V ●[B] X) := by
  ext t ω
  simp [integral_apply]

/-- **Images by linear maps.** If `L : F →L[ℝ] F'` and `M : G →L[ℝ] G'` intertwine `B` and `B'`,
that is `B' e (L x) = M (B e x)`, then the elementary integral for `B'` against `L ∘ X` is the image
by `M` of the elementary integral for `B` against `X`. For the scalar multiplications of `F` and
`F'`, take `M = L`. -/
theorem integral_of_intertwining {F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {B' : E →L[ℝ] F' →L[ℝ] G'} (V : SimpleProcess E 𝓕)
    (X : ι → Ω → F) (L : F →L[ℝ] F') (M : G →L[ℝ] G') (h : ∀ e x, B' e (L x) = M (B e x)) :
    (V ●[B'] fun t ω ↦ L (X t ω)) = fun t ω ↦ M ((V ●[B] X) t ω) := by
  ext t ω
  simp only [integral_apply, ← map_sub, h, map_sum]

/-! #### Integrators with one jump -/

/-- The elementary integral against the process `t ↦ 1_{s ≤ t} ξ`, for `⊥ < s`. -/
theorem integral_ite_le_apply (V : SimpleProcess E 𝓕) {s : ι} (hs : ⊥ < s) (ξ : Ω → F) (t : ι)
    (ω : Ω) :
    (V ●[B] fun t ω ↦ if s ≤ t then ξ ω else 0) t ω = if s ≤ t then B (V s ω) (ξ ω) else 0 := by
  rw [integral_apply]
  split_ifs with hst
  · rw [V.apply_of_ne_bot hs.ne', map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    -- The increment over `(q.1, q.2]` is `ξ` if this interval contains `s`, and `0` otherwise.
    have hle := V.le_of_mem_support_value q hq
    by_cases h1 : q.1 < s
    · by_cases h2 : s ≤ q.2 <;> simp [h1, h2, hst, h1.not_ge]
    · simp [h1, hst, not_lt.1 h1, (not_lt.1 h1).trans hle]
  · simp [hst]

/-- The elementary integral against a process with a single jump `ξ` at a deterministic time `s > ⊥`
is the process with the single jump `B (V s) ξ` at `s`. -/
theorem integral_singleJump (V : SimpleProcess E 𝓕) {s : ι} (hs : ⊥ < s) (ξ : Ω → F) :
    (V ●[B] singleJump (fun _ ↦ (s : WithTop ι)) ξ) =
      singleJump (fun _ ↦ (s : WithTop ι)) fun ω ↦ B (V s ω) (ξ ω) := by
  have h : singleJump (fun _ ↦ (s : WithTop ι)) ξ = fun t ω ↦ if s ≤ t then ξ ω else 0 := by
    ext t ω
    simp [singleJump_apply]
  ext t ω
  simp [h, V.integral_ite_le_apply hs, singleJump_apply]

/-! #### Pathwise dependence -/

/-- `(V ●[B] X) t ω` depends only on the path of `X` at `ω` on `[⊥, t]`. -/
theorem integral_apply_congr (V : SimpleProcess E 𝓕) {X Y : ι → Ω → F} {t : ι} {ω : Ω}
    (h : ∀ s ≤ t, X s ω = Y s ω) : (V ●[B] X) t ω = (V ●[B] Y) t ω := by
  simp only [integral_apply, h _ (min_le_right _ t)]

/-- If `X s = Y s` almost surely for every `s ≤ t`, then the elementary integrals of a simple
process against `X` and `Y` are almost surely equal at time `t`. The null sets may depend on `s`:
the elementary integral only involves finitely many times. -/
theorem integral_apply_congr_ae (V : SimpleProcess E 𝓕) {X Y : ι → Ω → F} {t : ι} {P : Measure Ω}
    (h : ∀ s ≤ t, X s =ᵐ[P] Y s) : (V ●[B] X) t =ᵐ[P] (V ●[B] Y) t := by
  have hp : ∀ᵐ ω ∂P, ∀ p ∈ V.value.support,
      X (min p.2 t) ω = Y (min p.2 t) ω ∧ X (min p.1 t) ω = Y (min p.1 t) ω :=
    (Finset.eventually_all _).2 fun p _ ↦ (h _ (min_le_right _ _)).and (h _ (min_le_right _ _))
  filter_upwards [hp] with ω hω
  simp only [integral_apply]
  exact Finset.sum_congr rfl fun p hpV ↦ by rw [(hω p hpV).1, (hω p hpV).2]

/-- The elementary integral is constant after the right endpoints of the intervals of the simple
process. -/
theorem integral_apply_min_of_forall_snd_le (V : SimpleProcess E 𝓕) (X : ι → Ω → F) {T : ι}
    (hT : ∀ p ∈ V.value.support, p.2 ≤ T) (t : ι) : (V ●[B] X) (min T t) = (V ●[B] X) t := by
  ext ω
  simp only [integral_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← min_assoc, ← min_assoc, min_eq_left (hT p hp),
    min_eq_left ((V.le_of_mem_support_value p hp).trans (hT p hp))]

/-- `(V ●[B] X) t ω` depends only on the increments from `⊥` of the path of `X` at `ω` on
`[⊥, t]`. -/
theorem integral_apply_eq_of_sub_bot (V : SimpleProcess E 𝓕) {X Y : ι → Ω → F} {t : ι} {ω : Ω}
    (h : ∀ s ≤ t, X s ω - X ⊥ ω = Y s ω - Y ⊥ ω) : (V ●[B] X) t ω = (V ●[B] Y) t ω := by
  rw [← integral_sub_const_right V X (X ⊥), ← integral_sub_const_right V Y (Y ⊥)]
  exact V.integral_apply_congr h

/-- The increment of the elementary integral over `(s, t]` is the sum, over the intervals
`(a, b]` of `V`, of the heights paired with the increments of `X` between `s ⊔ (a ⊓ t)` and
`s ⊔ (b ⊓ t)`, the end points of the part of `(a, b]` in `(s, t]`. -/
theorem integral_apply_sub_integral_apply_eq_sum (V : SimpleProcess E 𝓕) (X : ι → Ω → F) {s t : ι}
    (hst : s ≤ t) (ω : Ω) :
    (V ●[B] X) t ω - (V ●[B] X) s ω = ∑ p ∈ V.value.support,
      B (V.value p ω) (X (max s (min p.2 t)) ω - X (max s (min p.1 t)) ω) := by
  have key (a : ι) : X (min a t) ω - X (min a s) ω = X (max s (min a t)) ω - X s ω := by
    simpa only [min_comm a] using apply_min_sub_apply_min (X · ω) hst a
  simp only [integral_apply, ← Finset.sum_sub_distrib, ← map_sub]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  rw [sub_sub_sub_comm, key, key, sub_sub_sub_cancel_right]

/-- The elementary integral at a fixed time and `ω` is continuous for the pointwise convergence
of the paths of the integrator. -/
theorem tendsto_integral_apply (V : SimpleProcess E 𝓕) {α : Type*} {l : Filter α}
    {X : α → ι → Ω → F} {Y : ι → Ω → F} {t : ι} {ω : Ω}
    (h : ∀ s ≤ t, Tendsto (fun n ↦ X n s ω) l (𝓝 (Y s ω))) :
    Tendsto (fun n ↦ (V ●[B] X n) t ω) l (𝓝 ((V ●[B] Y) t ω)) := by
  simp only [integral_apply]
  exact tendsto_finsetSum _ fun p _ ↦ ((B (V.value p ω)).continuous.tendsto _).comp
    ((h _ (min_le_right _ t)).sub (h _ (min_le_right _ t)))

/-- The elementary integral commutes with stopping at any random time:
`(V ●[B] X)^τ = V ●[B] X^τ`. -/
theorem stoppedProcess_integral (V : SimpleProcess E 𝓕) (X : ι → Ω → F)
    (τ : Ω → WithTop ι) :
    stoppedProcess (V ●[B] X) τ = (V ●[B] stoppedProcess X τ) := by
  ext t ω
  simp only [stoppedProcess, integral_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction τ ω with
  | top => simp only [WithTop.untopD_coe, min_top_right]
  | coe s => simp only [← WithTop.coe_min, WithTop.untopD_coe, min_assoc]

/-- The elementary integral commutes with `stopIndicator τ`, for any random time `τ`:
`1_{τ > ⊥} (V ●[B] X)^τ = V ●[B] (1_{τ > ⊥} X^τ)`. -/
theorem stopIndicator_integral (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (τ : Ω → WithTop ι) :
    stopIndicator τ (V ●[B] X) = (V ●[B] stopIndicator τ X) := by
  ext t ω
  simp only [stopIndicator_eq_indicator', stoppedProcess_integral]
  by_cases hω : ω ∈ {ω | ⊥ < τ ω}
  · rw [Set.indicator_of_mem hω]
    exact V.integral_apply_congr fun s _ ↦ (Set.indicator_of_mem hω _).symm
  · rw [Set.indicator_of_notMem hω]
    simp only [integral_apply, Set.indicator_of_notMem hω, sub_self, map_zero,
      Finset.sum_const_zero]

/-! #### Measurability and path regularity -/

/-- The elementary integral at time `t`, as a finite sum of random variables. -/
private theorem integral_eq_sum (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (t : ι) :
    (V ●[B] X) t =
      ∑ p ∈ V.value.support, fun ω ↦ B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) := by
  ext ω
  simp [integral_apply]

/-- If every `X t` is strongly measurable, so is every `(V ●[B] X) t`. -/
theorem stronglyMeasurable_integral (V : SimpleProcess E 𝓕) {X : ι → Ω → F}
    (hX : ∀ t, StronglyMeasurable (X t)) (t : ι) : StronglyMeasurable ((V ●[B] X) t) := by
  rw [integral_eq_sum]
  exact Finset.stronglyMeasurable_sum _ fun p _ ↦ B.continuous₂.comp_stronglyMeasurable
    (((V.stronglyMeasurable_value p).mono (𝓕.le _)).prodMk ((hX _).sub (hX _)))

/-- If every `X t` is almost everywhere strongly measurable, so is every `(V ●[B] X) t`. -/
theorem aestronglyMeasurable_integral (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {P : Measure Ω}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (t : ι) :
    AEStronglyMeasurable ((V ●[B] X) t) P := by
  rw [integral_eq_sum]
  exact Finset.aestronglyMeasurable_sum _ fun p _ ↦ B.aestronglyMeasurable_comp₂
    ((V.stronglyMeasurable_value p).mono (𝓕.le _)).aestronglyMeasurable ((hX _).sub (hX _))

/-- The elementary integral of a strongly adapted process is strongly adapted. -/
theorem stronglyAdapted_integral (V : SimpleProcess E 𝓕) {X : ι → Ω → F}
    (hX : StronglyAdapted 𝓕 X) : StronglyAdapted 𝓕 (V ●[B] X) := by
  intro t
  rw [integral_eq_sum]
  refine Finset.stronglyMeasurable_sum _ fun p hp ↦ ?_
  rcases le_total t p.1 with htp | hpt
  · -- the interval `(p.1, p.2]` starts after `t`: the increment of `X` vanishes
    have h2 : min p.2 t = t := min_eq_right (htp.trans (V.le_of_mem_support_value p hp))
    simp only [h2, min_eq_right htp, sub_self, map_zero]
    exact stronglyMeasurable_const
  · exact B.continuous₂.comp_stronglyMeasurable
      (((V.stronglyMeasurable_value p).mono (𝓕.mono hpt)).prodMk
        (((hX _).mono (𝓕.mono (min_le_right _ _))).sub ((hX _).mono (𝓕.mono (min_le_right _ _)))))

/-- If the paths of `X` are right-continuous, so are the paths of `V ●[B] X`. -/
theorem isRightContinuous_integral [TopologicalSpace ι] [OrderClosedTopology ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {ω : Ω} (hX : IsRightContinuous (X · ω)) :
    IsRightContinuous ((V ●[B] X) · ω) := by
  have hmin (s : ι) : IsRightContinuous fun t ↦ X (min s t) ω :=
    hX.comp_monotone (fun _ _ h ↦ min_le_min_left s h)
      (continuous_const.min continuous_id).isRightContinuous
  intro t
  simp only [integral_apply]
  exact tendsto_finsetSum _ fun p _ ↦
    ((hmin p.2).sub (hmin p.1)).continuous_comp (B (V.value p ω)).continuous t

/-- Let `X` have almost surely right-continuous paths and almost everywhere strongly measurable
values. The supremum, strictly before a stopping time, of the squared norm of an elementary integral
against `X` is almost everywhere measurable. -/
theorem aemeasurable_iSup_lt_eNorm_integral_sq [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {P : Measure Ω}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2) P := by
  refine aemeasurable_iSup_lt (fun t ↦ (V.aestronglyMeasurable_integral hX t).eNorm.pow_const 2) ?_
    fun t ↦ (𝓕.le t _ (hτ.measurableSet_gt t)).nullMeasurableSet
  filter_upwards [hX_rc] with ω hω t _
  exact (V.isRightContinuous_integral hω).continuous_comp
    ((ENNReal.continuous_pow 2).comp continuous_eNorm) t

/-- **Left values of the elementary integral.** Let `g a < t` be times which eventually pass every
`u < t`. If the path of `X` at `ω` tends to `l` along these times, then the path of `V ●[B] X` at
`ω` tends to `(V ●[B] X) t ω - B (V t ω) (X t ω - l)`: the jump of the integral at `t` is the
height of `V` at `t` paired with the jump of `X`. The times may stay at the predecessor of `t`, when
there is one, so that this statement applies to discrete time. -/
theorem tendsto_integral_of_forall_lt {α : Type*} {k : Filter α} {g : α → ι}
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {t : ι} {ω : Ω} {l : F}
    (hX : Tendsto (fun a ↦ X (g a) ω) k (𝓝 l)) (hgt : ∀ᶠ a in k, g a < t)
    (hg : ∀ u < t, ∀ᶠ a in k, u ≤ g a) :
    Tendsto (fun a ↦ (V ●[B] X) (g a) ω) k
      (𝓝 ((V ●[B] X) t ω - B (V t ω) (X t ω - l))) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · have hk : k = ⊥ := by simpa using hgt
    simp [hk]
  -- the limit of each term is computed by `Filter.Tendsto.comp_min_const_of_forall_lt`
  have hterm (p : ι × ι) :
      Tendsto (fun a ↦ B (V.value p ω) (X (min p.2 (g a)) ω - X (min p.1 (g a)) ω)) k
        (𝓝 (B (V.value p ω)
          ((if t ≤ p.2 then l else X p.2 ω) - if t ≤ p.1 then l else X p.1 ω))) := by
    simp only [min_comm p.2, min_comm p.1]
    exact ((B (V.value p ω)).continuous.tendsto _).comp
      ((hX.comp_min_const_of_forall_lt (f := (X · ω)) hgt hg p.2).sub
        (hX.comp_min_const_of_forall_lt (f := (X · ω)) hgt hg p.1))
  suffices hlim : (V ●[B] X) t ω - B (V t ω) (X t ω - l) = ∑ p ∈ V.value.support,
      B (V.value p ω) ((if t ≤ p.2 then l else X p.2 ω) - if t ≤ p.1 then l else X p.1 ω) by
    rw [hlim]
    simp only [integral_apply]
    exact tendsto_finsetSum _ fun p _ ↦ hterm p
  rw [integral_apply, V.apply_of_ne_bot ht, map_sum, sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp12 := V.le_of_mem_support_value p hp
  -- the three positions of `t` with respect to the interval `(p.1, p.2]`
  rcases le_or_gt t p.1 with h1 | h1
  · simp [h1, h1.trans hp12]
  rcases le_or_gt t p.2 with h2 | h2
  · simp only [min_eq_right h2, min_eq_left h1.le, ite_eq_left h2, ite_eq_right (not_le.mpr h1),
      Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2⟩), ← map_sub]
    abel_nf
  · simp [min_eq_left h1.le, min_eq_left h2.le, not_le.mpr h1, not_le.mpr h2]

/-- **Left limits of the elementary integral.** If the path of `X` at `ω` tends to `l` from the
left of `t`, then the path of `V ●[B] X` at `ω` tends to `(V ●[B] X) t ω - B (V t ω) (X t ω - l)`
from the left of `t`. These are topological left limits, so on a discrete index such as `ℕ` the
statement is vacuous; see `TauCeti.SimpleProcess.tendsto_integral_of_forall_lt`. -/
theorem tendsto_nhdsLT_integral [TopologicalSpace ι] [ClosedIicTopology ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {t : ι} {ω : Ω} {l : F}
    (hX : Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    Tendsto ((V ●[B] X) · ω) (𝓝[<] t) (𝓝 ((V ●[B] X) t ω - B (V t ω) (X t ω - l))) :=
  V.tendsto_integral_of_forall_lt hX self_mem_nhdsWithin
    fun _ hu ↦ mem_of_superset (Ioo_mem_nhdsLT hu) fun _ hs ↦ hs.1.le

/-- If the path of `X` at `ω` has a left limit at `t`, so does the path of `V ●[B] X`. -/
theorem exists_tendsto_nhdsLT_integral [TopologicalSpace ι] [ClosedIicTopology ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {t : ι} {ω : Ω}
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    ∃ l, Tendsto ((V ●[B] X) · ω) (𝓝[<] t) (𝓝 l) :=
  let ⟨_, hl⟩ := hX
  ⟨_, V.tendsto_nhdsLT_integral hl⟩

/-- If the paths of `X` are càdlàg, so are the paths of `V ●[B] X`. -/
theorem isCadlag_integral [TopologicalSpace ι] [OrderClosedTopology ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {ω : Ω} (hX : IsCadlag (X · ω)) :
    IsCadlag ((V ●[B] X) · ω) where
  isRightContinuous := V.isRightContinuous_integral hX.isRightContinuous
  tendsto_nhdsLT t := V.exists_tendsto_nhdsLT_integral (hX.tendsto_nhdsLT t)

/-- If the paths of `X` are continuous, so are the paths of `V ●[B] X`. -/
theorem continuous_integral [TopologicalSpace ι] [ContinuousInf ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {ω : Ω} (hX : Continuous (X · ω)) :
    Continuous ((V ●[B] X) · ω) := by
  have hmin (s : ι) : Continuous fun t ↦ X (min s t) ω :=
    hX.comp (continuous_const.inf continuous_id)
  simp only [integral_apply]
  exact continuous_finsetSum _ fun p _ ↦
    (B (V.value p ω)).continuous.comp ((hmin p.2).sub (hmin p.1))

/-- If a path of `X` has no jumps, neither has the path of `V ●[B] X`. -/
theorem hasNoJumps_integral [TopologicalSpace ι] [ContinuousInf ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {ω : Ω} (hX : HasNoJumps (X · ω)) :
    HasNoJumps ((V ●[B] X) · ω) where
  continuous := V.continuous_integral hX.continuous
  eq_of_covBy s t hst := by
    have h (a : ι) : X (max s (min a t)) ω = X s ω := by
      rcases hst.eq_or_eq (le_max_left s (min a t)) (max_le hst.le (min_le_right a t)) with h | h
      · rw [h]
      · rw [h, hX.eq_of_covBy hst]
    rw [← sub_eq_zero, V.integral_apply_sub_integral_apply_eq_sum X hst.le]
    simp [h]

/-- If `X s` is in `L^p` for every `s ≤ t`, so is `(V ●[B] X) t`. -/
theorem memLp_integral_apply (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {t : ι} {p : ℝ≥0∞}
    {P : Measure Ω} (hX : ∀ s ≤ t, MemLp (X s) p P) : MemLp ((V ●[B] X) t) p P := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  rw [integral_eq_sum]
  refine memLp_finsetSum' _ fun q _ ↦ ?_
  have hY := (hX _ (min_le_right q.2 t)).sub (hX _ (min_le_right q.1 t))
  have hv := ((V.stronglyMeasurable_value q).mono (𝓕.le _)).aestronglyMeasurable (μ := P)
  exact B.memLp_of_bilin p (memLp_top_of_bound hv C (Eventually.of_forall (hC q))) hY

/-- If the increments `X u - X s` are in `L^p` for every `u` in `[s, t]`, so is the increment
`(V ●[B] X) t - (V ●[B] X) s`. The values of `X` need not be in `L^p`. -/
theorem memLp_integral_apply_sub (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {s t : ι} {p : ℝ≥0∞}
    {P : Measure Ω} (hst : s ≤ t) (hX : ∀ u, s ≤ u → u ≤ t → MemLp (X u - X s) p P) :
    MemLp ((V ●[B] X) t - (V ●[B] X) s) p P := by
  -- The integrator `Y`, frozen before `s` and centered at `X s`, gives the same increment.
  let Y (u : ι) : Ω → F := X (max s u) - X s
  have hY (u : ι) (hu : u ≤ t) : MemLp (Y u) p P := hX _ (le_max_left _ _) (max_le hst hu)
  have h : (V ●[B] X) t - (V ●[B] X) s = (V ●[B] Y) t - (V ●[B] Y) s := by
    ext ω
    simp only [Pi.sub_apply, V.integral_apply_sub_integral_apply_eq_sum _ hst, Y,
      max_eq_right (le_max_left s _), sub_sub_sub_cancel_right]
  rw [h]
  exact (V.memLp_integral_apply hY).sub (V.memLp_integral_apply fun u hu ↦ hY u (hu.trans hst))

/-- If `X s` is integrable for every `s ≤ t`, so is `(V ●[B] X) t`. -/
theorem integrable_integral_apply (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {t : ι}
    {P : Measure Ω} (hX : ∀ s ≤ t, Integrable (X s) P) : Integrable ((V ●[B] X) t) P :=
  memLp_one_iff_integrable.1 <| V.memLp_integral_apply fun s hs ↦
    memLp_one_iff_integrable.2 (hX s hs)

/-! #### Predictability -/

/-- Every simple process is strongly predictable. -/
theorem isStronglyPredictable (V : SimpleProcess E 𝓕) : IsStronglyPredictable 𝓕 V := by
  have : Function.uncurry (V : ι → Ω → E) =
      (fun p : ι × Ω ↦ ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot p.2) p.1) +
        ∑ q ∈ V.value.support,
          fun p : ι × Ω ↦ (Set.Ioc q.1 q.2).indicator (fun _ ↦ V.value q p.2) p.1 := by
    ext ⟨t, ω⟩
    simp only [Function.uncurry_apply_pair, Pi.add_apply, Finset.sum_apply]
    exact coe_apply V t ω
  rw [IsStronglyPredictable, this]
  exact (StronglyMeasurable.indicator_prod V.stronglyMeasurable_valueBot
      fun _ hA ↦ measurableSet_predictable_singleton_bot_prod hA).add
    (Finset.stronglyMeasurable_sum _ fun q _ ↦
      𝓕.stronglyMeasurable_indicator_Ioc_predictable q.1 q.2 (V.stronglyMeasurable_value q))

/-- Every simple process is jointly strongly measurable in time and outcome. -/
theorem stronglyMeasurable_uncurry [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (V : SimpleProcess E 𝓕) : StronglyMeasurable (Function.uncurry V) :=
  V.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod

/-! ### Heights held up to a common time -/

/-- **The simple process of disjoint heights.** Hold finitely many heights `v d`, each known at time
`d`, over the intervals `(d, T]`. If their supports are pairwise disjoint, a common bound `K` of the
heights also bounds the simple process they form, although its intervals overlap. Its
elementary integrals are the sums of the heights paired with the increments of the integrator. -/
theorem exists_eq_sum_indicator_and_norm_le_of_disjoint {D : Finset ι} {T : ι}
    (hDT : ∀ d ∈ D, d ≤ T) {v : ι → Ω → E} (hv : ∀ d ∈ D, StronglyMeasurable[𝓕 d] (v d))
    {K : ℝ} (hK : 0 ≤ K) (hvK : ∀ d ∈ D, ∀ ω, ‖v d ω‖ ≤ K)
    (hdisj : (D : Set ι).PairwiseDisjoint fun d ↦ Function.support (v d)) :
    ∃ V : SimpleProcess E 𝓕,
      (∀ t ω, V t ω = ∑ d ∈ D, (Set.Ioc d T).indicator (fun _ ↦ v d ω) t) ∧
      (∀ t ω, ‖V t ω‖ ≤ K) ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (t : ι) (ω : Ω),
        (V ●[B] X) t ω = ∑ d ∈ D, B (v d ω) (X (min T t) ω - X (min d t) ω) := by
  classical
  let e : ι ↪ ι × ι := ⟨fun d ↦ (d, T), Prod.mk_left_injective T⟩
  let f : ι × ι →₀ Ω → E := (Finsupp.indicator D fun d _ ↦ v d).embDomain e
  have hf (p : ι × ι) (hp : p ∈ f.support) : ∃ d ∈ D, (d, T) = p ∧ f p = v d := by
    rw [Finsupp.support_embDomain, Finset.mem_map] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    have hdD : d ∈ D := Finsupp.support_indicator_subset _ _ hd
    exact ⟨d, hdD, rfl, (Finsupp.embDomain_apply_self _ _ _).trans (Finsupp.indicator_of_mem hdD _)⟩
  let V : SimpleProcess E 𝓕 :=
    { valueBot := 0
      value := f
      le_of_mem_support_value p hp := by
        obtain ⟨d, hd, rfl, -⟩ := hf p hp
        exact hDT d hd
      stronglyMeasurable_valueBot := stronglyMeasurable_zero
      stronglyMeasurable_value' p hp := by
        obtain ⟨d, hd, rfl, h⟩ := hf p hp
        exact h ▸ hv d hd
      bounded_valueBot := ⟨0, by simp⟩
      bounded_value := ⟨K, fun p hp ω ↦ by
        obtain ⟨d, hd, -, h⟩ := hf p hp
        exact h ▸ hvK d hd ω⟩ }
  have hVbot : V.valueBot = 0 := rfl
  have hVval : V.value = f := rfl
  have he (d : ι) : e d = (d, T) := rfl
  have hV (t : ι) (ω : Ω) : V t ω = ∑ d ∈ D, (Set.Ioc d T).indicator (fun _ ↦ v d ω) t := by
    rw [toFun, hVbot, hVval, Pi.zero_apply, Set.indicator_zero, zero_add, Finsupp.sum_embDomain,
      Finsupp.sum_indicator_index _ (by simp)]
    simp only [he]
  refine ⟨V, hV, fun t ω ↦ ?_, fun B X t ω ↦ ?_⟩
  · have h (d : ι) : (Set.Ioc d T).indicator (fun _ ↦ v d ω) t =
        (Function.support (v d)).indicator
          (fun ω ↦ (Set.Ioc d T).indicator (fun _ ↦ v d ω) t) ω := by
      by_cases hd : v d ω = 0 <;> simp [hd]
    rw [hV, Finset.sum_congr rfl fun d _ ↦ h d]
    exact hdisj.norm_sum_indicator_le hK fun d hd _ ↦
      (norm_indicator_le_norm_self _ _).trans (hvK d hd ω)
  · rw [integral, hVval, Finsupp.sum_embDomain, Finsupp.sum_indicator_index _ (by simp)]
    simp only [he]

/-! ### The integral of the simple process of a finite family of intervals -/

/-- The elementary integral of `ofFamily I a b c` is the sum of the heights `c i` paired with the
increments of the integrator over `(a i ∧ t, b i ∧ t]`. -/
theorem integral_ofFamily_apply {κ : Type*} {I : Finset κ} {a b : κ → ι} {c : κ → Ω → E}
    (hab : ∀ i ∈ I, a i ≤ b i) (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i))
    (hC : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (ofFamily I a b c hab hc hC ●[B] X) t ω =
      ∑ i ∈ I, B (c i ω) (X (min (b i) t) ω - X (min (a i) t) ω) := by
  rw [integral_apply]
  exact Finsupp.sum_finsetSum_single_index (a := fun i ↦ (a i, b i)) (m := c)
    (g := fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω)) (fun _ ↦ by simp)
    fun _ _ _ ↦ by simp

/-! ### Simple processes on `ℕ` -/

section Nat

variable {𝓕 : Filtration ℕ mΩ}

/-- On `ℕ`, the elementary integral of a simple process is the discrete stochastic integral
`∑_{k < t} B (V (k + 1)) (X (k + 1) - X k)`. -/
theorem integral_apply_eq_sum_range (V : SimpleProcess E 𝓕) (X : ℕ → Ω → F) (t : ℕ) (ω : Ω) :
    (V ●[B] X) t ω = ∑ k ∈ Finset.range t, B (V (k + 1) ω) (X (k + 1) ω - X k ω) := by
  refine (Finset.sum_range_induction _ (fun k ↦ (V ●[B] X) k ω)
    (by simpa only [Nat.bot_eq_zero, Pi.zero_apply] using congrFun (V.integral_bot X) ω)
    t fun k _ ↦ ?_).symm
  rw [← sub_eq_iff_eq_add', V.integral_apply_sub_integral_apply_eq_sum X k.le_succ,
    V.apply_of_ne_bot (by simp : k + 1 ≠ ⊥), map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp := V.le_of_mem_support_value p hp
  by_cases h : k + 1 ∈ Set.Ioc p.1 p.2
  · rw [Set.indicator_of_mem h, show max k (min p.2 (k + 1)) = k + 1 by grind,
      show max k (min p.1 (k + 1)) = k by grind]
  · rw [Set.indicator_of_notMem h,
      show max k (min p.2 (k + 1)) = max k (min p.1 (k + 1)) by grind]
    simp

omit [NormedSpace ℝ E] in
/-- The heights of `ofNat W n` at `p`: `W (k + 1)` at `(k, k + 1)` for `k < n`, and `0`
elsewhere. This specialises `Finsupp.finsetSum_single_apply_of_injOn` and
`Finsupp.finsetSum_single_apply_of_forall_ne` to the intervals `(k, k + 1]`. -/
private theorem sum_range_single_succ_apply (W : ℕ → Ω → E) (n : ℕ) (p : ℕ × ℕ) :
    (∑ k ∈ Finset.range n, Finsupp.single (k, k + 1) (W (k + 1))) p =
      if p.1 < n ∧ p.2 = p.1 + 1 then W (p.1 + 1) else 0 := by
  obtain ⟨i, j⟩ := p
  dsimp only
  split_ifs with h
  · obtain ⟨hi, rfl⟩ := h
    exact Finsupp.finsetSum_single_apply_of_injOn (fun _ _ _ _ e ↦ (Prod.mk.inj e).1) _
      (Finset.mem_range.2 hi)
  · refine Finsupp.finsetSum_single_apply_of_forall_ne _ fun k hk e ↦ h ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨Finset.mem_range.1 hk, rfl⟩

/-- On `ℕ`, the simple process with value `W 0` at `0` and height `W (k + 1)` on `(k, k + 1]`
for `k < n`, for heights `W (k + 1)` known at time `k` and bounded uniformly. -/
def ofNat (W : ℕ → Ω → E) (n : ℕ) (hW0 : StronglyMeasurable[𝓕 0] (W 0))
    (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1))) {C : ℝ}
    (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C) : SimpleProcess E 𝓕 where
  valueBot := W 0
  value := ∑ k ∈ Finset.range n, Finsupp.single (k, k + 1) (W (k + 1))
  le_of_mem_support_value p hp := by
    classical
    obtain ⟨k, -, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
    exact k.le_succ
  stronglyMeasurable_valueBot := hW0
  stronglyMeasurable_value' p _ := by
    rw [sum_range_single_succ_apply]
    split_ifs with hp
    · exact hW p.1 hp.1
    · exact stronglyMeasurable_zero
  bounded_valueBot := ⟨C, hC 0 n.zero_le⟩
  bounded_value := ⟨max 0 C, fun p _ ω ↦ by
    rw [sum_range_single_succ_apply]
    split_ifs with hp
    · exact (hC (p.1 + 1) hp.1 ω).trans (le_max_right _ _)
    · simp⟩

variable (W : ℕ → Ω → E) (n : ℕ) (hW0 : StronglyMeasurable[𝓕 0] (W 0))
  (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1))) {C : ℝ}
  (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)

@[simp] theorem valueBot_ofNat : (ofNat W n hW0 hW hC).valueBot = W 0 := (rfl)

@[simp] theorem value_ofNat :
    (ofNat W n hW0 hW hC).value = ∑ k ∈ Finset.range n, Finsupp.single (k, k + 1) (W (k + 1)) :=
  (rfl)

/-- A sum over the intervals of `ofNat W n`, of a function additive in the height, is the sum over
the intervals `(k, k + 1]` for `k < n`. -/
theorem sum_value_ofNat {M : Type*} [AddCommMonoid M] {g : ℕ × ℕ → (Ω → E) → M}
    (h_zero : ∀ p, g p 0 = 0) (h_add : ∀ p v w, g p (v + w) = g p v + g p w) :
    (ofNat W n hW0 hW hC).value.sum g = ∑ k ∈ Finset.range n, g (k, k + 1) (W (k + 1)) :=
  Finsupp.sum_finsetSum_single_index h_zero h_add

/-- The process of `ofNat W n` is `W` up to time `n`, and `0` after `n`. -/
theorem ofNat_apply (t : ℕ) (ω : Ω) :
    ofNat W n hW0 hW hC t ω = if t ≤ n then W t ω else 0 := by
  rcases t with _ | j
  · simpa using apply_bot (ofNat W n hW0 hW hC) ω
  rw [toFun, Set.indicator_of_notMem (by simp), zero_add,
    sum_value_ofNat _ _ _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by
      simp only [Pi.add_apply]; exact congrFun (Set.indicator_add _ _ _) _]
  have hsingle (k : ℕ) : (Set.Ioc k (k + 1)).indicator (fun _ ↦ W (k + 1) ω) (j + 1) =
      if j = k then W (j + 1) ω else 0 := by
    by_cases h : j = k
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact Set.indicator_of_notMem (by simp only [Set.mem_Ioc]; omega) _
  simp only [hsingle, Finset.sum_ite_eq, Finset.mem_range]
  exact if_congr (by omega) rfl rfl

/-- On `ℕ`, the elementary integral of `ofNat W n` is the discrete martingale transform
`∑_{k < min n t} B (W (k + 1)) (X (k + 1) - X k)`. -/
theorem integral_ofNat_apply (X : ℕ → Ω → F) (t : ℕ) (ω : Ω) :
    (ofNat W n hW0 hW hC ●[B] X) t ω =
      ∑ k ∈ Finset.range (min n t), B (W (k + 1) ω) (X (k + 1) ω - X k ω) := by
  rw [integral, sum_value_ofNat _ _ _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by simp,
    ← Finset.sum_range_add_sum_Ico _ (min_le_left n t),
    Finset.sum_eq_zero (s := Finset.Ico (min n t) n), add_zero]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : k < t := (Finset.mem_range.1 hk).trans_le (min_le_right n t)
    rw [min_eq_left (Nat.succ_le_of_lt hk), min_eq_left hk.le]
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.1 hk
    have hk : t ≤ k := by omega
    rw [min_eq_right (hk.trans k.le_succ), min_eq_right hk, sub_self, map_zero]

end Nat

/-! ### Real simple processes on `ℕ` -/

section RealNat

variable {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → ℝ) (n : ℕ)
  (hW0 : StronglyMeasurable[𝓕 0] (W 0))
  (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1))) {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)

/-- On `ℕ`, the elementary integral of the real simple process `ofNat W n` against a real process
`X` is the discrete martingale transform `∑_{k < min n t} W (k + 1) ω (X (k + 1) ω - X k ω)`. -/
theorem integral_real_ofNat_apply (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (ofNat W n hW0 hW hC ● X) t ω =
      ∑ k ∈ Finset.range (min n t), W (k + 1) ω * (X (k + 1) ω - X k ω) := by
  simp [integral_ofNat_apply]

/-- On `ℕ`, the elementary integral of the real simple process `ofNat W n` against a real process
`X` is the discrete martingale transform `t ↦ ∑_{k < min n t} W (k + 1) (X (k + 1) - X k)`. -/
theorem integral_real_ofNat (X : ℕ → Ω → ℝ) :
    (ofNat W n hW0 hW hC ● X) =
      fun t ↦ ∑ k ∈ Finset.range (min n t), W (k + 1) * (X (k + 1) - X k) := by
  ext t ω
  simp [integral_real_ofNat_apply]

/-- On `ℕ`, at time `n` the elementary integral of the real simple process `ofNat W n` against a
real process `X` is the discrete martingale transform `∑_{k < n} W (k + 1) (X (k + 1) - X k)`,
as in `MeasureTheory.Submartingale.sum_mul_sub'`. -/
theorem integral_real_ofNat_apply_self (X : ℕ → Ω → ℝ) :
    (ofNat W n hW0 hW hC ● X) n = ∑ k ∈ Finset.range n, W (k + 1) * (X (k + 1) - X k) := by
  simp only [integral_real_ofNat, min_self]

end RealNat

end SimpleProcess

end TauCeti
