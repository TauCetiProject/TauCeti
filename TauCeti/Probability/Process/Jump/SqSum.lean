/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.AEStronglyAdapted
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.StopIndicator
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.MeasureTheory.Measure.Stieltjes.Atomic
import TauCeti.Probability.Process.Filtration.Version
import TauCeti.Probability.Process.Jump.Adapted
import TauCeti.Probability.Process.Stieltjes.Basic
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Cumulative
import TauCeti.Topology.Order.Cadlag

/-!
# The sum of the squared jumps of a process

For a process `X` with values in a normed group, `MeasureTheory.jumpSqSum X t` is the sum
`∑_{s ≤ t} ‖X s - X₋ s‖²` of the squared jumps of `X` up to time `t`, with values in `[0, ∞]`. The
left value `X₋` is the left-limit process `MeasureTheory.leftLimProcess X`: at a time with a
predecessor it is the value at the predecessor, so on `ℕ` this is the sum of the squared increments
(`MeasureTheory.jumpSqSum_nat`). There is no jump at the initial time.

For a locally square-integrable martingale with values in a Hilbert space, this process and the
predictable quadratic variation together control the stochastic integral. It is also the jump part
of the quadratic variation of a semimartingale. For these uses it has to be an adapted,
nondecreasing and right-continuous process which increases exactly by the squared jumps.

The real-valued version `MeasureTheory.jumpSqSumReal X` is the sum on the paths where all the sums
are finite and `0` on the other paths, so that every path is nondecreasing and right-continuous, and
defines a Stieltjes measure.

## Main results

* `MeasureTheory.monotone_jumpSqSum`, `MeasureTheory.jumpSqSum_bot`: it is nondecreasing and
  vanishes at the initial time.
* `MeasureTheory.StronglyAdapted.adapted_jumpSqSum`: it is adapted when `X` is strongly adapted
  with càdlàg paths, for an arbitrary filtration.
* `MeasureTheory.continuousWithinAt_Ioi_jumpSqSum`, `MeasureTheory.isCadlag_toReal_jumpSqSum`: it is
  right-continuous at `t` if it is finite at some later time, and its paths are càdlàg when they are
  finite.
* `MeasureTheory.leftLimProcess_jumpSqSum`,
  `MeasureTheory.toReal_jumpSqSum_sub_leftLimProcess`: its left value at `t` is the sum of the
  squared jumps strictly before `t`, and if it is finite at `t`, its jump at `t` is the squared
  jump of `X`.
* `IsLowerSet.tsum_eNorm_sub_leftLimProcess_sq`: the sum of the squared jumps strictly before a
  random time is the supremum of its values before that time.
* `MeasureTheory.jumpSqSum_stoppedProcess`, `MeasureTheory.jumpSqSum_stopIndicator`: it commutes
  with stopping.
* `Isometry.jumpSqSum_comp`, `LinearIsometry.jumpSqSum_comp`: at time `t` it is invariant under
  isometries of the values, for a path with left limits at all times up to `t`.
* `MeasureTheory.monotone_jumpSqSumReal`, `MeasureTheory.isCadlag_jumpSqSumReal`: every path of the
  real-valued sum is nondecreasing and càdlàg.
* `TauCeti.AEStronglyAdapted.adapted_jumpSqSumReal`: it is adapted when `X` is a.e. strongly
  adapted, almost surely has càdlàg paths with finite sums, and the filtration is complete.
* `MeasureTheory.stieltjesMeasureOfMono_jumpSqSumReal`: when the sums are finite, its Stieltjes
  measure is atomic, with mass `‖X s - X₋ s‖²` at each time `s`.

Bounds on its expectation when `X` is a martingale are in
`TauCeti.Probability.Martingale.JumpSum`.

## Provenance

The definition and the list of its properties follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/QuadraticVariation.lean`, declaration `jumpSqSum`. The proofs
are different: they rest on the general theory of cumulative sums and of sums over jumps.

The definition of the real-valued sum `jumpSqSumReal` and a number of its properties follow the file
`BrownianMotion/SemimartingaleIntegral/MartingaleControl.lean` by Rémy Degenne at the same commit,
declarations `jumpSqSumReal`, `jumpSqSumReal_of_ne_top`, `jumpSqSumReal_nonneg`,
`jumpSqSumReal_const`, `monotone_jumpSqSumReal`, `isRightContinuous_jumpSqSumReal`,
`StronglyAdapted.jumpSqSumReal` and `jumpSqSumReal_linearIsometry_comp`. The proofs here were
written independently of that file.

`setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal` follows the declaration of the same name in
`BrownianMotion/SemimartingaleIntegral/IntegralQuadVariation.lean` by Rémy Degenne at the same
commit. That one integrates over `(⊥, t]`, while the one here integrates over an arbitrary set of
times. The proofs differ: that file compares the two measures on lower intervals, while here the
formula follows from the integral against the Stieltjes measure of a cumulative sum. Inequalities
for the atoms of this measure and for integrals against it are also in `MartingaleControl.lean`:
`enorm_jump_sq_le_stieltjesMeasureOfMono_jumpSqSumReal`, `sum_mul_enorm_jump_sq_le` and
`tsum_mul_enorm_jump_sq_le`.
-/

public section

open Filter Set
open scoped ENNReal Topology ProbabilityTheory

namespace MeasureTheory

section Defs

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace E] [Sub E] [ENorm E] {X : ι → Ω → E}
  {t : ι} {ω : Ω}

/-- The **sum of the squared jumps** `∑_{s ≤ t} ‖X s - X₋ s‖²` of a process `X` up to time `t`, with
values in `[0, ∞]`. The left value `X₋ s` is the one of `MeasureTheory.leftLimProcess`: the left
limit of the path, or its value at the predecessor of `s` when there is one. If `s` has no
predecessor and the path has no left limit at `s`, or if `s` is the least time, then
`X₋ s = X s`. -/
noncomputable def jumpSqSum (X : ι → Ω → E) (t : ι) (ω : Ω) : ℝ≥0∞ :=
  ∑' s : Iic t, ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2

/-- The definition of `jumpSqSum` as a sum over the times up to `t`. -/
theorem jumpSqSum_def (X : ι → Ω → E) (t : ι) (ω : Ω) :
    jumpSqSum X t ω = ∑' s : Iic t, ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 := (rfl)

/-- The sum of the squared jumps is nondecreasing in time. -/
theorem monotone_jumpSqSum (X : ι → Ω → E) (ω : Ω) : Monotone (jumpSqSum X · ω) := fun _ _ hst ↦
  tsum_mono_subtype (fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) (Iic_subset_Iic.2 hst)

/-- The squared jump at time `t` is at most the sum of the squared jumps up to time `t`. -/
theorem eNorm_sub_leftLimProcess_sq_le_jumpSqSum (X : ι → Ω → E) (t : ι) (ω : Ω) :
    ‖X t ω - leftLimProcess X t ω‖ₑ ^ 2 ≤ jumpSqSum X t ω :=
  le_tsum (fun s : Iic t ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) ⟨t, le_rfl⟩

/-- The sum of the squared jumps up to time `t` depends only on the path up to time `t`, even for
processes on different sample spaces. -/
theorem jumpSqSum_congr {Ω' : Type*} {Y : ι → Ω' → E} {ω' : Ω'} (h : ∀ s ≤ t, X s ω = Y s ω') :
    jumpSqSum X t ω = jumpSqSum Y t ω' :=
  tsum_congr fun s ↦ by
    rw [h s s.property, leftLimProcess_congr fun u hu ↦ h u (hu.trans s.property)]

/-- Indistinguishable processes have indistinguishable sums of squared jumps. -/
protected theorem _root_.ProbabilityTheory.Indistinguishable.jumpSqSum {_ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ι → Ω → E} (h : X ≡ᵐ[P] Y) : jumpSqSum X ≡ᵐ[P] jumpSqSum Y := by
  filter_upwards [h] with ω hω t using jumpSqSum_congr fun s _ ↦ hω s

/-- The sum of the squared jumps over a lower set `I` of times is the supremum of the sums of the
squared jumps up to the times of `I`. For `I = {s | s < τ ω}` this is the sum of the squared jumps
strictly before a random time `τ`, and for `I = univ` the sum of all the squared jumps. -/
theorem _root_.IsLowerSet.tsum_eNorm_sub_leftLimProcess_sq {I : Set ι} (hI : IsLowerSet I)
    (X : ι → Ω → E) (ω : Ω) :
    ∑' s : I, ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 = ⨆ t ∈ I, jumpSqSum X t ω :=
  hI.tsum_eq_iSup_tsum_Iic fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2

end Defs

section Values

variable {ι Ω E : Type*} [LinearOrder ι] [SeminormedAddCommGroup E]

/-- There is no jump at the initial time. -/
@[simp]
theorem jumpSqSum_bot [OrderBot ι] (X : ι → Ω → E) : jumpSqSum X ⊥ = 0 := by
  ext ω
  refine tsum_eq_zero_iff.2 fun ⟨s, hs⟩ ↦ ?_
  obtain rfl : s = ⊥ := le_bot_iff.1 hs
  simp

/-- The sum of the squared jumps up to time `t` is a sum over `(⊥, t]`, since there is no jump at
the initial time. -/
theorem jumpSqSum_eq_tsum_Ioc [OrderBot ι] (X : ι → Ω → E) (t : ι) (ω : Ω) :
    jumpSqSum X t ω = ∑' s : Ioc ⊥ t, ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 := by
  rw [jumpSqSum_def, ← CompleteLattice.summable.tsum_Iic_add_tsum_Ioc
    (φ := fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) CompleteLattice.summable bot_le,
    ← jumpSqSum_def, jumpSqSum_bot, Pi.zero_apply, zero_add]

/-- On `ℕ`, the jumps are the increments. -/
theorem jumpSqSum_nat (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    jumpSqSum X n ω = ∑ k ∈ Finset.range n, ‖X (k + 1) ω - X k ω‖ₑ ^ 2 := by
  rw [jumpSqSum_def, ← Finset.coe_Iic, ← Nat.range_succ_eq_Iic,
    Finset.tsum_subtype' _ fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2, Finset.sum_range_succ']
  simp

/-- The sum of the squared jumps up to time `t` is invariant under an isometry of the values, for a
path with left limits up to time `t`. -/
theorem _root_.Isometry.jumpSqSum_comp [TopologicalSpace ι] [OrderTopology ι] {F : Type*}
    [SeminormedAddCommGroup F] {g : E → F} (hg : Isometry g) {X : ι → Ω → E} {t : ι} {ω : Ω}
    (hX : ∀ s ≤ t, ∃ l, Tendsto (X · ω) (𝓝[<] s) (𝓝 l)) :
    jumpSqSum (fun t ω ↦ g (X t ω)) t ω = jumpSqSum X t ω := by
  refine tsum_congr fun s ↦ congrArg (· ^ 2) ?_
  by_cases hs : IsMin (s : ι)
  · simp [leftLimProcess_of_isMin hs]
  -- Both sides are the limit of `‖X s ω - X u ω‖ₑ` as `u` increases to `s`.
  have : Nonempty (Iio (s : ι)) := nonempty_subtype.2 (not_isMin_iff.1 hs)
  obtain ⟨l, hl⟩ := hX s s.property
  have hXs := tendsto_coe_Iio_leftLimProcess ⟨l, hl⟩
  have hgs := tendsto_coe_Iio_leftLimProcess (X := fun t ω ↦ g (X t ω))
    ⟨g l, (hg.continuous.tendsto l).comp hl⟩
  refine tendsto_nhds_unique (tendsto_const_nhds.sub hgs).eNorm
    ((tendsto_const_nhds (x := X s ω)).sub hXs |>.eNorm.congr fun u ↦ ?_)
  rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, hg.edist_eq]

/-- The sum of the squared jumps up to time `t` is invariant under a linear isometry of the values,
possibly semilinear, for a path with left limits up to time `t`. -/
theorem _root_.LinearIsometry.jumpSqSum_comp [TopologicalSpace ι] [OrderTopology ι] {R S F : Type*}
    [Semiring R] [Semiring S] {σ : R →+* S} [SeminormedAddCommGroup F] [Module R E] [Module S F]
    (L : E →ₛₗᵢ[σ] F) {X : ι → Ω → E} {t : ι} {ω : Ω}
    (hX : ∀ s ≤ t, ∃ l, Tendsto (X · ω) (𝓝[<] s) (𝓝 l)) :
    jumpSqSum (fun t ω ↦ L (X t ω)) t ω = jumpSqSum X t ω :=
  L.isometry.jumpSqSum_comp hX

/-- A process constant in time has no jumps. -/
@[simp]
theorem jumpSqSum_const (Y : Ω → E) : jumpSqSum (fun _ : ι ↦ Y) = 0 := by
  ext t ω
  have h (s : Iic t) : ‖Y ω - leftLimProcess (fun _ : ι ↦ Y) s ω‖ₑ = 0 :=
    eNorm_sub_leftLimProcess_eq_zero_of_tendsto (X := fun _ ↦ Y) tendsto_const_nhds
  simp [jumpSqSum_def, h]

/-- The zero process has no jumps. -/
@[simp]
theorem jumpSqSum_zero : jumpSqSum (0 : ι → Ω → E) = 0 :=
  jumpSqSum_const 0

end Values

section Regularity

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [TopologicalSpace E] [Sub E] [ENorm E]
  {X : ι → Ω → E} {t T : ι} {ω : Ω}

/-- The sum of the squared jumps is right-continuous at `t` if it is finite at some time after
`t`. -/
theorem continuousWithinAt_Ioi_jumpSqSum [ClosedIciTopology ι] (htT : t < T)
    (hT : jumpSqSum X T ω ≠ ∞) :
    ContinuousWithinAt (jumpSqSum X · ω) (Ioi t) t :=
  ENNReal.tendsto_tsum_Iic_nhdsGT (φ := fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) htT hT

/-- The limit from the left at `t` of the sum of the squared jumps is the sum of the squared jumps
strictly before `t`, even if it is infinite. -/
theorem tendsto_jumpSqSum_nhdsLT [ClosedIicTopology ι] (X : ι → Ω → E) (t : ι) (ω : Ω) :
    Tendsto (jumpSqSum X · ω) (𝓝[<] t)
      (𝓝 (∑' s : Iio t, ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2)) :=
  ENNReal.tendsto_tsum_Iic_nhdsLT (fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) t

/-- If the sums of the squared jumps are finite, the real-valued sum has càdlàg paths. -/
theorem isCadlag_toReal_jumpSqSum [OrderTopology ι] (h : ∀ t, jumpSqSum X t ω ≠ ∞) :
    IsCadlag fun t ↦ (jumpSqSum X t ω).toReal :=
  (ENNReal.monotone_toReal_tsum_Iic (φ := fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) h).isCadlag
    (ENNReal.isRightContinuous_toReal_tsum_Iic
      (φ := fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) h)

end Regularity

section Jumps

variable {ι Ω E : Type*} [LinearOrder ι] [SeminormedAddCommGroup E] {X : ι → Ω → E} {t : ι} {ω : Ω}

/-- The left value at `t` of the sum of the squared jumps is the sum of the squared jumps strictly
before `t`, even if it is infinite. -/
theorem leftLimProcess_jumpSqSum (X : ι → Ω → E) (t : ι) (ω : Ω) :
    leftLimProcess (jumpSqSum X) t ω = ∑' s : Iio t, ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 := by
  by_cases ht : IsMin t
  · have h (s : Iic t) : ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 = 0 := by
      rw [leftLimProcess_of_isMin (ht.mono s.property)]
      simp
    rw [leftLimProcess_of_isMin ht, jumpSqSum_def, ht.Iio_eq]
    simp [h]
  by_cases hcov : ∃ p, p ⋖ t
  · obtain ⟨p, hp⟩ := hcov
    rw [leftLimProcess_of_covBy hp, jumpSqSum_def, hp.Iio_eq]
  · let _ : TopologicalSpace ι := Preorder.topology ι
    have : OrderTopology ι := ⟨rfl⟩
    exact leftLimProcess_eq_of_tendsto ht ((tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).2
      (tendsto_jumpSqSum_nhdsLT X t ω))

/-- The sum of the squared jumps increases at `t` by the squared jump at `t`. -/
theorem leftLimProcess_jumpSqSum_add (X : ι → Ω → E) (t : ι) (ω : Ω) :
    leftLimProcess (jumpSqSum X) t ω + ‖X t ω - leftLimProcess X t ω‖ₑ ^ 2 = jumpSqSum X t ω := by
  rw [leftLimProcess_jumpSqSum]
  exact CompleteLattice.summable.tsum_Iio_add_eq_tsum_Iic
    (φ := fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2)

/-- The left value at `t` of the real-valued sum of the squared jumps is the real value of the left
value, if the sum is finite at time `t`. -/
theorem leftLimProcess_toReal_jumpSqSum (h : jumpSqSum X t ω ≠ ∞) :
    leftLimProcess (fun t ω ↦ (jumpSqSum X t ω).toReal) t ω =
      (leftLimProcess (jumpSqSum X) t ω).toReal := by
  by_cases ht : IsMin t
  · rw [leftLimProcess_of_isMin ht, leftLimProcess_of_isMin ht]
  · let _ : TopologicalSpace ι := Preorder.topology ι
    have : OrderTopology ι := ⟨rfl⟩
    refine leftLimProcess_eq_of_tendsto ht ((ENNReal.tendsto_toReal ?_).comp
      (tendsto_coe_Iio_leftLimProcess ⟨_, tendsto_jumpSqSum_nhdsLT X t ω⟩))
    exact ne_top_of_le_ne_top h (le_self_add.trans_eq (leftLimProcess_jumpSqSum_add X t ω))

/-- **The jumps of the sum of the squared jumps** are the squared jumps, at the times where the sum
is finite. -/
theorem toReal_jumpSqSum_sub_leftLimProcess (h : jumpSqSum X t ω ≠ ∞) :
    (jumpSqSum X t ω).toReal - leftLimProcess (fun t ω ↦ (jumpSqSum X t ω).toReal) t ω =
      ‖X t ω - leftLimProcess X t ω‖ ^ 2 := by
  have hadd := leftLimProcess_jumpSqSum_add X t ω
  rw [leftLimProcess_toReal_jumpSqSum h, sub_eq_iff_eq_add', ← hadd, ENNReal.toReal_add
    (ne_top_of_le_ne_top h (le_self_add.trans_eq hadd)) (by simp)]
  simp

end Jumps

section Stopping

variable {ι Ω E : Type*} [LinearOrder ι] [SeminormedAddCommGroup E]

/-- **The sum of the squared jumps of a stopped process** is the stopped sum of the squared
jumps. -/
theorem jumpSqSum_stoppedProcess [Nonempty ι] (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    jumpSqSum (stoppedProcess X τ) = stoppedProcess (jumpSqSum X) τ := by
  ext t ω
  rcases le_or_gt (t : WithTop ι) (τ ω) with h | h
  · rw [stoppedProcess_eq_of_le h]
    exact jumpSqSum_congr fun s hs ↦ stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hs).trans h)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
  have hrt : r < t := WithTop.coe_lt_coe.1 (hr ▸ h)
  have hle {s : ι} (hs : s ≤ r) : stoppedProcess X τ s ω = X s ω :=
    stoppedProcess_eq_of_le (hr ▸ WithTop.coe_le_coe.2 hs)
  have hge {s : ι} (hs : r ≤ s) : stoppedProcess X τ s ω = X r ω :=
    (stoppedProcess_eq_of_ge (hr ▸ WithTop.coe_le_coe.2 hs)).trans (stoppedValue_of_eq hr.symm)
  -- The stopped path is constant from `r` on, so it does not jump after `r`.
  have hjump (s : Ioc r t) :
      ‖stoppedProcess X τ s ω - leftLimProcess (stoppedProcess X τ) s ω‖ₑ = 0 := by
    refine eNorm_sub_leftLimProcess_eq_zero_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (⟨r, s.property.1⟩ : Iio (s : ι))] with u hu
    exact (hge s.property.1.le).trans (hge hu).symm
  rw [(stoppedProcess_eq_of_ge h.le).trans (stoppedValue_of_eq hr.symm),
    ← jumpSqSum_congr (X := stoppedProcess X τ) fun s hs ↦ hle hs, jumpSqSum_def,
    ← CompleteLattice.summable.tsum_Iic_add_tsum_Ioc
      (φ := fun s ↦ ‖stoppedProcess X τ s ω - leftLimProcess (stoppedProcess X τ) s ω‖ₑ ^ 2)
      CompleteLattice.summable hrt.le, ← jumpSqSum_def]
  simp [hjump]

/-- The sum of the squared jumps of `1_{τ > ⊥} X^τ` is `1_{τ > ⊥} (∑ ‖ΔX‖²)^τ`. -/
theorem jumpSqSum_stopIndicator [OrderBot ι] (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    jumpSqSum (stopIndicator τ X) = stopIndicator τ (jumpSqSum X) := by
  ext t ω
  by_cases h : ⊥ < τ ω
  · have hmem : ω ∈ {ω | ⊥ < τ ω} := h
    rw [stopIndicator_eq_indicator, indicator_of_mem hmem, ← jumpSqSum_stoppedProcess]
    exact jumpSqSum_congr fun s _ ↦ by rw [stopIndicator_eq_indicator, indicator_of_mem hmem]
  · have h' : τ ω = ⊥ := not_bot_lt_iff.1 h
    rw [stopIndicator_apply_of_eq_bot h', jumpSqSum_congr (Y := (0 : ι → Ω → E)) (ω' := ω)
      fun s _ ↦ stopIndicator_apply_of_eq_bot h', jumpSqSum_zero]
    rfl

end Stopping

section Measurability

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [SeminormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
  {X : ι → Ω → E}

/-- **The sum of the squared jumps of a strongly adapted càdlàg process is adapted.** The filtration
is arbitrary. -/
theorem StronglyAdapted.adapted_jumpSqSum {ℱ : Filtration ι mΩ} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsCadlag (X · ω)) : Adapted ℱ (jumpSqSum X) := by
  borelize ι
  exact StronglyAdapted.adapted <| hX.stronglyAdapted_tsum_Iic_comp_leftLimProcess
    (φ := fun q : Unit × E × E ↦ ‖q.2.2 - q.2.1‖ₑ ^ 2) hc (isStronglyProgressive_const ℱ ())
    ((ENNReal.continuous_pow 2).comp (by fun_prop)) (by simp) fun _ _ ↦ CompleteLattice.summable

/-- The sum of the squared jumps of a process which is strongly measurable at each time and has
almost surely càdlàg paths is almost everywhere measurable. -/
theorem aemeasurable_jumpSqSum {P : Measure Ω} (hX : ∀ t, StronglyMeasurable (X t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (t : ι) : AEMeasurable (jumpSqSum X t) P := by
  -- Replace `X` by an indistinguishable process with càdlàg paths.
  have hX' : StronglyAdapted (Filtration.const ι mΩ le_rfl) X := hX
  obtain ⟨Y, hY, hYc, hXY⟩ :=
    hX'.exists_ambientNullAugmentation_indist_forall_of_ae ⟨fun _ ↦ 0, .const⟩ hc
  exact ⟨_, (hY.adapted_jumpSqSum hYc).measurable, hXY.jumpSqSum.ae_eq_eval t⟩

end Measurability

section Real

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace E] [Sub E] [ENorm E] {X : ι → Ω → E}
  {t u : ι} {ω : Ω}

open Classical in
/-- The **sum of the squared jumps** `∑_{s ≤ t} ‖X s - X₋ s‖²` of a process `X` up to time `t`, with
real values. On a path whose sums `MeasureTheory.jumpSqSum` are finite at all times it is their real
value, and on the other paths it is `0` at all times, so that every path is nondecreasing. -/
noncomputable def jumpSqSumReal (X : ι → Ω → E) (t : ι) (ω : Ω) : ℝ :=
  if ∀ u, jumpSqSum X u ω ≠ ∞ then (jumpSqSum X t ω).toReal else 0

open Classical in
/-- The definition of `jumpSqSumReal` as the real value of `jumpSqSum`, on the paths where all the
sums are finite. -/
theorem jumpSqSumReal_def (X : ι → Ω → E) (t : ι) (ω : Ω) :
    jumpSqSumReal X t ω = if ∀ u, jumpSqSum X u ω ≠ ∞ then (jumpSqSum X t ω).toReal else 0 := (rfl)

/-- On a path whose sums of squared jumps are finite at all times, `jumpSqSumReal` is the real value
of `jumpSqSum`. -/
theorem jumpSqSumReal_of_forall_ne_top (h : ∀ u, jumpSqSum X u ω ≠ ∞) :
    jumpSqSumReal X t ω = (jumpSqSum X t ω).toReal :=
  ite_eq_left h

/-- On a path with an infinite sum of squared jumps, `jumpSqSumReal` vanishes at all times. -/
theorem jumpSqSumReal_of_eq_top (h : jumpSqSum X u ω = ∞) : jumpSqSumReal X t ω = 0 :=
  ite_eq_right fun h' ↦ h' u h

/-- The real-valued sum of the squared jumps is nonnegative. -/
@[simp]
theorem jumpSqSumReal_nonneg (X : ι → Ω → E) (t : ι) (ω : Ω) : 0 ≤ jumpSqSumReal X t ω := by
  unfold jumpSqSumReal
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

/-- The real-valued sum of the squared jumps is nondecreasing in time. -/
theorem monotone_jumpSqSumReal (X : ι → Ω → E) (ω : Ω) : Monotone (jumpSqSumReal X · ω) := by
  intro s t hst
  simp only [jumpSqSumReal]
  split_ifs with h
  exacts [ENNReal.toReal_mono (h t) (monotone_jumpSqSum X ω hst), le_rfl]

/-- `jumpSqSumReal` at a sample point depends only on the path of `jumpSqSum` there. -/
private theorem jumpSqSumReal_congr {Ω' F : Type*} [TopologicalSpace F] [Sub F] [ENorm F]
    {Y : ι → Ω' → F} {ω' : Ω'}
    (h : ∀ u, jumpSqSum X u ω = jumpSqSum Y u ω') :
    jumpSqSumReal X t ω = jumpSqSumReal Y t ω' := by
  classical
  simp only [jumpSqSumReal_def]
  exact ite_congr (propext (forall_congr' fun u ↦ by rw [h u])) (fun _ ↦ by rw [h t]) fun _ ↦ rfl

/-- Indistinguishable processes have indistinguishable real-valued sums of squared jumps. -/
protected theorem _root_.ProbabilityTheory.Indistinguishable.jumpSqSumReal {_ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ι → Ω → E} (h : X ≡ᵐ[P] Y) : jumpSqSumReal X ≡ᵐ[P] jumpSqSumReal Y := by
  filter_upwards [h.jumpSqSum] with ω hω t
  exact jumpSqSumReal_congr hω

/-- The paths of the real-valued sum of the squared jumps are càdlàg. -/
theorem isCadlag_jumpSqSumReal [TopologicalSpace ι] [OrderTopology ι] (X : ι → Ω → E) (ω : Ω) :
    IsCadlag (jumpSqSumReal X · ω) := by
  by_cases h : ∀ u, jumpSqSum X u ω ≠ ∞
  · simp only [jumpSqSumReal_of_forall_ne_top h]
    exact isCadlag_toReal_jumpSqSum h
  · simp only [jumpSqSumReal, ite_eq_right h]
    exact .const

/-- The paths of the real-valued sum of the squared jumps are right-continuous. -/
theorem isRightContinuous_jumpSqSumReal [TopologicalSpace ι] [OrderTopology ι] (X : ι → Ω → E)
    (ω : Ω) : IsRightContinuous (jumpSqSumReal X · ω) :=
  (isCadlag_jumpSqSumReal X ω).isRightContinuous

end Real

section RealValues

variable {ι Ω E : Type*} [LinearOrder ι] [SeminormedAddCommGroup E] {X : ι → Ω → E} {t : ι} {ω : Ω}

/-- The real-valued sum of the squared jumps vanishes at the initial time. -/
@[simp]
theorem jumpSqSumReal_bot [OrderBot ι] (X : ι → Ω → E) : jumpSqSumReal X ⊥ = 0 := by
  ext ω
  simp [jumpSqSumReal]

/-- A process constant in time has a vanishing real-valued sum of squared jumps. -/
@[simp]
theorem jumpSqSumReal_const (Y : Ω → E) : jumpSqSumReal (fun _ : ι ↦ Y) = 0 := by
  ext t ω
  simp [jumpSqSumReal]

/-- The zero process has a vanishing real-valued sum of squared jumps. -/
@[simp]
theorem jumpSqSumReal_zero : jumpSqSumReal (0 : ι → Ω → E) = 0 :=
  jumpSqSumReal_const 0

/-- The real-valued sum of the squared jumps is invariant under an isometry of the values, for a
path with left limits. -/
theorem _root_.Isometry.jumpSqSumReal_comp [TopologicalSpace ι] [OrderTopology ι] {F : Type*}
    [SeminormedAddCommGroup F] {g : E → F} (hg : Isometry g)
    (hX : ∀ s, ∃ l, Tendsto (X · ω) (𝓝[<] s) (𝓝 l)) :
    jumpSqSumReal (fun t ω ↦ g (X t ω)) t ω = jumpSqSumReal X t ω := by
  exact jumpSqSumReal_congr fun _ ↦ hg.jumpSqSum_comp fun s _ ↦ hX s

/-- The real-valued sum of the squared jumps is invariant under a linear isometry of the values,
possibly semilinear, for a path with left limits. -/
theorem _root_.LinearIsometry.jumpSqSumReal_comp [TopologicalSpace ι] [OrderTopology ι]
    {R S F : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [SeminormedAddCommGroup F]
    [Module R E] [Module S F] (L : E →ₛₗᵢ[σ] F) (hX : ∀ s, ∃ l, Tendsto (X · ω) (𝓝[<] s) (𝓝 l)) :
    jumpSqSumReal (fun t ω ↦ L (X t ω)) t ω = jumpSqSumReal X t ω :=
  L.isometry.jumpSqSumReal_comp hX

/-- **The jumps of the real-valued sum of the squared jumps** are the squared jumps, on a path whose
sums are finite. -/
theorem jumpSqSumReal_sub_leftLimProcess (h : ∀ u, jumpSqSum X u ω ≠ ∞) :
    jumpSqSumReal X t ω - leftLimProcess (jumpSqSumReal X) t ω =
      ‖X t ω - leftLimProcess X t ω‖ ^ 2 := by
  rw [jumpSqSumReal_of_forall_ne_top h,
    leftLimProcess_congr (Y := fun t ω ↦ (jumpSqSum X t ω).toReal)
      fun _ _ ↦ jumpSqSumReal_of_forall_ne_top h]
  exact toReal_jumpSqSum_sub_leftLimProcess (h t)

end RealValues

section Atom

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SeminormedAddCommGroup E]
  {X : ι → Ω → E} {ω : Ω}

/-- On a path whose sums of squared jumps are finite, the Stieltjes measure of `jumpSqSumReal` has
mass `‖X s - X₋ s‖²` at the time `s`. -/
theorem stieltjesMeasureOfMono_jumpSqSumReal_singleton (h : ∀ u, jumpSqSum X u ω ≠ ∞) (s : ι) :
    TauCeti.stieltjesMeasureOfMono (jumpSqSumReal X · ω) {s} =
      ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 := by
  rw [(monotone_jumpSqSumReal X ω).stieltjesMeasureOfMono_singleton_eq_ofReal_sub_leftLimProcess
    (A := jumpSqSumReal X) (isRightContinuous_jumpSqSumReal X ω),
    jumpSqSumReal_sub_leftLimProcess h, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Atom

section Stieltjes

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [SeminormedAddCommGroup E] {X : ι → Ω → E} {ω : Ω}

/-- On a path whose sums of squared jumps are finite, the Stieltjes measure of `jumpSqSumReal` is
the atomic measure with mass `‖X s - X₋ s‖²` at each time `s`. -/
theorem stieltjesMeasureOfMono_jumpSqSumReal (h : ∀ u, jumpSqSum X u ω ≠ ∞) :
    TauCeti.stieltjesMeasureOfMono (jumpSqSumReal X · ω) =
      Measure.sum fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 • Measure.dirac s := by
  simp only [jumpSqSumReal_of_forall_ne_top h, jumpSqSum_def]
  refine TauCeti.stieltjesMeasureOfMono_toReal_tsum_Iic_of_eq_zero_on_botSet
    (φ := fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2) h fun b hb ↦ ?_
  simp [leftLimProcess_of_isMin hb.isMin]

/-- **Integrals against the sum of the squared jumps are sums over the jumps**: on a path whose sums
of squared jumps are finite, the integral of `g` over a set `S` of times against the Stieltjes
measure of `jumpSqSumReal` is `∑_{s ∈ S} ‖X s - X₋ s‖² g s`. -/
theorem setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal (h : ∀ u, jumpSqSum X u ω ≠ ∞)
    (g : ι → ℝ≥0∞) (S : Set ι) :
    ∫⁻ s in S, g s ∂TauCeti.stieltjesMeasureOfMono (jumpSqSumReal X · ω) =
      ∑' s : S, ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 * g s := by
  set φ : ι → ℝ≥0∞ := fun s ↦ ‖X s ω - leftLimProcess X s ω‖ₑ ^ 2 with hφ
  have hJ : (jumpSqSumReal X · ω) = fun t ↦ (∑' s : Iic t, φ s).toReal :=
    funext fun _ ↦ jumpSqSumReal_of_forall_ne_top h
  rw [hJ, TauCeti.setLIntegral_stieltjesMeasureOfMono_toReal_tsum_Iic (φ := φ) h]
  -- There is no jump at a bottom element.
  exact (tsum_setElem_eq_tsum_setElem_sdiff (f := fun s ↦ φ s * g s) S botSet fun b hb ↦ by
    simp [hφ, leftLimProcess_of_isMin (IsBot.isMin hb)]).symm

end Stieltjes

section RealMeasurability

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [SeminormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
  {X : ι → Ω → E}

/-- **The real-valued sum of the squared jumps is adapted** if `X` is a.e. strongly adapted, almost
surely has càdlàg paths with finite sums of squared jumps, and the filtration is complete. -/
theorem _root_.TauCeti.AEStronglyAdapted.adapted_jumpSqSumReal {ℱ : Filtration ι mΩ}
    {P : Measure Ω} [ℱ.IsComplete P] (hX : TauCeti.AEStronglyAdapted X ℱ P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (h : ∀ᵐ ω ∂P, ∀ u, jumpSqSum X u ω ≠ ∞) :
    Adapted ℱ (jumpSqSumReal X) := by
  -- Replace `X` by an indistinguishable adapted process all of whose paths are càdlàg.
  have hcZ : ∀ᵐ ω ∂P, IsCadlag (hX.mk X · ω) := by
    filter_upwards [hc, hX.indist_mk] with ω hω hω'
    simpa only [hω'] using hω
  obtain ⟨Y, hY, hYc, hZY⟩ :=
    hX.stronglyAdapted_mk.exists_indist_forall_of_ae ⟨fun _ ↦ 0, .const⟩ hcZ
  intro t s hs
  have heq : jumpSqSumReal X t =ᵐ[P] fun ω ↦ (jumpSqSum Y t ω).toReal := by
    filter_upwards [h, (hX.indist_mk.trans hZY).jumpSqSum] with ω hω hω'
    rw [jumpSqSumReal_of_forall_ne_top hω, hω' t]
  exact Filtration.IsComplete.measurableSet_of_ae_eq
    ((hY.adapted_jumpSqSum hYc t).ennreal_toReal hs) (heq.preimage s)

end RealMeasurability

end MeasureTheory
