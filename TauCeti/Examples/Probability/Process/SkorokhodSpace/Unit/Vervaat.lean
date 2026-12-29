/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.ContinuousMap.Vervaat
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Vervaat

import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Examples of Vervaat transforms of càdlàg paths

The Vervaat transform `TauCeti.CadlagUnit.vervaat` is computed on step paths of partial sums. For
the increments `-1, 1, -1`, whose partial sums `0, -1, 0, -1` first reach their minimum at the index
`1`, it is the step path of the rotated increments `1, -1, -1`. For the increments `1, -2`, the
first minimum is at the last index and the transform fixes the path.

The path `t ↦ t` is its own transform as a càdlàg path, but its transform as a continuous path is
`0`, because `ContinuousMap.vervaat` first removes the linear drift.

Three examples show that hypotheses are needed:

* in `TauCeti.CadlagUnit.vervaat_unitStepPath_sum_take`, the scale `B` cannot be negative: with the
  increments `-1, 1` and `B = -1` the transform fixes the path, although the partial sums first
  reach their minimum at the index `1`;
* in `TauCeti.CadlagUnit.continuousAt_vervaat`, the time at which the path reaches its infimum must
  be unique: the transform is not continuous at the path
  `TauCeti.Examples.Vervaat.twoValleys 0`, which has two minimum times;
* in `MeasureTheory.TendstoInDistribution.cadlagUnit_vervaat`, the Vervaat transform must be
  continuous at almost every path of the limit: the paths `TauCeti.Examples.Vervaat.twoValleys ε`
  converge in law to `TauCeti.Examples.Vervaat.twoValleys 0`, but their transforms do not.

The last example is this theorem with explicit conditions on the paths of the limit.
-/

public section

open Filter Function MeasureTheory Measure TauCeti.Examples.Vervaat Topology
open scoped NNReal

namespace TauCeti.CadlagUnit

/-- The increments `-1, 1, -1` are rotated by one step. -/
example : vervaat (unitStepPath 3 fun j ↦ (([-1, 1, -1] : List ℝ).take j).sum) =
    unitStepPath 3 fun j ↦ (([1, -1, -1] : List ℝ).take j).sum := by
  simpa using vervaat_unitStepPath_sum_take (x := [-1, 1, -1]) (i := 1) zero_le_one
    (fun j hj ↦ by interval_cases j; simp) fun j _ hj ↦ by
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp

/-- The step path of the increments `1, -1, -1` has the values `0, 1, 0, -1`. -/
example : unitStepPath 3 (fun j ↦ (([1, -1, -1] : List ℝ).take j).sum) =
    unitStepPath 3 fun j ↦ [0, 1, 0, -1].getD j 0 :=
  unitStepPath_congr fun j hj ↦ by
    have hj : j ≤ 3 := by exact_mod_cast hj
    interval_cases j <;> simp

/-- The increments `1, -2` have their first minimum at the last index, and the path is fixed. -/
example : vervaat (unitStepPath 2 fun j ↦ (([1, -2] : List ℝ).take j).sum) =
    unitStepPath 2 fun j ↦ (([1, -2] : List ℝ).take j).sum := by
  simpa using vervaat_unitStepPath_sum_take (x := [1, -2]) (i := 2) zero_le_one
    (fun j hj ↦ by interval_cases j <;> norm_num) fun j _ hj ↦ by
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j
      simp

/-- With the negative scale `-1`, the path of the increments `-1, 1` has the values `0, 1, 0`. It
first reaches its infimum at time `0`, and the transform fixes it. -/
example : vervaat (unitStepPath 2 fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1)) =
    unitStepPath 2 fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1) := by
  have h := vervaat_unitStepPath (k := 2) (i := 0)
    (w := fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1)) (by simp) (by simp)
    fun j _ hj ↦ by interval_cases j <;> simp
  rw [Nat.cast_ofNat] at h
  rw [h]
  refine unitStepPath_congr fun j hj ↦ ?_
  have hj : j ≤ 2 := by exact_mod_cast hj
  simp [hj]

/-- With the negative scale `-1`, rotating the increments `-1, 1` at the first minimum of their
partial sums, at the index `1`, does not give the transform: the values `0, -1, 0` are not
`0, 1, 0`. -/
example : unitStepPath 2 (fun j ↦ ((([-1, 1] : List ℝ).rotate 1).take j).sum / (-1)) ≠
    unitStepPath 2 fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1) := by
  intro h
  have := congrArg (fun f : CadlagUnit ℝ ↦ f ⟨1 / 2, by norm_num, by norm_num⟩) h
  have hfloor : ⌊((2 : ℝ≥0) : ℝ) * (1 / 2)⌋₊ = 1 := by norm_num
  simp only [unitStepPath_apply_eq_natFloor_coe, hfloor] at this
  norm_num at this

/-- The two Vervaat transforms differ at the path `t ↦ t`, which is not a loop: the transform of
continuous paths gives `0`, and the transform of càdlàg paths fixes the path. -/
example : (ContinuousMap.subtypeVal unitInterval).vervaat = 0 ∧
    vervaat (ofContinuous (ContinuousMap.subtypeVal unitInterval)) =
      ofContinuous (ContinuousMap.subtypeVal unitInterval) := by
  set g := ContinuousMap.subtypeVal unitInterval
  have hg (t : unitInterval) : g t = t := ContinuousMap.subtypeVal_apply _ t
  have h0 : g.firstArgmin = 0 :=
    le_antisymm (firstArgmin_le fun t ↦ by simp [hg, unitInterval.nonneg t]) bot_le
  constructor
  · ext t
    simp [ContinuousMap.vervaat_def, ContinuousMap.cyclicShift_apply, hg]
  · ext t
    have hinf : ⨅ s, g s = 0 := by rw [← g.apply_firstArgmin_eq_iInf, h0, hg, Set.Icc.coe_zero]
    rw [vervaat_apply_of_add_le_one (by simp [h0, unitInterval.le_one t])]
    simp [h0, hinf]

/-- As `ε` tends to `0`, the Vervaat transform of `twoValleys ε`, as a càdlàg path, does not tend to
that of `twoValleys 0`, which reaches its infimum at two times. -/
theorem _root_.TauCeti.Examples.Vervaat.not_continuousAt_vervaat_ofContinuous_twoValleys :
    ¬ ContinuousAt (fun ε ↦ vervaat (ofContinuous (twoValleys ε))) 0 := by
  intro h
  refine not_continuousAt_vervaat_twoValleys
    (isClosedEmbedding_ofContinuous.isInducing.continuousAt_iff.2 ?_)
  have hv (ε : ℝ) : ofContinuous (twoValleys ε).vervaat = vervaat (ofContinuous (twoValleys ε)) :=
    (vervaat_ofContinuous (by simp [twoValleys_def])).symm
  simpa only [Function.comp_def, hv] using h

/-- The Vervaat transform is not continuous at a path that reaches its infimum at two times. -/
example : ¬ ContinuousAt vervaat (ofContinuous (twoValleys 0)) := fun h ↦
  not_continuousAt_vervaat_ofContinuous_twoValleys <| h.comp
    (f := fun ε ↦ ofContinuous (twoValleys ε))
    (isClosedEmbedding_ofContinuous.continuous.comp continuous_twoValleys).continuousAt

/-- The nonrandom paths `twoValleys ε` converge in law to `twoValleys 0`, but their Vervaat
transforms do not converge in law to that of `twoValleys 0`. -/
example :
    TendstoInDistribution (fun ε (_ : Unit) ↦ ofContinuous (twoValleys ε)) (𝓝 0)
        (fun _ ↦ ofContinuous (twoValleys 0)) (fun _ ↦ dirac ()) (dirac ()) ∧
      ¬ TendstoInDistribution (fun ε (_ : Unit) ↦ vervaat (ofContinuous (twoValleys ε))) (𝓝 0)
        (fun _ ↦ vervaat (ofContinuous (twoValleys 0))) (fun _ ↦ dirac ()) (dirac ()) :=
  ⟨tendstoInDistribution_const_iff.2
      (isClosedEmbedding_ofContinuous.continuous.comp continuous_twoValleys).continuousAt.tendsto,
    fun h ↦ not_continuousAt_vervaat_ofContinuous_twoValleys
      (tendstoInDistribution_const_iff.1 h)⟩

/-- Suppose that random càdlàg paths converge in law to `Z`, and that almost every path of `Z` is
continuous at `1` and reaches its infimum, as a value or as a left limit, at a single time, at which
it is continuous. Then the Vervaat transforms converge in law to that of `Z`. -/
example {ι Ω' : Type*} {Ω : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {_ : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {l : Filter ι} {X : ∀ i, Ω i → CadlagUnit ℝ}
    {Z : Ω' → CadlagUnit ℝ} (h : TendstoInDistribution X l Z μ μ')
    (h1 : ∀ᵐ ω ∂μ', ContinuousAt (Z ω) 1)
    (hZ : ∀ᵐ ω ∂μ', ∃ g, ContinuousAt (Z ω) g ∧
      ∀ t, min (leftLim (Z ω) t) (Z ω t) = ⨅ s, Z ω s → t = g) :
    TendstoInDistribution (fun i ω ↦ vervaat (X i ω)) l (fun ω ↦ vervaat (Z ω)) μ μ' := by
  refine h.cadlagUnit_vervaat ?_
  filter_upwards [h1, hZ] with ω hω1 ⟨g, hg, hmin⟩
  exact continuousAt_vervaat hmin hg fun _ ↦ hω1

end TauCeti.CadlagUnit
