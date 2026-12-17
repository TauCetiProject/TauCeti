/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Statistics.ExponentialFamily.Basic

/-!
# Convexity of log-sum-exp

For a finite set `s`, the log-sum-exp function `z ↦ log (∑ j ∈ s, exp (z j))` is convex on
`ι → ℝ` (`Finset.convexOn_log_sum_exp`). For empty `s` the sum is `0`, and under Lean's
convention `Real.log 0 = 0` log-sum-exp is then the constant zero function. It is the log
partition function (`TauCeti.logPartition`) of the counting measure on `s` with the coordinate
vectors as statistic, composed with the restriction of `ι → ℝ` to `s`, so its convexity is
`TauCeti.convexOn_logPartition`.

## References

* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805v4, 2018, Lemma 4.
* Prior formalizations: `Real.convexOn_logSumExp` in
  `MathlibExt/Analysis/SpecialFunctions/LogSumExp.lean` of facebookresearch/atlas-lean (commit
  f99a5a5dc), and `Real.convexOn_log_sum_exp` in
  `Common/Mathlib/Analysis/SpecialFunctions/LogSumExpConvex.lean` of or4nge19/SpinGlass (commit
  dc1d382), both for the sum over a whole finite index type.
-/

public section

open Real

namespace Finset

variable {ι : Type*}

/-- **Log-sum-exp is convex.** For a finite set `s`, the function
`z ↦ log (∑ j ∈ s, exp (z j))` is convex on `ι → ℝ`. For empty `s` it is the constant zero
function, since `Real.log 0 = 0`. -/
theorem convexOn_log_sum_exp (s : Finset ι) :
    ConvexOn ℝ Set.univ (fun z : ι → ℝ ↦ log (∑ j ∈ s, exp (z j))) := by
  classical
  let : MeasurableSpace s := ⊤
  let T : s → EuclideanSpace ℝ s := fun i ↦ EuclideanSpace.single i 1
  have hspace : TauCeti.naturalParameterSpace MeasureTheory.Measure.count T = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ TauCeti.mem_naturalParameterSpace.2 .of_finite
  have h := (TauCeti.convexOn_logPartition MeasureTheory.Measure.count T).comp_linearMap
    ((WithLp.linearEquiv 2 ℝ (s → ℝ)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ Subtype.val)
  rw [hspace, Set.preimage_univ] at h
  refine h.congr fun z _ ↦ ?_
  simp only [Function.comp_apply, TauCeti.logPartition_def, MeasureTheory.integral_count, T,
    EuclideanSpace.inner_single_right, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    WithLp.coe_symm_linearEquiv, LinearMap.funLeft_apply, conj_trivial,
    one_mul, univ_eq_attach]
  rw [Finset.sum_attach s fun i ↦ exp (z i)]

end Finset
