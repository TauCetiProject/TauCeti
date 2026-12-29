/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import TauCeti.Topology.Order.Monotone.JointContinuity
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Uniform convergence of monotone lifts of circle maps

A `CircleDeg1Lift` is a monotone lift `f : ℝ → ℝ` of a degree one circle map: a monotone map with
`f (x + 1) = f x + 1`. Its displacement `f x - x` has period `1`. So monotone degree one lifts which
converge at every point to a continuous one converge to it uniformly on `ℝ`. Monotonicity is
essential here. A continuous monotone degree one lift is uniformly continuous.

## Main results

* `CircleDeg1Lift.tendstoUniformly_of_forall_tendsto`: monotone degree one lifts which converge at
  every point to a continuous monotone degree one lift converge to it uniformly on `ℝ`.
* `CircleDeg1Lift.uniformContinuous_of_continuous`: a continuous monotone degree one lift is
  uniformly continuous.

## References

* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2` (MIT licence), whose `GLTilde.eventually_uniform_shift_displacement`, in the file
  `GLTilde/Action/JointContinuous.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Symmetry/`, is the case `f = 1` of
  the first result for phase maps of elements of the universal cover of `GL⁺(2, ℝ)`, and whose
  `NormalizedShift.uniformContinuous`, in
  `DerivedAlgGeo/Algebra/Order/NormalizedShift/UniformContinuity.lean`, is the second for
  invertible lifts.
-/

public section

open Filter Topology

namespace CircleDeg1Lift

variable {f : CircleDeg1Lift}

/-- Monotone lifts `F i` of degree one circle maps which converge at every point to a continuous
monotone degree one lift `f` converge to `f` uniformly on `ℝ`. The lifts `F i` need not be
continuous. -/
theorem tendstoUniformly_of_forall_tendsto {ι : Type*} {l : Filter ι} {F : ι → CircleDeg1Lift}
    (hf : Continuous f) (h : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformly (fun i ↦ ⇑(F i)) f l := by
  -- the lifts are monotone, so `F i y → f x` as `y → x` and `i` tends along `l`, jointly
  have hF (x : ℝ) : Tendsto (fun p : ι × ℝ ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) :=
    (TauCeti.tendsto_uncurry_nhds_prod_of_monotoneOn (f := fun y i ↦ F i y) univ_mem
      (.of_forall fun i ↦ (F i).monotone.monotoneOn _) hf.continuousAt
      (.of_forall h) (.of_forall h)).comp tendsto_prod_swap
  -- the displacements `F i x - x` have period `1`, so they converge uniformly
  have := TauCeti.tendstoUniformly_of_forall_tendsto_prod
    (u := fun p : ι × ℝ ↦ F p.1 p.2 - p.2) one_pos (by simp) fun x ↦ (hF x).sub tendsto_snd
  simpa only [Metric.tendstoUniformly_iff, Real.dist_eq, sub_sub_sub_cancel_right] using this

/-- A continuous monotone lift of a degree one circle map is uniformly continuous. -/
theorem uniformContinuous_of_continuous (hf : Continuous f) : UniformContinuous f := by
  -- the displacement `f x - x` is continuous of period `1`
  have h : Function.Periodic (fun x ↦ f x - x) 1 := fun x ↦ by simp
  simpa using (h.uniformContinuous_of_continuous one_ne_zero (hf.sub continuous_id)).add
    uniformContinuous_id

end CircleDeg1Lift
