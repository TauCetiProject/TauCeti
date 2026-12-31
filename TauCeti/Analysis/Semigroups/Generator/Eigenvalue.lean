/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.Complexification
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.PhaseShift

/-!
# Eigenvalues of the generator bound the growth of a semigroup from below

Let `A` be the generator of a strongly continuous semigroup `S` on a real normed space. A complex
eigenvalue `a + b i` of `A`, with eigenvector `p + i q` in the complexification, is a pair of
vectors `p`, `q` with `A p = a p - b q` and `A q = b p + a q`. The complexified semigroup multiplies
`p + i q` by `exp ((a + b i) t)`, so no growth bound `‖S t‖ ≤ M exp (ω t)` can have `ω < a`.

The statement is about the pair of real vectors and does not mention the complexification. A real
eigenvalue is the case `b = 0`, `q = 0`. On a Banach space the result also follows from the fact
that the half-plane `re λ > ω` lies in the resolvent set of the complex generator
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_continuousResolventSet_complexGenerator`). The
proof here needs no completeness: the shifted semigroup `t ↦ exp (-(a + b i) t) S t` fixes the
eigenvector, and it would tend to zero if `ω < a`.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.le_of_mem_graph_generator`: the
  real part of an eigenvalue is at most the rate of every growth bound.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Chapter IV, §§2–3.
-/

public section

open Filter
open scoped NNReal Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- The generator of `t ↦ exp (-(a + b i) t) S t` is `A - (a + b i)`, where `A` is the complex
generator of `S`. -/
private theorem mem_graph_generator_expShift_phaseShift {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {S : StronglyContinuousSemigroup Y} (hS : S.IsComplexLinear) (a b : ℝ)
    {y z : Y} : (y, z) ∈ ((S.phaseShift hS b).expShift a).generator.graph ↔
      (y, z + a • y + (b * Complex.I) • y) ∈ (S.complexGenerator hS).graph := by
  rw [generator_expShift, LinearPMap.mem_graph_subScalar_iff,
    ← complexGenerator_restrictScalars _ (hS.phaseShift b), LinearPMap.restrictScalars_graph,
    Submodule.restrictScalars_mem, complexGenerator_phaseShift, LinearPMap.mem_graph_subScalar_iff]

/-- A semigroup with a growth bound fixes the vectors in the kernel of its generator. On a Banach
space every semigroup has a growth bound, and this is one half of
`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`. Here
the growth bound replaces completeness. -/
private theorem HasGrowthBound.apply_eq_self_of_mem_graph_generator {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : StronglyContinuousSemigroup Y} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {y : Y} (hy : (y, 0) ∈ S.generator.graph) (t : ℝ≥0) :
    S t y = y := by
  obtain ⟨⟨y, hyD⟩, rfl, hy0⟩ := (LinearPMap.mem_graph_iff _).1 hy
  rw [S.generator_domain] at hyD
  have h := constant_of_has_deriv_right_zero (b := (t : ℝ))
    (hb.continuous_realOperator_apply y).continuousOn
    (fun s hs ↦ by simpa only [hy0, ContinuousLinearMap.map_zero] using
      S.realOperator_hasDerivWithinAt_map_generator ⟨y, hyD⟩ hs.1) t ⟨t.coe_nonneg, le_rfl⟩
  simpa only [realOperator_coe, realOperator_zero_apply] using h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : StronglyContinuousSemigroup X} {a b : ℝ} {p q : X}

/-- **The real part of an eigenvalue of the generator is at most the rate of every growth bound.**
Let the generator send `p` to `a p - b q` and `q` to `b p + a q`, with `p` and `q` not both zero, so
that `p + i q` is an eigenvector for `a + b i`. If `‖S t‖ ≤ M exp (ω t)` for all `t ≥ 0`, then
`a ≤ ω`. -/
theorem HasGrowthBound.le_of_mem_graph_generator {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    (hp : (p, a • p - b • q) ∈ S.generator.graph) (hq : (q, b • p + a • q) ∈ S.generator.graph)
    (hpq : p ≠ 0 ∨ q ≠ 0) : a ≤ ω := by
  by_contra! h
  have hS := S.isComplexLinear_complexify
  let z : Complexification X := ⟨p, q⟩
  -- The semigroup `t ↦ exp (-(a + b i) t) S t` on the complexification fixes `p + i q`.
  let T := (S.complexify.phaseShift hS b).expShift a
  have hT : T.HasGrowthBound (ω - a) M := (hb.complexify.phaseShift hS b).expShift
  have hz : (z, 0) ∈ T.generator.graph := by
    have hre : (0 + a • z + (b * Complex.I) • z).re = a • p - b • q := by
      simp [z, sub_eq_add_neg]
    have him : (0 + a • z + (b * Complex.I) • z).im = b • p + a • q := by
      simp [z, add_comm]
    rw [mem_graph_generator_expShift_phaseShift, mem_complexify_complexGenerator_graph_iff, hre,
      him]
    exact ⟨hp, hq⟩
  have hle (t : ℝ≥0) : ‖z‖ ≤ M * Real.exp ((ω - a) * t) * ‖z‖ := by
    have := (T.realOperator t).le_of_opNorm_le (hT.bound t t.coe_nonneg) z
    rwa [realOperator_coe, hT.apply_eq_self_of_mem_graph_generator hz] at this
  have hlim : Tendsto (fun t : ℝ≥0 ↦ M * Real.exp ((ω - a) * t) * ‖z‖) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp ((NNReal.tendsto_coe_atTop.2
      tendsto_id).const_mul_atTop_of_neg (sub_neg.2 h))).const_mul M).mul_const ‖z‖
  have hz0 : z = 0 := norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)
  exact hpq.elim (· (congrArg Complexification.re hz0)) (· (congrArg Complexification.im hz0))

end TauCeti.Semigroups.StronglyContinuousSemigroup
