/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.EvolutionFamily
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Evolution families of strongly continuous semigroups

A strongly continuous semigroup `S` on a Banach space, possibly with an unbounded generator,
gives the evolution family `U t s = S (t - s)` (`TauCeti.Semigroups.StronglyContinuousSemigroup`,
through its real-time extension `realOperator`). This file proves that it is an evolution family
(`TauCeti.ExponentialIntegrators.isEvolutionFamily_realOperator_sub`), that a growth bound of the
semigroup is a growth bound of the family
(`TauCeti.ExponentialIntegrators.hasGrowthBound_realOperator_sub`), and that for a vanishing
nonlinearity a semigroup mild solution restricts to an evolution-family mild solution: a mild
solution of the abstract Cauchy problem `u' = A u`, `u 0 = v` for the generator `A` of `S`
(`TauCeti.Semigroups.IsMildSolution`) is a mild solution in the sense of evolution families on
every interval `[a, c]` with `0 ≤ a`, for every weight `b`
(`TauCeti.ExponentialIntegrators.isMildSolutionOn_realOperator_sub_of_isMildSolution`).

Semigroups give the setting of exponential integrators for discretised or abstract parabolic
equations, where the semigroup has an exponential growth bound even when its generator is
unbounded.
-/

public section

noncomputable section

namespace TauCeti.ExponentialIntegrators

open TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A strongly continuous semigroup `S` on a Banach space gives the evolution family
`U t s = S (t - s)`. -/
theorem isEvolutionFamily_realOperator_sub [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    IsEvolutionFamily fun t s ↦ S.realOperator (t - s) where
  apply_self t := by rw [sub_self, S.realOperator_zero, ContinuousLinearMap.one_def]
  comp _ _ _ hsr hrt := by
    rw [← S.realOperator_add _ _ (sub_nonneg.2 hrt) (sub_nonneg.2 hsr), sub_add_sub_cancel]
  continuousOn v :=
    ((S.continuous_realOperator_apply v).comp (continuous_fst.sub continuous_snd)).continuousOn

/-- A growth bound `(ω, M)` of a strongly continuous semigroup `S` is the growth bound `(M, ω)` of
the evolution family `U t s = S (t - s)`. -/
theorem hasGrowthBound_realOperator_sub {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hS : S.HasGrowthBound ω M) : HasGrowthBound (fun t s ↦ S.realOperator (t - s)) M ω :=
  hasGrowthBound_iff.2 fun _ _ hst ↦ hS.bound _ (sub_nonneg.2 hst)

/-- For a vanishing nonlinearity, a mild solution `u` of the abstract Cauchy problem `u' = A u`,
`u 0 = v` for the generator `A` of a strongly continuous semigroup `S` is a mild solution on
every interval `[a, c]` with `0 ≤ a`, for every weight `b`, of the equation with evolution family
`U t s = S (t - s)`: `u t = S (t - s) (u s)` for `0 ≤ s ≤ t`. -/
theorem isMildSolutionOn_realOperator_sub_of_isMildSolution
    {S : StronglyContinuousSemigroup X} {v : X} {u : ℝ → X} (hu : IsMildSolution S.generator v u)
    (b : ℝ → ℝ) {a c : ℝ} (ha : 0 ≤ a) :
    IsMildSolutionOn (fun t s ↦ S.realOperator (t - s)) b 0 u a c := by
  have : CompleteSpace X := (isMildSolution_iff.1 hu).1
  refine isMildSolutionOn_iff.2 ⟨inferInstance, fun s t has hst _ ↦ ?_⟩
  have hs : 0 ≤ s := ha.trans has
  simp only [Pi.zero_apply, map_zero, smul_zero, intervalIntegral.integral_zero, add_zero]
  refine ⟨intervalIntegrable_const, ?_⟩
  rw [hu.eq_realOperator (hs.trans hst), hu.eq_realOperator hs,
    ← S.realOperator_add_apply _ _ (sub_nonneg.2 hst) hs, sub_add_cancel]

end TauCeti.ExponentialIntegrators
