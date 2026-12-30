/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Growth bounds from a quadratic Lyapunov functional

Let `T` be a strongly continuous semigroup on a real Hilbert space, with generator `L`, and let `M`
be a bounded operator. Along an orbit in the domain of `L` the quadratic form `⟪M x, x⟫` has the
derivative `⟪M (L x), x⟫ + ⟪M x, L x⟫`. If this is at most `-2 λ ⟪M x, x⟫`, then the form decays
like `exp (-2 λ t)` along every orbit. If moreover `a ‖x‖ ^ 2 ≤ ⟪M x, x⟫ ≤ b ‖x‖ ^ 2` with
`0 < a ≤ b`, then `T` has the growth bound `‖T t‖ ≤ √(b / a) * exp (-λ t)`.

For `M = 1` and `a = b = 1` this is the dissipativity criterion: `⟪L x, x⟫ ≤ -λ ‖x‖ ^ 2` implies
`‖T t‖ ≤ exp (-λ t)`. The general form serves for a generator that is dissipative, but not strictly,
in the given norm: it is enough to find an equivalent quadratic form for which the generator is
strictly dissipative.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.inner_apply_realOperator_le`: decay of the
  quadratic form along every orbit.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_form_dissipation`: the growth
  bound.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_inner_generator_le`: the
  dissipativity criterion.

## References

* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section II.3.b,
  for dissipative generators.
* J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828, for the use of a modified quadratic form.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : StronglyContinuousSemigroup H} {M : H →L[ℝ] H} {lam : ℝ}

/-- **Decay of a quadratic Lyapunov functional.** If the quadratic form `⟪M x, x⟫` of a bounded
operator `M` satisfies `⟪M (L x), x⟫ + ⟪M x, L x⟫ ≤ -2 λ ⟪M x, x⟫` on the domain of the generator
`L` of a semigroup `T`, then `⟪M (T t x), T t x⟫ ≤ ⟪M x, x⟫ * exp (-2 λ t)` for every vector `x` and
every `t ≥ 0`. Neither `M` nor `λ` needs to have a sign, and `M` need not be symmetric. -/
theorem inner_apply_realOperator_le
    (hdiss : ∀ x : T.generator.domain, ⟪M (T.generator x), (x : H)⟫_ℝ + ⟪M x, T.generator x⟫_ℝ ≤
      -2 * lam * ⟪M x, (x : H)⟫_ℝ) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    ⟪M (T.realOperator t x), T.realOperator t x⟫_ℝ ≤ ⟪M x, x⟫_ℝ * Real.exp (-(2 * lam * t)) := by
  -- Both sides are continuous in `x`, so it suffices to treat `x` in the domain of the generator.
  refine T.dense_domain.induction (fun x hx ↦ ?_)
    (isClosed_le (by fun_prop) (by fun_prop)) x
  have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (T := 0) (lam := 2 * lam)
    (g := fun s ↦ ⟪M (T.realOperator s x), T.realOperator s x⟫_ℝ) ?_
    (fun s hs ↦ by
      have hs' := T.realOperator_hasDerivWithinAt hs (T.realOperator_mem_domain hx)
      exact (M.hasFDerivAt.comp_hasDerivWithinAt s hs').inner ℝ hs')
    (fun s _ ↦ ?_) ht
  · simpa only [T.realOperator_zero_apply, sub_zero] using h
  · have hc := T.continuous_realOperator_apply x
    exact ((M.continuous.comp hc).inner hc).continuousOn
  · have hs : T.realOperator s x ∈ T.generator.domain := by
      rw [T.generator_domain]
      exact T.realOperator_mem_domain hx
    rw [Function.comp_apply]
    linarith [hdiss ⟨T.realOperator s x, hs⟩]

/-- **Growth bound from a quadratic Lyapunov functional.** Let `M` be a bounded operator whose
quadratic form is comparable to the square of the norm, `a ‖x‖ ^ 2 ≤ ⟪M x, x⟫ ≤ b ‖x‖ ^ 2` with
`0 < a ≤ b`, and suppose that `⟪M (L x), x⟫ + ⟪M x, L x⟫ ≤ -2 λ ⟪M x, x⟫` on the domain of the
generator `L` of a semigroup `T`. Then `‖T t‖ ≤ √(b / a) * exp (-λ t)` for every `t ≥ 0`.

The hypothesis `a ≤ b` follows from the others on a nonzero space; on the zero space it gives
`1 ≤ √(b / a)`, which is part of the definition of a growth bound. -/
theorem hasGrowthBound_of_form_dissipation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlow : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ) (hup : ∀ x, ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (hdiss : ∀ x : T.generator.domain, ⟪M (T.generator x), (x : H)⟫_ℝ + ⟪M x, T.generator x⟫_ℝ ≤
      -2 * lam * ⟪M x, (x : H)⟫_ℝ) :
    T.HasGrowthBound (-lam) √(b / a) := by
  refine hasGrowthBound_of_bound (Real.one_le_sqrt.2 ((one_le_div ha).2 hab)) fun t ht ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hexp : Real.exp (-lam * t) ^ 2 = Real.exp (-(2 * lam * t)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hform : a * ‖T.realOperator t x‖ ^ 2 ≤ b * ‖x‖ ^ 2 * Real.exp (-(2 * lam * t)) :=
    calc a * ‖T.realOperator t x‖ ^ 2 ≤ ⟪M (T.realOperator t x), T.realOperator t x⟫_ℝ := hlow _
      _ ≤ ⟪M x, x⟫_ℝ * Real.exp (-(2 * lam * t)) := inner_apply_realOperator_le hdiss x ht
      _ ≤ b * ‖x‖ ^ 2 * Real.exp (-(2 * lam * t)) := by gcongr; exact hup x
  have hsqrt : √(b / a) ^ 2 = b / a := Real.sq_sqrt (div_nonneg (ha.le.trans hab) ha.le)
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖T.realOperator t x‖ ^ 2 ≤ b * ‖x‖ ^ 2 * Real.exp (-(2 * lam * t)) / a :=
        (le_div_iff₀' ha).2 hform
    _ = √(b / a) ^ 2 * Real.exp (-lam * t) ^ 2 * ‖x‖ ^ 2 := by rw [hsqrt, hexp]; ring
    _ = (√(b / a) * Real.exp (-lam * t) * ‖x‖) ^ 2 := by ring

/-- **Dissipativity criterion.** If the generator `L` of a semigroup `T` satisfies
`⟪L x, x⟫ ≤ -λ ‖x‖ ^ 2` on its domain, then `‖T t‖ ≤ exp (-λ t)` for every `t ≥ 0`. This is
`hasGrowthBound_of_form_dissipation` for the quadratic form `‖x‖ ^ 2`; `λ` need not have a sign. -/
theorem hasGrowthBound_of_inner_generator_le
    (hdiss : ∀ x : T.generator.domain, ⟪T.generator x, (x : H)⟫_ℝ ≤ -lam * ‖(x : H)‖ ^ 2) :
    T.HasGrowthBound (-lam) 1 := by
  simpa using hasGrowthBound_of_form_dissipation (T := T) (M := .id ℝ H) (lam := lam) one_pos le_rfl
    (by simp) (by simp) fun x ↦ by
      simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
        real_inner_comm (T.generator x) (x : H)]
      linarith [hdiss x]

end TauCeti.Semigroups.StronglyContinuousSemigroup
