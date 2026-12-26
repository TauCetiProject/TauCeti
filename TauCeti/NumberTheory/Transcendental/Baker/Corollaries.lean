/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.MultiplicativeRank
import TauCeti.NumberTheory.Transcendental.Baker.LinearIndependence

/-!
# Transcendence of products of algebraic powers

Let `α₁, …, αₙ` be nonzero algebraic numbers with logarithms `λ₁, …, λₙ`, and let `β₁, …, βₙ` be
algebraic numbers. The product of powers `α₁ ^ β₁ ⋯ αₙ ^ βₙ := exp (β₁λ₁ + ⋯ + βₙλₙ)` is
transcendental as soon as the `λᵢ` are linearly independent over `ℚ` (for instance, when the `αᵢ`
are multiplicatively independent) and `(β₁, …, βₙ) ∉ ℚⁿ`. This generalises the Gelfond–Schneider
theorem, the case `n = 1`.

It follows from Baker's theorem. If `λ₀ = β₁λ₁ + ⋯ + βₙλₙ` had an algebraic exponential, it would
lie in `𝓛 = TauCeti.algebraicLogs`. If `λ₀` is a rational combination `r₁λ₁ + ⋯ + rₙλₙ`, then
`(β₁ - r₁)λ₁ + ⋯ + (βₙ - rₙ)λₙ = 0` forces `β = r` by Baker's theorem. Otherwise `λ₀, λ₁, …, λₙ`
are linearly independent over `ℚ`, and the relation `-λ₀ + β₁λ₁ + ⋯ + βₙλₙ = 0` with algebraic
coefficients, not all zero, contradicts Baker's theorem.

## Main results

* `TauCeti.Baker.transcendental_exp_sum_mul_of_linearIndependent`: for `ℚ`-linearly independent
  `λ₁, …, λₙ ∈ 𝓛` and algebraic `β₁, …, βₙ`, not all rational, `exp (β₁λ₁ + ⋯ + βₙλₙ)` is
  transcendental.
* `TauCeti.Baker.transcendental_exp_sum_mul_of_forall_prod_exp_zpow_eq_one`: the same conclusion
  when the algebraic numbers `αᵢ = exp λᵢ` are multiplicatively independent.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 4, §4.3, Corollary 4.20.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §1.1, p. 4.
-/

public section

open Complex

namespace TauCeti.Baker

/-- **Transcendence of `α₁ ^ β₁ ⋯ αₙ ^ βₙ`.** If `λ₁, …, λₙ ∈ 𝓛` are linearly independent over
`ℚ` and `β₁, …, βₙ` are algebraic numbers, not all rational, then `exp (β₁λ₁ + ⋯ + βₙλₙ)` is
transcendental. -/
theorem transcendental_exp_sum_mul_of_linearIndependent {ι : Type*} [Fintype ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) (hind : LinearIndependent ℚ l) {β : ι → ℂ}
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβℚ : ∃ i, ∀ q : ℚ, β i ≠ q) :
    Transcendental ℚ (exp (∑ i, β i * l i)) := by
  intro halg
  obtain ⟨i₀, hi₀⟩ := hβℚ
  by_cases hspan : ∑ i, β i * l i ∈ Submodule.span ℚ (Set.range l)
  · -- `∑ᵢ βᵢ λᵢ = ∑ᵢ rᵢ λᵢ` with rational `rᵢ`, so `∑ᵢ (βᵢ - rᵢ) λᵢ = 0` and `β = r`.
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hspan
    have hsum : ∑ i, (β i - r i) * l i = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← hr, Rat.smul_def, sub_self]
    have hβr : (fun i ↦ β i - r i) = 0 := by
      by_contra hne
      refine transcendental_sum_mul_of_linearIndependent hl hind (β := fun i ↦ β i - r i)
        (fun i ↦ (hβ i).sub (isAlgebraic_algebraMap (r i))) hne ?_
      rw [hsum]
      exact isAlgebraic_zero
    exact hi₀ (r i₀) (sub_eq_zero.1 (congrFun hβr i₀))
  · -- `∑ᵢ βᵢ λᵢ, λ₁, …, λₙ` are linearly independent, and `-1` is a nonzero coefficient of the
    -- vanishing combination `-(∑ᵢ βᵢ λᵢ) + ∑ᵢ βᵢ λᵢ`.
    refine transcendental_sum_mul_of_linearIndependent (β := fun o ↦ Option.casesOn' o (-1) β)
      (fun o ↦ ?_) (hind.option hspan) (fun o ↦ ?_) (Function.ne_iff.2 ⟨none, by simp⟩) ?_
    · cases o
      exacts [mem_algebraicLogs.2 halg, hl _]
    · cases o
      exacts [isAlgebraic_one.neg, hβ _]
    · rw [Fintype.sum_option]
      simpa using isAlgebraic_zero

/-- **Transcendence of `α₁ ^ β₁ ⋯ αₙ ^ βₙ`** (Evertse, Corollary 4.20). Let `λ₁, …, λₙ` be
logarithms of algebraic numbers `αᵢ = exp λᵢ` that are multiplicatively independent:
`α₁ ^ k₁ ⋯ αₙ ^ kₙ = 1` with `k ∈ ℤⁿ` only for `k = 0`. If `β₁, …, βₙ` are algebraic numbers, not
all rational, then `exp (β₁λ₁ + ⋯ + βₙλₙ)` is transcendental. -/
theorem transcendental_exp_sum_mul_of_forall_prod_exp_zpow_eq_one {ι : Type*} [Fintype ι]
    {l : ι → ℂ} (hl : ∀ i, IsAlgebraic ℚ (exp (l i)))
    (hmul : ∀ k : ι → ℤ, ∏ i, exp (l i) ^ k i = 1 → k = 0) {β : ι → ℂ}
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβℚ : ∃ i, ∀ q : ℚ, β i ≠ q) :
    Transcendental ℚ (exp (∑ i, β i * l i)) :=
  transcendental_exp_sum_mul_of_linearIndependent (fun i ↦ mem_algebraicLogs.2 (hl i))
    (linearIndependent_rat_of_forall_prod_exp_zpow_eq_one hmul) hβ hβℚ

end TauCeti.Baker
