/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Splitting

/-!
# The norm coefficient of `ℚ(i)` at `5`

For `K` generated over `ℚ` by an algebraic integer `θ` with `minpoly ℤ θ = X² + 1`, the ideals
of absolute norm `5` are `(2 + θ)` and `(2 − θ)`
(`TauCeti.NumberField.GaussianRationals.absNorm_eq_five_iff`). So the Dedekind zeta function of
`ℚ(i)` has coefficient `2` at `5`, where the Riemann zeta function has `1`, and regrouping the
trivial ideal weight by norm gives the coefficient `2` there.

This is the smallest witness that regrouping by norm has no pointwise-product formula: the
pointwise product `1 * 1` of the trivial function with itself is `1`, whose coefficient at `5` is
`2`, not `2 · 2`.

## Main results

* `TauCeti.NumberField.GaussianRationals.dedekindZetaCoeff_five`: `ℚ(i)` has two integral
  ideals of absolute norm `5`.
* `TauCeti.NumberField.GaussianRationals.exists_normCoeff_eq_zero_not_forall_nonneg`: those two
  ideals carry a nonzero ideal arithmetic function with a negative value and vanishing norm
  coefficients.
Together with `TauCeti.normCoeff_one_apply` and
`TauCeti.not_forall_normCoeff_mul_eq_pmul`, this gives the trivial ideal weight's coefficient
at `5` and the failure of a pointwise-product formula over `ℚ(i)`.
-/

public section

open Polynomial NumberField Ideal
open scoped NumberField ComplexOrder

namespace TauCeti.NumberField.GaussianRationals

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- **`ℚ(i)` has two integral ideals of absolute norm `5`**, namely `(2 + θ)` and `(2 − θ)`. -/
theorem dedekindZetaCoeff_five (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : dedekindZetaCoeff K 5 = 2 := by
  have hfiber : (Ideal.absNormFiber (𝓞 K) 5).map (Function.Embedding.subtype _) =
      {span {2 + θ}, span {2 - θ}} := by
    ext J
    simp only [Finset.mem_map, Ideal.mem_absNormFiber, Function.Embedding.subtype_apply,
      Finset.mem_insert, Finset.mem_singleton, ← absNorm_eq_five_iff hmin hgen]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact hI
    · intro hJ
      exact ⟨⟨J, by rw [← absNorm_ne_zero_iff_mem_nonZeroDivisors, hJ]; norm_num⟩, hJ, rfl⟩
  rw [← card_absNormFiber_eq_dedekindZetaCoeff K (by norm_num),
    ← Finset.card_map (Function.Embedding.subtype _), hfiber,
    Finset.card_pair (span_two_add_ne_span_two_sub hmin)]

/-- **Rejection test over `ℚ(i)`.** The two integral ideals of absolute norm `5` carry the
two-summand witness `-1 + 1 = 0` of `TauCeti.exists_forall_normCoeff_nonneg_not_forall_nonneg`: a
nonzero ideal arithmetic function with a negative value whose norm coefficients all vanish. -/
theorem exists_normCoeff_eq_zero_not_forall_nonneg (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ f : IdealArithmeticFunction K, f ≠ 0 ∧ normCoeff K f = 0 ∧ ¬ ∀ I, 0 ≤ f I := by
  have hcard : 1 < (Ideal.absNormFiber (𝓞 K) 5).card := by
    rw [card_absNormFiber_eq_dedekindZetaCoeff K (by norm_num), dedekindZetaCoeff_five hmin hgen]
    norm_num
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hcard
  exact exists_forall_normCoeff_nonneg_not_forall_nonneg K hAB
    ((Ideal.mem_absNormFiber.mp hA).trans (Ideal.mem_absNormFiber.mp hB).symm)

end TauCeti.NumberField.GaussianRationals
