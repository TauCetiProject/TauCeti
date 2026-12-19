/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Hilbert 90 for quadratic fields

Let `L = QuadraticAlgebra K a b` be a quadratic field over a field `K`, with conjugation
`σ = star`. Every element `γ` of norm one has the form `σ(δ) / δ` for a unit `δ` of `L`
(`QuadraticAlgebra.exists_star_eq_mul_of_norm_eq_one`): this is Hilbert's theorem 90 for the
cyclic extension `L/K`.

The proof is direct. The unit `δ = 1 + σ(γ)` works, because `γ σ(γ) = N(γ) = 1`, unless
`γ = -1`. For `γ = -1` the element `δ = ω - σ(ω)` works, because `σ` exchanges `ω` and `σ(ω)`,
unless it vanishes; and it vanishes only when `2 = 0`, where `γ = -1 = 1` and `δ = 1` works.
Mathlib's general form for cyclic Galois extensions is
`groupCohomology.exists_div_of_norm_eq_one`, stated for a generator of the Galois group and for
`Algebra.norm`. The statement here is in terms of the conjugation and norm of the quadratic algebra
itself and needs no Galois structure, so it also covers the purely inseparable quadratic fields of
characteristic two, where the conjugation is the identity.

## Main results

* `QuadraticAlgebra.exists_star_eq_mul_of_norm_eq_one`: an element `γ` of norm one satisfies
  `σ(δ) = γ δ` for some unit `δ`.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, Theorem 6.1.
-/

public section

open scoped QuadraticAlgebra

namespace QuadraticAlgebra

variable {K : Type*} [Field K] {a b : K} [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]

/-- **Hilbert 90 for a quadratic field.** If `γ ∈ K(ω)` has norm one, then `σ(δ) = γ δ` for some
unit `δ`, where `σ` is the conjugation: `γ = σ(δ) / δ`. -/
theorem exists_star_eq_mul_of_norm_eq_one {γ : QuadraticAlgebra K a b} (hγ : norm γ = 1) :
    ∃ δ : (QuadraticAlgebra K a b)ˣ, star (δ : QuadraticAlgebra K a b) = γ * δ := by
  by_cases h : 1 + star γ = 0
  · -- Here `γ = -1`.
    have hγ' : γ = -1 := by
      rw [← star_star γ, eq_neg_of_add_eq_zero_right h, star_neg, star_one]
    subst hγ'
    by_cases hω : (ω : QuadraticAlgebra K a b) - star ω = 0
    · -- Then `2 = 0`, so `-1 = 1` and `δ = 1` works.
      have h2 : (-1 : K) = 1 := by
        have := congrArg im hω
        simp only [im_sub, im_omega, im_star, im_zero] at this
        linear_combination -this
      refine ⟨1, ?_⟩
      ext <;> simp [h2]
    · refine ⟨Units.mk0 _ hω, ?_⟩
      simp only [Units.val_mk0, star_sub, star_star]
      ring
  · refine ⟨Units.mk0 _ h, ?_⟩
    simp only [Units.val_mk0, star_add, star_one, star_star, mul_add, mul_one]
    rw [← algebraMap_norm_eq_mul_star, hγ, map_one, add_comm]

end QuadraticAlgebra
