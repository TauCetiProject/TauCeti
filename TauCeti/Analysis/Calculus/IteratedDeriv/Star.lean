/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Iterated derivatives and conjugation

Mathlib's `deriv_star_conj` computes the derivative of `star ∘ f ∘ conj`. Iterating it, the
`n`-th iterated derivative of `star ∘ f ∘ conj` is `star ∘ iteratedDeriv n f ∘ conj`. In
particular a function `f : ℂ → ℂ` with `f (conj z) = conj (f z)` for all `z` has the same symmetry
for each of its iterated derivatives, so its Taylor coefficients at a real point are real.

## Main results

* `TauCeti.iteratedDeriv_star_conj`: `iteratedDeriv n (star ∘ f ∘ conj) = star ∘ iteratedDeriv n f ∘
  conj`;
* `TauCeti.iteratedDeriv_conj_conj`: the same for `conj ∘ f ∘ conj` with `f : 𝕜 → 𝕜`.
-/

public section

open scoped ComplexConjugate

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [StarAddMonoid F] [StarModule 𝕜 F]
  [ContinuousStar F]

/-- The `n`-th iterated derivative of `star ∘ f ∘ conj` is `star ∘ iteratedDeriv n f ∘ conj`. -/
@[simp]
theorem iteratedDeriv_star_conj (n : ℕ) (f : 𝕜 → F) :
    iteratedDeriv n (star ∘ f ∘ conj) = star ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_star_conj]

/-- The `n`-th iterated derivative of `conj ∘ f ∘ conj` is `conj ∘ iteratedDeriv n f ∘ conj`. -/
@[simp]
theorem iteratedDeriv_conj_conj (n : ℕ) (f : 𝕜 → 𝕜) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj :=
  iteratedDeriv_star_conj n f

end TauCeti
