/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Degree bounds from growth at the integers

Over an archimedean ordered normed field, a polynomial whose values at all large natural numbers
are bounded in norm by those of another polynomial has at most its degree
(`Polynomial.degree_le_of_eventually_norm_eval_natCast_le`). This is the converse direction of
Mathlib's `Polynomial.isBigO_atTop_of_degree_le`, read off along the natural numbers: it bounds
the degree of a polynomial that is only known through its values at large integers, such as a
Hilbert polynomial bounded by a count of monomials.
-/

public section

open Filter Asymptotics

namespace Polynomial

variable {𝕜 : Type*} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜]
  [Archimedean 𝕜]

/-- If `‖P(n)‖ ≤ ‖Q(n)‖` for all large natural numbers `n`, then `deg P ≤ deg Q`. -/
theorem degree_le_of_eventually_norm_eval_natCast_le {P Q : 𝕜[X]}
    (h : ∀ᶠ n : ℕ in atTop, ‖P.eval (n : 𝕜)‖ ≤ ‖Q.eval (n : 𝕜)‖) : P.degree ≤ Q.degree := by
  by_contra! hlt
  -- `Q = o(P)`, so the bound forces `P` to vanish at all large natural numbers.
  have hQ : ∀ᶠ n : ℕ in atTop, ‖Q.eval (n : 𝕜)‖ ≤ 1 / 2 * ‖P.eval (n : 𝕜)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_atTop_of_degree_lt Q P hlt).bound (by norm_num))
  have hzero : ∀ᶠ n : ℕ in atTop, P.eval (n : 𝕜) = 0 :=
    (h.and hQ).mono fun n hn ↦
      norm_eq_zero.1 (by linarith [hn.1, hn.2, norm_nonneg (P.eval (n : 𝕜))])
  have hP : P = 0 := eq_zero_of_infinite_isRoot P
    ((Nat.frequently_atTop_iff_infinite.1 hzero.frequently).image Nat.cast_injective.injOn |>.mono
      (by rintro _ ⟨n, hn, rfl⟩; exact hn))
  simp [hP] at hlt

end Polynomial
