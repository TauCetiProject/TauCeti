/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The power characters of a monoid algebra

Let `K` be an integral domain and `K[K]` the monoid algebra of the
multiplicative monoid of `K`. For each `r` the power map `θ ↦ θ ^ r` is a character of this monoid,
hence it gives an algebra homomorphism `K[K] →ₐ[K] K`. These homomorphisms with `0 < r` separate
the elements of `K[K]` without a term at `0`. In other words, a finite power sum
`∑ c θ * θ ^ r` over nonzero bases determines its coefficients if it is known for all `0 < r`.

## Main results

* `MonoidAlgebra.eq_zero_of_lift_powMonoidHom_eq_zero`: an element of `K[K]` without a term at `0`
  vanishes if all the characters `[θ] ↦ θ ^ r` with `0 < r` vanish on it.
* `Finsupp.eq_zero_of_sum_mul_pow_eq_zero`: the same statement for a finitely supported family of
  coefficients.
-/

public section

variable {K : Type*} [CommRing K] [IsDomain K]

namespace MonoidAlgebra

/-- An element of the monoid algebra of the multiplicative monoid of `K` without a term at `0`
vanishes if all the characters `[θ] ↦ θ ^ r` with `0 < r` vanish on it. -/
theorem eq_zero_of_lift_powMonoidHom_eq_zero {x : MonoidAlgebra K K} (h0 : x.coeff 0 = 0)
    (h : ∀ r, 0 < r → lift K K K (powMonoidHom r) x = 0) : x = 0 := by
  -- The characters `n ↦ θ ^ n` of the additive monoid `ℕ` are linearly independent.
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp (powersHom K)
    (powersHom K).injective
  -- Their values at `n` are the values at `n + 1` of the power characters, so no `r = 0` occurs.
  have hsum : ∑ θ ∈ x.coeff.support, (x.coeff θ * θ) • ⇑(powersHom K θ) = 0 := by
    funext n
    rw [Finset.sum_apply, Pi.zero_apply, ← h (n.toAdd + 1) n.toAdd.succ_pos, lift_apply,
      Finsupp.sum]
    exact Finset.sum_congr rfl fun θ _ ↦ by simp [pow_succ', mul_assoc]
  ext θ
  by_cases hθ : θ ∈ x.coeff.support
  · have := linearIndependent_iff'.mp hli _ _ hsum θ hθ
    exact (mul_eq_zero.mp this).elim id fun hθ0 ↦ hθ0 ▸ h0
  · simpa using hθ

end MonoidAlgebra

namespace Finsupp

/-- A finitely supported family `c` of coefficients with `c 0 = 0` vanishes if the power sums
`∑ c θ * θ ^ r` vanish for all `0 < r`. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {c : K →₀ K} (h0 : c 0 = 0)
    (h : ∀ r, 0 < r → (c.sum fun θ a ↦ a * θ ^ r) = 0) : c = 0 := by
  have hx : MonoidAlgebra.ofCoeff c = 0 :=
    MonoidAlgebra.eq_zero_of_lift_powMonoidHom_eq_zero h0 fun r hr ↦ by
      simpa [MonoidAlgebra.lift_apply] using h r hr
  simpa using congrArg MonoidAlgebra.coeff hx

end Finsupp
