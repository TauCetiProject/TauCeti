/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
import TauCeti.LinearAlgebra.Vandermonde

/-!
# The power characters of a monoid algebra

Let `K` be an integral domain and `K[K]` the monoid algebra of the
multiplicative monoid of `K`. For each `r` the power map `θ ↦ θ ^ r` is a character of this monoid,
hence it gives an algebra homomorphism `K[K] →ₐ[K] K`. An element of `K[K]` with `n` terms, none
of them at `0`, vanishes if these homomorphisms vanish on it for all `0 < r ≤ n`. In other words, a
power sum `∑ c θ * θ ^ r` over `n` nonzero bases with all these values zero has zero
coefficients.

## Main results

* `MonoidAlgebra.eq_zero_of_lift_powMonoidHom_eq_zero`: an element of `K[K]` without a term at `0`
  vanishes if the characters `[θ] ↦ θ ^ r` vanish on it for all `0 < r` up to the number of its
  terms.
-/

public section

variable {K : Type*} [CommRing K] [IsDomain K]

namespace MonoidAlgebra

/-- An element `x` of the monoid algebra of the multiplicative monoid of `K` without a term at `0`
vanishes if the characters `[θ] ↦ θ ^ r` vanish on it for all `0 < r` up to the number of its
terms. -/
theorem eq_zero_of_lift_powMonoidHom_eq_zero {x : MonoidAlgebra K K} (h0 : x.coeff 0 = 0)
    (h : ∀ r, 0 < r → r ≤ x.coeff.support.card → lift K K K (powMonoidHom r) x = 0) :
    x = 0 := by
  ext θ
  rw [coeff_zero, zero_apply]
  by_contra hθ
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    exact hθ h0
  obtain ⟨k, hk, hne⟩ := TauCeti.exists_lt_card_sum_mul_pow_ne_zero (s := x.coeff.support)
    (θ := id) (w := fun θ ↦ x.coeff θ * θ) (Set.injOn_id _)
    ⟨θ, Finsupp.mem_support_iff.mpr hθ, mul_ne_zero hθ hθ0⟩
  -- The `k`-th power sum with the weights `w` is the value of the character `k + 1`.
  apply hne
  rw [← h (k + 1) k.succ_pos (Nat.succ_le_of_lt hk), lift_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun θ _ ↦ by simp [pow_succ', mul_assoc]

end MonoidAlgebra
