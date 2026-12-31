/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion

/-!
# Traces on algebras that represent the quaternions

Let `j : ℍ[R] → A` be a homomorphism from the quaternions over a commutative ring `R` in which `2`
is invertible, for instance their representation by complex `2 × 2` matrices, and let `τ` be a trace
on `A`, a linear map with `τ(xy) = τ(yx)`. The imaginary quaternions are sums of commutators, so
`τ(j(p)) = Re(p) τ(1)` (`Quaternion.apply_algHom_eq_re_smul`): the trace is determined on the
quaternions by its value at `1`.
-/

public section

open scoped Quaternion

namespace Quaternion

/-- A trace `τ` on an algebra that represents the quaternions is `p ↦ Re(p) τ(1)` on them, since the
imaginary quaternions are sums of commutators. -/
theorem apply_algHom_eq_re_smul {R A W : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] [AddCommGroup W] [Module R W] (τ : A →ₗ[R] W)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (j : ℍ[R] →ₐ[R] A) (p : ℍ[R]) :
    τ (j p) = p.re • τ 1 := by
  -- `p` is its real part plus multiples of `[i, k] = -2j`, `[i, j] = 2k` and `[j, k] = 2i`.
  have hp : p = p.re • (1 : ℍ[R]) +
      ((⟨0, 1, 0, 0⟩ : ℍ[R]) * ⟨0, 0, ⅟2 * p.imK, -(⅟2 * p.imJ)⟩ -
        ⟨0, 0, ⅟2 * p.imK, -(⅟2 * p.imJ)⟩ * ⟨0, 1, 0, 0⟩) +
      ((⟨0, 0, 1, 0⟩ : ℍ[R]) * ⟨0, 0, 0, ⅟2 * p.imI⟩ -
        ⟨0, 0, 0, ⅟2 * p.imI⟩ * ⟨0, 0, 1, 0⟩) := by
    ext <;> simp [← two_mul]
  rw [hp]
  simp only [map_add, map_sub, map_mul, map_smul, map_one]
  rw [hτ (j ⟨0, 1, 0, 0⟩), hτ (j ⟨0, 0, 1, 0⟩)]
  simp

end Quaternion
