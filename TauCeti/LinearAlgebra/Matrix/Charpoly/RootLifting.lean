/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Lifting roots of characteristic polynomials of matrices of finite order

Let `M` be a square matrix over a commutative ring `R` with characteristic polynomial `χ`, killed by
a polynomial `p`, and let `ζ` be a root of `p` at which `p'` is a unit. If `χ(ζ)` lies in the
Jacobson radical of `R`, for instance if it is nilpotent, then it is zero
(`Matrix.isRoot_charpoly_of_eval_mem_jacobson`). Indeed, evaluating
`p = p'(ζ) (X - ζ) + (X - ζ)² r` at `M` expresses `p'(ζ) (ζ - M)` as a multiple of `(ζ - M)²`, so
`χ(ζ) = det (ζ - M)` is a multiple of its own square.

For `p = X ^ m - 1` with `m` a unit of `R`, this says that roots of unity among the roots of `χ` do
not move: if `M ^ m = 1` and `ζ ^ m = 1`, and the image of `ζ` along a homomorphism with kernel in
the Jacobson radical is a root of the characteristic polynomial of the image of `M`, then `ζ` is a
root of `χ` (`Matrix.isRoot_charpoly_of_isRoot_charpoly_map`). Over a ring that is not a domain this
hypothesis is stronger than asking the image of `ζ` to be an eigenvalue.

The kernel lies in the Jacobson radical when it consists of nilpotent elements
(`nilradical_le_jacobson`), and also for every homomorphism that reflects units
(`RingHom.ker_le_jacobson_of_isLocalHom`), such as the reduction of a local ring to its residue
field.

## Main results

* `Matrix.isRoot_charpoly_of_eval_mem_jacobson`: for `p` killing `M`, a value of `χ` in the Jacobson
  radical at a root of `p` at which `p'` is a unit is zero.
* `Matrix.isRoot_charpoly_of_isRoot_charpoly_map`: for `M ^ m = 1` and `ζ ^ m = 1` with `m` a unit,
  `ζ` is a root of `χ` if its image is one, along homomorphisms with kernel in the Jacobson radical.
* `Matrix.isRoot_charpoly_and_isUnit_eval_derivative_of_map`: the same for simple roots, along
  homomorphisms that reflect units.
-/

public section

open Polynomial

namespace Matrix

variable {R S n : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {M : Matrix n n R}

/-- Let `p` be a polynomial killing `M` and `ζ` a root of `p` at which its derivative is a unit. If
the value at `ζ` of the characteristic polynomial of `M` lies in the Jacobson radical, for instance
if it is nilpotent, then it is zero. -/
theorem isRoot_charpoly_of_eval_mem_jacobson {p : R[X]} (hp : aeval M p = 0) {ζ : R}
    (hζ : p.IsRoot ζ) (hζ' : IsUnit (p.derivative.eval ζ))
    (h : M.charpoly.eval ζ ∈ Ring.jacobson R) : M.charpoly.IsRoot ζ := by
  set u := p.derivative.eval ζ
  set K := scalar n ζ - M
  set r := aeval M (p /ₘ (X - C ζ) ^ 2)
  have hX : aeval M (X - C ζ) = -K := by
    simp [K, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
  -- Evaluating the first-order Taylor formula for `p` at `M` gives `u K = K² r`.
  have hK : u • K = K ^ 2 * r := by
    have hT := congrArg (aeval M) (modByMonic_add_div p ((X - C ζ) ^ 2))
    rw [modByMonic_X_sub_C_sq, hζ.eq_zero, hp] at hT
    simpa [-map_sub, hX, neg_add_eq_zero, Algebra.algebraMap_eq_smul_one] using hT
  -- So `d = χ(ζ)` satisfies `d (uⁿ - d e) = 0`, where the second factor is a unit.
  have hd := congrArg det hK
  simp only [det_smul, det_mul, det_pow, K, ← eval_charpoly] at hd
  have hunit : IsUnit (u ^ Fintype.card n - M.charpoly.eval ζ * r.det) := by
    rw [sub_eq_add_neg]
    exact (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson
      (neg_mem (Ideal.mul_mem_right _ _ h))).2 (hζ'.pow _)
  exact hunit.mul_left_eq_zero.1 (by linear_combination hd)

/-- **Roots of characteristic polynomials of matrices of finite order do not move.** Let
`f : R →+* S` have kernel in the Jacobson radical, and let `M ^ m = 1` and `ζ ^ m = 1` with `m` a
unit of `R`. If `f ζ` is a root of the characteristic polynomial of the image of `M`, then `ζ` is a
root of the characteristic polynomial of `M`. -/
theorem isRoot_charpoly_of_isRoot_charpoly_map {f : R →+* S}
    (hf : RingHom.ker f ≤ Ring.jacobson R) {m : ℕ} (hm : IsUnit (m : R)) (hM : M ^ m = 1) {ζ : R}
    (hζ : ζ ^ m = 1) (h : (M.map f).charpoly.IsRoot (f ζ)) : M.charpoly.IsRoot ζ := by
  refine isRoot_charpoly_of_eval_mem_jacobson (p := X ^ m - 1) (by simp [hM]) (by simp [hζ]) ?_
    (hf ?_)
  · rcases eq_or_ne m 0 with rfl | hm0
    · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using hm))
      exact isUnit_of_subsingleton _
    · simpa [derivative_X_pow] using And.intro hm ((IsUnit.of_pow_eq_one hζ hm0).pow (m - 1))
  · rwa [RingHom.mem_ker, ← eval_map_apply, ← charpoly_map]

/-- **Simple roots of characteristic polynomials of matrices of finite order do not move.** Let
`f : R →+* S` reflect units, and let `M ^ m = 1` and `ζ ^ m = 1` with `m` a unit of `R`. If `f ζ` is
a root of the characteristic polynomial of the image of `M` at which its derivative is a unit, then
`ζ` is a root of the characteristic polynomial of `M` at which its derivative is a unit. -/
theorem isRoot_charpoly_and_isUnit_eval_derivative_of_map (f : R →+* S) [IsLocalHom f] {m : ℕ}
    (hm : IsUnit (m : R)) (hM : M ^ m = 1) {ζ : R} (hζ : ζ ^ m = 1)
    (h : (M.map f).charpoly.IsRoot (f ζ))
    (h' : IsUnit ((derivative (M.map f).charpoly).eval (f ζ))) :
    M.charpoly.IsRoot ζ ∧ IsUnit ((derivative M.charpoly).eval ζ) := by
  refine ⟨isRoot_charpoly_of_isRoot_charpoly_map (RingHom.ker_le_jacobson_of_isLocalHom f)
    hm hM hζ h, isUnit_of_map_unit f _ ?_⟩
  rwa [← eval_map_apply, ← derivative_map, ← charpoly_map]

end Matrix
