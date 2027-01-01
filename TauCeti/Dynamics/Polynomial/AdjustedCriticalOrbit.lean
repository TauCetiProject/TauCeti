/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The adjusted critical orbit of a polynomial

For a polynomial `f` over a commutative ring and elements `γ`, `α`, the adjusted orbit is
`c 1 = α - f(γ)` and `c n = f^[n](γ) - α` for `n ≠ 1`. When `γ` is a critical point of a
quadratic polynomial and `α = 0`, this is Jones's adjusted critical orbit; for `f = X ^ 2 + a`
and `γ = α = 0` it is Stoll's sequence `-a, a ^ 2 + a, …`.

## Main definitions

* `Polynomial.adjustedCriticalOrbit`: the adjusted orbit.

## Main results

* `Polynomial.map_adjustedCriticalOrbit`: compatibility with ring homomorphisms.
* `Polynomial.adjustedCriticalOrbit_X_sq_add_C`: the case of `X ^ 2 + a` at `0`.
* `Polynomial.adjustedCriticalOrbit_X_sq_add_C_succ`: the recursion in this case.

## References

* M. Stoll, *Galois groups over ℚ of some iterated polynomials*, Arch. Math. (Basel) 59 (1992),
  239–244, Introduction.
* R. Jones, *Galois representations from pre-image trees: an arboreal survey*, arXiv:1402.6018v1,
  §5, Theorem 5.1.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The **adjusted critical orbit** of `γ` under `f`, relative to `α`: its value at `1` is
`α - f(γ)`, and its value at every `n ≠ 1` is `f^[n](γ) - α`. The value at `0` is `γ - α`. -/
def adjustedCriticalOrbit (f : R[X]) (γ α : R) (n : ℕ) : R :=
  if n = 1 then α - f.eval γ else (fun t ↦ f.eval t)^[n] γ - α

/-- The defining cases of the adjusted critical orbit. -/
theorem adjustedCriticalOrbit_def (f : R[X]) (γ α : R) (n : ℕ) :
    adjustedCriticalOrbit f γ α n =
      if n = 1 then α - f.eval γ else (fun t ↦ f.eval t)^[n] γ - α := (rfl)

/-- At index `1`, the adjusted critical orbit is `α - f(γ)`. -/
@[simp]
theorem adjustedCriticalOrbit_one (f : R[X]) (γ α : R) :
    adjustedCriticalOrbit f γ α 1 = α - f.eval γ := by
  simp [adjustedCriticalOrbit_def]

/-- At every index other than `1`, the adjusted critical orbit is the difference between the
iterated polynomial and `α`. -/
theorem adjustedCriticalOrbit_of_ne_one (f : R[X]) (γ α : R) {n : ℕ} (hn : n ≠ 1) :
    adjustedCriticalOrbit f γ α n = (fun t ↦ f.eval t)^[n] γ - α := by
  simp [adjustedCriticalOrbit_def, hn]

/-- Ring homomorphisms commute with the adjusted critical orbit. -/
theorem map_adjustedCriticalOrbit {S : Type*} [CommRing S] (φ : R →+* S) (f : R[X]) (γ α : R)
    (n : ℕ) :
    φ (adjustedCriticalOrbit f γ α n) =
      adjustedCriticalOrbit (f.map φ) (φ γ) (φ α) n := by
  have hs : Function.Semiconj φ (fun t ↦ f.eval t) (fun t ↦ (f.map φ).eval t) :=
    fun t ↦ (Polynomial.eval_map_apply φ t).symm
  have hi : ∀ k, φ ((fun t ↦ f.eval t)^[k] γ) =
      (fun t ↦ (f.map φ).eval t)^[k] (φ γ) :=
    fun k ↦ (hs.iterate_right k) γ
  rw [adjustedCriticalOrbit_def, adjustedCriticalOrbit_def]
  split_ifs
  · rw [map_sub, Polynomial.eval_map_apply]
  · rw [map_sub, hi]

/-- For `f = X ^ 2 + a` started at `0`, relative to `0`, the adjusted critical orbit is Stoll's
sequence: `-a` at index `1` and the iterate of `t ↦ t ^ 2 + a` elsewhere. -/
theorem adjustedCriticalOrbit_X_sq_add_C (a : R) (n : ℕ) :
    adjustedCriticalOrbit (X ^ 2 + C a : R[X]) 0 0 n =
      if n = 1 then -a else (fun t : R ↦ t ^ 2 + a)^[n] 0 := by
  have hf : (fun t : R ↦ (X ^ 2 + C a : R[X]).eval t) = fun t : R ↦ t ^ 2 + a := by
    funext t
    simp
  rw [adjustedCriticalOrbit_def]
  rw [hf]
  simp

/-- For `f = X ^ 2 + a` started at `0`, relative to `0`, each term of the adjusted critical orbit
from index `1` on gives the next term by applying `t ↦ t ^ 2 + a`. -/
theorem adjustedCriticalOrbit_X_sq_add_C_succ (a : R) {n : ℕ} (hn : 1 ≤ n) :
    adjustedCriticalOrbit (X ^ 2 + C a : R[X]) 0 0 (n + 1) =
      adjustedCriticalOrbit (X ^ 2 + C a : R[X]) 0 0 n ^ 2 + a := by
  rw [adjustedCriticalOrbit_X_sq_add_C, adjustedCriticalOrbit_X_sq_add_C,
    ite_eq_right (by omega : n + 1 ≠ 1), Function.iterate_succ_apply']
  split_ifs with h
  · subst h
    simp
  · rfl

end Polynomial
