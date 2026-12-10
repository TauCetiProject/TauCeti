/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Module

/-!
# The involution of a star algebra on polynomial values

Let `R` be a commutative star ring and `A` a star `R`-algebra. The involution of `A` carries the
value of a polynomial `p` at `a` to the value at `star a` of the polynomial with conjugated
coefficients (`Polynomial.star_aeval`). In particular a polynomial with self-adjoint
coefficients takes self-adjoint values at self-adjoint elements, for instance at a hermitian
matrix; `IsSelfAdjoint.aeval` records this for a coefficient ring with trivial star, such as `ℝ`.
When `γ * star γ = 1` and `aeval γ v * γ = 1`, `Polynomial.star_aeval_eq_aeval_comp`
expresses `star (aeval γ f)` as `aeval γ ((f.map (starRingEnd R)).comp v)`.

## Provenance

`Polynomial.star_aeval_eq_aeval_comp` is adapted from `New.U.conjTranspose_aeval` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from unitary matrices over a commutative
star ring to arbitrary star algebras.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- The involution carries the value of `p` at `a` to the value at `star a` of `p` with its
coefficients conjugated. -/
theorem star_aeval (p : R[X]) (a : A) :
    star (aeval a p) = aeval (star a) (p.map (starRingEnd R)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k r =>
    simp [← algebraMap_star_comm, Algebra.commutes, starRingEnd_apply]

/-- If `γ * star γ = 1` and `aeval γ v` is a left inverse of `γ`, then the adjoint of `aeval γ f`
is obtained by conjugating the coefficients of `f` and composing with `v`. -/
theorem star_aeval_eq_aeval_comp {γ : A} {v : R[X]}
    (hγ : γ * star γ = 1) (hv : aeval γ v * γ = 1) (f : R[X]) :
    star (aeval γ f) = aeval γ ((f.map (starRingEnd R)).comp v) := by
  have h_inv : star γ = aeval γ v := (left_inv_eq_right_inv hv hγ).symm
  rw [star_aeval, h_inv, aeval_comp]

end Polynomial

namespace IsSelfAdjoint

variable {R A : Type*} [CommSemiring R] [StarRing R] [TrivialStar R] [Semiring A] [StarRing A]
  [Algebra R A] [StarModule R A]

/-- A polynomial over a coefficient ring with trivial star (such as `ℝ`), evaluated at a
self-adjoint element, is self-adjoint. -/
protected theorem aeval {x : A} (hx : IsSelfAdjoint x) (p : Polynomial R) :
    IsSelfAdjoint (Polynomial.aeval x p) := by
  rw [IsSelfAdjoint, Polynomial.star_aeval, hx.star_eq]
  congr 1
  ext
  simp

end IsSelfAdjoint
