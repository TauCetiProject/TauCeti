/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Characteristic polynomials of semiconjugate endomorphisms

Endomorphisms `f` of `M` and `g` of `N` that are intertwined by a linear equivalence `M ≃ N` have
the same characteristic polynomial.

## Main results

* `LinearEquiv.charpoly_eq_of_semiconj`: `f` and `g` have the same characteristic polynomial if
  `e (f x) = g (e x)` for a linear equivalence `e`.
-/

public section

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- Endomorphisms intertwined by a linear equivalence have the same characteristic polynomial. This
is `LinearEquiv.charpoly_conj` with the conjugation given by its effect on vectors. -/
theorem charpoly_eq_of_semiconj (e : M ≃ₗ[R] N) {f : Module.End R M} {g : Module.End R N}
    (h : ∀ x, e (f x) = g (e x)) : f.charpoly = g.charpoly := by
  have hg : e.conj f = g := LinearMap.ext fun y ↦ by
    rw [conj_apply_apply, h, e.apply_symm_apply]
  rw [← hg, e.charpoly_conj]

end LinearEquiv
