/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.TwistedConjClasses

/-!
# Conjugation by the normal factor of a semidirect product

Conjugation by an element `n` of `N` preserves the coset of the elements `(a, q)` of `N ⋊[φ] Q` with
a fixed second component `q`, and replaces `a` by `n * a * (φ q n)⁻¹`. So the orbits of `N` on this
coset are the twisted conjugacy classes of the automorphism `φ q` of `N`.

## Main results

* `SemidirectProduct.exists_inl_mul_mul_inv_eq_iff`: two elements of `N ⋊[φ] Q` over `q` are
  conjugate by an element of `N` exactly when their first components are `φ q`-conjugate.
-/

public section

namespace SemidirectProduct

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}

/-- **Conjugation by the normal factor is twisted conjugation.** The elements `(a, q)` and `(b, q)`
of `N ⋊[φ] Q` are conjugate by an element of `N` exactly when `a` and `b` have the same twisted
conjugacy class for the automorphism `φ q`. -/
theorem exists_inl_mul_mul_inv_eq_iff {a b : N} {q : Q} :
    (∃ n : N, (inl n * ⟨b, q⟩ * (inl n)⁻¹ : N ⋊[φ] Q) = ⟨a, q⟩) ↔
      MonoidHom.TwistedConjClasses.mk (φ q).toMonoidHom a = .mk _ b := by
  simp [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, SemidirectProduct.ext_iff]

end SemidirectProduct
