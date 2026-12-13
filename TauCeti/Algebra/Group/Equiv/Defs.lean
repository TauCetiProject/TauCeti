/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Transport of multiplicative equivalences along equal indices

`MulEquiv.cast h : M i ≃* M j` transports an element along an equality `h : i = j` of indices.
Like `cast`, it leaves the element unchanged up to heterogeneous equality
(`MulEquiv.cast_heq`, with additive version `AddEquiv.cast_heq`), so two transports are
heterogeneously equal exactly when the transported elements are (`MulEquiv.cast_heq_cast_iff`).
-/

public section

universe u

namespace MulEquiv

/-- Transporting an element along an equality of indices leaves it unchanged up to heterogeneous
equality. -/
@[to_additive /-- Transporting an element along an equality of indices leaves it unchanged up to
heterogeneous equality. -/]
theorem cast_heq {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)] {i j : ι} (h : i = j) (a : M i) :
    HEq (MulEquiv.cast (M := M) h a) a := by
  subst h
  rfl

/-- Transports of two elements along equalities of indices are heterogeneously equal exactly when
the elements are. -/
@[to_additive /-- Transports of two elements along equalities of indices are heterogeneously equal
exactly when the elements are. -/]
theorem cast_heq_cast_iff {ι κ : Type*} {M : ι → Type u} {N : κ → Type u}
    [∀ i, Mul (M i)] [∀ k, Mul (N k)] {i i' : ι} {k k' : κ} (h : i = i') (h' : k = k')
    {a : M i} {b : N k} :
    HEq (MulEquiv.cast (M := M) h a) (MulEquiv.cast (M := N) h' b) ↔ HEq a b :=
  ⟨fun hab => (cast_heq h a).symm.trans (hab.trans (cast_heq h' b)),
    fun hab => (cast_heq h a).trans (hab.trans (cast_heq h' b).symm)⟩

end MulEquiv
