/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Induction on an algebra by right multiplication with generators

If a set `s` generates an algebra `A`, then `A` is spanned by the products of elements of `s`. So a
property of the elements of `A` that is compatible with linear combinations holds for all of them if
it holds for `1` and is preserved by right multiplication with elements of `s`.

## Main results

* `Algebra.induction_right_of_adjoin_eq_top`: this induction principle.
-/

public section

namespace Algebra

/-- A property of the elements of an algebra holds if it holds for `1`, is preserved by right
multiplication with the elements of a generating set, and is preserved by sums and scalar
multiples. -/
@[elab_as_elim]
theorem induction_right_of_adjoin_eq_top {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) {p : A → Prop} (one : p 1)
    (mul_right : ∀ u, ∀ y ∈ s, p u → p (u * y)) (add : ∀ u w, p u → p w → p (u + w))
    (smul : ∀ (r : R) u, p u → p (r • u)) (u : A) : p u := by
  have hu : u ∈ Submodule.span R (Submonoid.closure s : Set A) := by
    rw [← Algebra.adjoin_eq_span, hs]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    induction hu using Submonoid.closure_induction_right with
    | one => exact one
    | mul_right u _ y hy h => exact mul_right u y hy h
  | zero => simpa using smul 0 1 one
  | add u w _ _ h h' => exact add u w h h'
  | smul r u _ h => exact smul r u h

end Algebra
