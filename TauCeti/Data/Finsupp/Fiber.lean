/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Logic.Function.Fiber

/-!
# Finitely supported functions on a fibre

The push-forward of a finitely supported function along `f` sums its values over the fibres of `f`
(`Finsupp.mapDomain_apply_eq_finsum`).

For `p : E → X` and an involution `f : E → E` over `X`, the restriction `Function.fiberMap f hf x`
is an involution of the fibre over `x`. Pushing a finitely supported function on that fibre forward
along it reads its value at the image (`Function.mapDomain_fiberMap_apply_of_involutive`).
-/

public section

namespace Finsupp

/-- The value at `b` of the push-forward of a finitely supported function along `f` is the sum of
its values over the fibre of `f` at `b`. -/
theorem mapDomain_apply_eq_finsum {α β M : Type*} [AddCommMonoid M] (f : α → β) (x : α →₀ M)
    (b : β) : mapDomain f x b = ∑ᶠ (a) (_ : f a = b), x a := by
  classical
  rw [finsum_cond_eq_sum_of_cond_iff (t := x.support.filter (f · = b)) _ (by simp +contextual)]
  simp [mapDomain_apply, Finsupp.sum, single_apply, Finset.sum_filter, eq_comm]

end Finsupp

namespace Function

variable {E X : Type*} {p : E → X}

/-- Moving the points of a finitely supported function on a fibre by an involution over the base
reads its value at the image. -/
theorem mapDomain_fiberMap_apply_of_involutive {M : Type*} [AddCommMonoid M] {f : E → E}
    (hff : Involutive f) (hf : p ∘ f = p) (x : X) (v : p ⁻¹' {x} →₀ M) (e : p ⁻¹' {x}) :
    Finsupp.mapDomain (fiberMap f hf x) v e = v (fiberMap f hf x e) := by
  conv_lhs => rw [← fiberMap_fiberMap_of_involutive hff hf x e]
  exact Finsupp.mapDomain_apply_of_injective (injective_fiberMap_of_involutive hff hf x) v _

end Function
