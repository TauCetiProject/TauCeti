/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Group.Idempotent
import TauCeti.Algebra.Group.Idempotent
public import TauCeti.Algebra.BigOperators.Finset.OrderedProd

/-!
# Homogeneity next to an idempotent

In a graded monoid `𝒜 : ι → S` an element `x` need not be homogeneous although `x * e` is, for an
idempotent `e`. For instance, a crossing of a quiver Hecke algebra has a degree only next to the
idempotent of a sequence of colours. The degrees of such products still add, provided that the later
factors commute with `e`.

## Main results

* `IsIdempotentElem.mul_mul_mem_graded`: if `z` commutes with `e`, and `x * e` and `z * e` have
  degrees `d` and `d'`, then `x * z * e` has degree `d + d'`.
* `IsIdempotentElem.descendingProd_mul_mem_graded`: the form for a descending product of factors
  commuting with `e` which all have degree `d` next to `e`.
-/

public section

namespace IsIdempotentElem

open TauCeti

variable {ι S M : Type*} [SetLike S M] {𝒜 : ι → S} {e : M}

/-- Homogeneity next to an idempotent is preserved by multiplication when the second factor
commutes with the idempotent. -/
theorem mul_mul_mem_graded [Add ι] [Semigroup M] [SetLike.GradedMul 𝒜]
    (he : IsIdempotentElem e) {x z : M} {d d' : ι} (hz : Commute z e)
    (hx : x * e ∈ 𝒜 d) (hz' : z * e ∈ 𝒜 d') : x * z * e ∈ 𝒜 (d + d') := by
  have h : x * e * (z * e) = x * z * e := by
    rw [mul_assoc x, he.mul_mul_eq_mul_of_commute hz, ← mul_assoc]
  exact h ▸ SetLike.mul_mem_graded hx hz'

/-- A descending product of elements which commute with an idempotent of degree zero and have the
same degree `d` next to it is homogeneous next to the idempotent. -/
theorem descendingProd_mul_mem_graded [AddMonoid ι] [Monoid M] [SetLike.GradedMul 𝒜]
    (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) {p : ℕ → M} {d : ι}
    {t : ℕ} (hc : ∀ s < t, Commute (p s) e) (hp : ∀ s < t, p s * e ∈ 𝒜 d) :
    descendingProd p t * e ∈ 𝒜 (t • d) := by
  induction t with
  | zero => simpa using he₀
  | succ t ih =>
    have hcomm : Commute (descendingProd p t) e :=
      (commute_descendingProd fun s hs => (hc s (by omega)).symm).symm
    rw [descendingProd_succ, succ_nsmul']
    exact he.mul_mul_mem_graded hcomm (hp t (Nat.lt_succ_self t))
      (ih (fun s hs => hc s (by omega)) fun s hs => hp s (by omega))

end IsIdempotentElem
