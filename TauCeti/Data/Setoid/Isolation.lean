/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Isolation of an equivalence relation by a family of equivalence relations

An equivalence relation `R` on `X` is **isolated** by a family `E : I → Setoid X` when every point
`x` has an index `i`, depending on `x`, such that every `y` that is `E i`-equivalent to `x` is
`R`-equivalent to `x`. Then each `R`-class is pinned by one class of one `E i`, so the
`R`-classes inject into the dependent sum of the `E i`-classes, so their cardinality is at most
the sum of the cardinalities of the `E i`-classes. Over a countable index type, countably many
`E i`-classes each give countably many `R`-classes, and more generally the `R`-classes are bounded
by any infinite bound on both the index type and the `E i`-classes.

Isolation is one-sided: the `E i`-class of `x` decides `R`-equivalence with `x`, for the index
chosen for `x`.

Isolation is an assumption, not a consequence of the sizes of the quotients: on Cantor space the
relations "agreeing on the first `n` coordinates" each have finitely many classes, while their
intersection, equality, has continuum many classes.

## Main definitions

* `Setoid.IsolatedBy R E`: `R` is isolated by the family `E`.

## Main results

* `Setoid.IsolatedBy.exists_injective_sigma`: the `R`-classes inject into the dependent sum of the
  `E i`-classes.
* `Setoid.IsolatedBy.countable_quotient`: countably many relations with countable quotients give
  `R` a countable quotient.
* `Setoid.IsolatedBy.lift_mk_quotient_le_sum`: the number of `R`-classes is at most the cardinal
  sum of the numbers of `E i`-classes.
* `Setoid.IsolatedBy.lift_mk_quotient_le`: the infinite cardinal transfer: at most `κ` relations
  with at most `κ` classes each give at most `κ` classes, for an infinite `κ`.

## References

* Adapted from `Setoid.IsolatedBy` and its transfer theorems in `cameronfreer/infinitary-logic` at
  commit `518a366cba97b1ae8c4dc64a297a396939bc3e0b`,
  `InfinitaryLogic/ModelTheory/BFLimitIsolation.lean`; only the generic part about setoids is
  taken, without back-and-forth levels.
* Divergences from that source: the target relation is the first argument, so that isolation is
  written `R.IsolatedBy E`, and the transfer theorems are stated on the isolation hypothesis; the
  cardinal transfer is derived from a cardinal sum bound using Mathlib's bound on sums by suprema,
  following `DirectLimit.mk_le_sum` and `DirectLimit.mk_le_of_aleph0_le` in
  `Mathlib.SetTheory.Cardinal.DirectLimit`.
-/

public section

open Cardinal

universe u v

namespace Setoid

variable {X : Type u} {I : Type v}

/-- `R` is **isolated** by the family `E`: every point `x` has an index `i` such that every point
`E i`-equivalent to `x` is `R`-equivalent to `x`. The index may depend on the point. -/
def IsolatedBy (R : Setoid X) (E : I → Setoid X) : Prop :=
  ∀ x, ∃ i, ∀ y, E i x y → R x y

variable {R : Setoid X} {E : I → Setoid X}

/-- Unfolding lemma for `Setoid.IsolatedBy`. -/
theorem isolatedBy_iff : R.IsolatedBy E ↔ ∀ x, ∃ i, ∀ y, E i x y → R x y :=
  Iff.rfl

/-- **The classes inject into the dependent sum.** If `R` is isolated by `E`, then the `R`-classes
inject into `Σ i, Quotient (E i)`. -/
theorem IsolatedBy.exists_injective_sigma (h : R.IsolatedBy E) :
    ∃ f : Quotient R → Σ i, Quotient (E i), Function.Injective f := by
  choose idx hidx using isolatedBy_iff.1 h
  refine ⟨fun q => ⟨idx q.out, Quotient.mk _ q.out⟩, fun q₁ q₂ hq => ?_⟩
  obtain ⟨hi, hcls⟩ := Sigma.mk.inj_iff.1 hq
  rw [← hi] at hcls
  rw [← q₁.out_eq, ← q₂.out_eq]
  exact Quotient.sound (hidx q₁.out q₂.out (Quotient.exact (eq_of_heq hcls)))

/-- **Countable transfer.** If `R` is isolated by countably many relations with countable
quotients, then `R` has countably many classes. -/
theorem IsolatedBy.countable_quotient [Countable I] [∀ i, Countable (Quotient (E i))]
    (h : R.IsolatedBy E) : Countable (Quotient R) :=
  let ⟨_, hf⟩ := h.exists_injective_sigma
  hf.countable

/-- **Cardinal sum bound.** If `R` is isolated by `E`, then the number of `R`-classes is at most
the sum of the numbers of `E i`-classes. -/
theorem IsolatedBy.lift_mk_quotient_le_sum (h : R.IsolatedBy E) :
    lift.{v} #(Quotient R) ≤ sum fun i => #(Quotient (E i)) := by
  obtain ⟨f, hf⟩ := h.exists_injective_sigma
  rw [← mk_sigma, ← lift_id'.{u, v} #(Σ i, Quotient (E i)), ← lift_umax.{u, v}]
  exact lift_mk_le_lift_mk_of_injective hf

/-- **Cardinal transfer.** If `R` is isolated by at most `κ` relations, each with at most `κ`
classes for an infinite cardinal `κ`, then `R` has at most `κ` classes. -/
theorem IsolatedBy.lift_mk_quotient_le {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (hI : lift.{u} #I ≤ κ) (hE : ∀ i, lift.{v} #(Quotient (E i)) ≤ κ) (h : R.IsolatedBy E) :
    lift.{v} #(Quotient R) ≤ κ :=
  h.lift_mk_quotient_le_sum.trans <| (sum_le_lift_mk_mul_iSup_lift _).trans <|
    mul_le_of_le hκ hI (ciSup_le' hE)

end Setoid
