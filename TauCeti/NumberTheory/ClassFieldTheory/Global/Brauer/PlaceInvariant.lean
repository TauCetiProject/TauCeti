/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

/-!
# The local invariants of a Brauer class, indexed by all places

For a number field `K`, the invariants `finiteInvAt K v` at the finite places and
`infiniteInvAt K w` at the infinite places are combined into one family `invAt K v`, indexed by the
type `GlobalNumberFields.Place K` of all places. In this form the sum formula for a Brauer class
`x ∈ Br K` is the single identity `∑ᶠ v, invAt K v x = 0`, which can be compared with product
formulas over all places.

## Main definitions

* `TauCeti.ClassFieldTheory.invAt K v`: the local invariant `Br K → ℚ/ℤ` at a place `v`.

## Main results

* `TauCeti.ClassFieldTheory.hasFiniteSupport_invAt`: a Brauer class has nonzero invariant at only
  finitely many places.
* `TauCeti.ClassFieldTheory.br_ext_of_forall_invAt`: two classes with the same local invariants
  at all places are equal.
* `TauCeti.ClassFieldTheory.finsum_invAt_eq_zero`: the local invariants of a Brauer class sum to
  zero.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VIII, Theorem 4.2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields IsDedekindDomain _root_.NumberField

variable (K : Type) [Field K] [NumberField K]

/-- **The local invariant at a place** `v` of a number field `K`: the invariant in `ℚ/ℤ` of the
localization of a Brauer class at `v`. -/
def invAt (v : Place K) : Br K →+ AddCircle (1 : ℚ) :=
  Sum.elim (finiteInvAt K) (infiniteInvAt K) v

/-- At a finite place, `invAt` is the invariant of the nonarchimedean completion. -/
@[simp]
theorem invAt_inl (v : HeightOneSpectrum (𝓞 K)) : invAt K (.inl v) = finiteInvAt K v := (rfl)

/-- At an infinite place, `invAt` is the archimedean invariant. -/
@[simp]
theorem invAt_inr (w : InfinitePlace K) : invAt K (.inr w) = infiniteInvAt K w := (rfl)

/-- **The Hasse principle for Brauer classes.** Two Brauer classes of a number field with the same
local invariants at all places are equal. -/
theorem br_ext_of_forall_invAt {x y : Br K} (h : ∀ v, invAt K v x = invAt K v y) : x = y :=
  br_ext_of_finiteInvAt_of_infiniteInvAt (fun v ↦ by simpa only [invAt_inl] using h (.inl v))
    fun w _ ↦ by simpa only [invAt_inr] using h (.inr w)

/-- A Brauer class of a number field has nonzero local invariant at only finitely many places. -/
theorem hasFiniteSupport_invAt (x : Br K) :
    Function.HasFiniteSupport fun v : Place K ↦ invAt K v x :=
  hasFiniteSupport_sum_type (hasFiniteSupport_finiteInvAt K x) (Set.toFinite _)

/-- **The sum formula over all places.** The local invariants of a Brauer class of a number field
sum to zero. -/
@[simp]
theorem finsum_invAt_eq_zero (x : Br K) : ∑ᶠ v : Place K, invAt K v x = 0 := by
  rw [finsum_sum_type _ (hasFiniteSupport_finiteInvAt K x)
    (Set.toFinite _), finsum_eq_sum_of_fintype (α := InfinitePlace K)]
  simpa only [invAt_inl, invAt_inr] using finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K x

end TauCeti.ClassFieldTheory
