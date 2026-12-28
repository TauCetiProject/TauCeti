/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Basic.Finite.Prod

/-!
# Antidiagonals from an additive map with finite sublevel sets

Let `A` be an additive monoid, `M` a linearly ordered additive group, and `ℓ : A →+ M` an additive
map whose sublevel sets `{a | ℓ a ≤ c}` are all finite. Examples are the coordinate sum
`ℕ^n →+ ℤ`, and the trace on the totally positive elements, together with `0`, of a lattice in a
totally real field.

* `AddMonoidHom.nonneg_of_finite_setOf_le`: such an `ℓ` is nonnegative; finiteness of the single
  sublevel set `{ℓ ≤ 0}` suffices. No cancellation in `A` is needed.
* `AddMonoidHom.finite_setOf_add_eq`: every element has only finitely many decompositions.
* `Finset.antidiagonalOfFiniteSublevels`: hence `A` carries a `Finset.HasAntidiagonal` structure.
  Since that structure is a subsingleton, it agrees with any other one on `A`.

This is the hypothesis under which the formal series `R⟦A⟧` of all functions `A → R`, Mathlib's
`TotalAddMonoidAlgebra`, can be multiplied by finite convolution. For example,
`TauCeti.PositiveDegrees.finite_add_fiber` is the case of an integer-valued degree restricted to a
submonoid on which it is positive.
-/

public section

open Finset

variable {A M : Type*} [AddMonoid A] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
  {ℓ : A →+ M}

/-- An additive map `ℓ : A →+ M` to a linearly ordered additive group is nonnegative as soon as
its sublevel set `{a | ℓ a ≤ 0}` is finite. -/
theorem AddMonoidHom.nonneg_of_finite_setOf_le (hℓ : {a | ℓ a ≤ 0}.Finite) (a : A) :
    0 ≤ ℓ a := by
  by_contra! ha
  -- The multiples `n • a` have pairwise distinct values `n • ℓ a ≤ 0`.
  have hinj : Function.Injective fun n : ℕ ↦ n • a := fun m n hmn ↦
    (nsmul_left_strictMono (neg_pos.2 ha)).injective <| by
      simpa only [map_nsmul, neg_nsmul, neg_inj] using congrArg ℓ hmn
  refine Set.infinite_range_of_injective hinj (hℓ.subset ?_)
  rintro _ ⟨n, rfl⟩
  simpa only [Set.mem_ofPred_eq, map_nsmul] using nsmul_nonpos ha.le n

/-- If `ℓ : A →+ M` has finite sublevel sets, every `n : A` has only finitely many decompositions
`n = a + b`. -/
theorem AddMonoidHom.finite_setOf_add_eq (hℓ : ∀ c : M, {a | ℓ a ≤ c}.Finite) (n : A) :
    {p : A × A | p.1 + p.2 = n}.Finite := by
  -- Both summands have `ℓ`-value at most `ℓ n`, since `ℓ` is nonnegative.
  refine ((hℓ (ℓ n)).prod (hℓ (ℓ n))).subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp
  have h₁ := ℓ.nonneg_of_finite_setOf_le (hℓ 0) p.1
  have h₂ := ℓ.nonneg_of_finite_setOf_le (hℓ 0) p.2
  have h : ℓ p.1 + ℓ p.2 = ℓ n := by rw [← map_add, hp]
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  exact ⟨h ▸ le_add_of_nonneg_right h₂, h ▸ le_add_of_nonneg_left h₁⟩

/-- The `Finset.HasAntidiagonal` structure of an additive monoid `A` with an additive map
`ℓ : A →+ M` whose sublevel sets are finite: the antidiagonal of `n` is the finite set of pairs
adding up to `n` (`AddMonoidHom.finite_setOf_add_eq`). Use it with `letI` or to define an
instance. -/
noncomputable abbrev Finset.antidiagonalOfFiniteSublevels (ℓ : A →+ M)
    (hℓ : ∀ c : M, {a | ℓ a ≤ c}.Finite) : HasAntidiagonal A where
  antidiagonal n := (ℓ.finite_setOf_add_eq hℓ n).toFinset
  mem_antidiagonal := by simp
