/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith

/-!
# Antidiagonals from an additive map with finite sublevel sets

Let `A` be an additive monoid and `ℓ : A →+ ℝ` an additive map whose sublevel sets
`{a | ℓ a ≤ c}` are all finite. Such a map is a *period map*, or grading, of `A`: the exponents of
formal series indexed by `A` are graded by `ℓ`, as for Novikov series. Examples are the coordinate
sum on `ℕ^n`, and the trace on the totally positive elements, together with `0`, of a lattice in
a totally real field.

* `AddMonoidHom.nonneg_of_finite_setOf_le`: such an `ℓ` is nonnegative. If `ℓ a < 0`, the distinct
  values `ℓ (n • a) = n * ℓ a` would give infinitely many elements of `{ℓ ≤ 0}`. No cancellation
  in `A` is needed.
* `Finset.antidiagonalOfFiniteLevels`: hence both terms of a decomposition `a + b = n` have
  `ℓ`-value at most `ℓ n`, so every element has only finitely many decompositions, and `A` carries
  a `Finset.HasAntidiagonal` structure. Since that structure is a subsingleton, it agrees with any
  other one on `A`.

This is the hypothesis under which the formal series `R⟦A⟧` of all functions `A → R`, Mathlib's
`TotalAddMonoidAlgebra`, can be multiplied by finite convolution. Compare
`TauCeti.PositiveDegrees.hasAntidiagonal`, which works with an integer-valued degree on an ambient
monoid, positive on the nonzero elements of a submonoid.
-/

public section

open Finset

variable {A : Type*} [AddMonoid A] {ℓ : A →+ ℝ}

/-- An additive map `ℓ : A →+ ℝ` with finite sublevel sets is nonnegative: for `ℓ a < 0` the
multiples `n • a` would have pairwise distinct values `n * ℓ a ≤ 0`. -/
theorem AddMonoidHom.nonneg_of_finite_setOf_le (hℓ : ∀ c : ℝ, {a | ℓ a ≤ c}.Finite) (a : A) :
    0 ≤ ℓ a := by
  by_contra! ha
  have hinj : Function.Injective fun n : ℕ ↦ n • a := fun m n hmn ↦ by
    have := congrArg ℓ hmn
    simp only [map_nsmul, nsmul_eq_mul] at this
    exact_mod_cast mul_right_cancel₀ ha.ne this
  refine Set.infinite_range_of_injective hinj ((hℓ 0).subset ?_)
  rintro _ ⟨n, rfl⟩
  simpa [map_nsmul] using mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg ha.le

/-- If `ℓ : A →+ ℝ` has finite sublevel sets, every `n : A` has only finitely many decompositions
`n = a + b`: both summands have `ℓ`-value at most `ℓ n`, since `ℓ` is nonnegative. -/
theorem AddMonoidHom.finite_setOf_add_eq (hℓ : ∀ c : ℝ, {a | ℓ a ≤ c}.Finite) (n : A) :
    {p : A × A | p.1 + p.2 = n}.Finite := by
  refine ((hℓ (ℓ n)).prod (hℓ (ℓ n))).subset fun p hp ↦ ?_
  have h₁ := ℓ.nonneg_of_finite_setOf_le hℓ p.1
  have h₂ := ℓ.nonneg_of_finite_setOf_le hℓ p.2
  have h := congrArg ℓ (show p.1 + p.2 = n from hp)
  rw [map_add] at h
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  constructor <;> linarith

/-- The `Finset.HasAntidiagonal` structure of an additive monoid `A` with an additive map
`ℓ : A →+ ℝ` whose sublevel sets are finite: the antidiagonal of `n` is the finite set of pairs
adding up to `n` (`AddMonoidHom.finite_setOf_add_eq`). Use it with `letI` or to define an
instance. -/
noncomputable abbrev Finset.antidiagonalOfFiniteLevels (ℓ : A →+ ℝ)
    (hℓ : ∀ c : ℝ, {a | ℓ a ≤ c}.Finite) : HasAntidiagonal A where
  antidiagonal n := (ℓ.finite_setOf_add_eq hℓ n).toFinset
  mem_antidiagonal := by simp
