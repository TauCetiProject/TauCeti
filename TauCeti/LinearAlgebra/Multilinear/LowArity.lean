/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Families of multilinear maps with at most two arguments

The operations of an `A∞` module or of a type `DA` bimodule are a family `act n` of multilinear maps
in `n` arguments, one for every `n`. In the examples computed by hand, almost all of them vanish.
`TauCeti.lowArityFamily c₀ c₁ c₂` is the family whose only nonzero members are a constant `c₀`, a
linear map `c₁` and a bilinear map `c₂`, so that such an example is given by three maps instead of
by a definition by cases on the number of arguments.

## Main definitions

* `TauCeti.lowArityFamily`: the family with members `c₀`, `c₁`, `c₂`, `0`, `0`, ….

## Main results

* `TauCeti.lowArityFamily_zero`, `TauCeti.lowArityFamily_one`, `TauCeti.lowArityFamily_two`,
  `TauCeti.lowArityFamily_add_three`, `TauCeti.lowArityFamily_eq_zero`,
  `TauCeti.lowArityFamily_zero_right_eq_zero_of_two_le`,
  `TauCeti.lowArityFamily_zero_zero_zero`: its members.
* `TauCeti.lowArityFamily_add`: sums of such families.
-/

public section

namespace TauCeti

/-! ### The family -/

section Family

variable {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid V]
  [Module R V]

/-- The family of multilinear maps whose members with `0`, `1` and `2` arguments are the constant
`c₀`, the linear map `c₁` and the bilinear map `c₂`, and whose other members vanish. -/
def lowArityFamily (c₀ : V) (c₁ : A →ₗ[R] V) (c₂ : A →ₗ[R] A →ₗ[R] V) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ c₀
  | 1 => MultilinearMap.ofSubsingleton (RingHom.id R) _ _ 0 c₁
  | 2 => LinearMap.uncurryLeft (M := fun _ : Fin 2 => A)
      ((MultilinearMap.ofSubsingletonₗ (S := R) (σ₁₂ := RingHom.id R) (N₁ := A) (N₂ := V)
        (0 : Fin 1)).toLinearMap ∘ₗ c₂)
  | _ + 3 => 0

variable (c₀ : V) (c₁ : A →ₗ[R] V) (c₂ : A →ₗ[R] A →ₗ[R] V)

@[simp]
theorem lowArityFamily_zero (a : Fin 0 → A) : lowArityFamily c₀ c₁ c₂ 0 a = c₀ := (rfl)

@[simp]
theorem lowArityFamily_one (a : Fin 1 → A) : lowArityFamily c₀ c₁ c₂ 1 a = c₁ (a 0) := (rfl)

@[simp]
theorem lowArityFamily_two (a : Fin 2 → A) : lowArityFamily c₀ c₁ c₂ 2 a = c₂ (a 0) (a 1) := (rfl)

/-- The members with at least three arguments vanish, in the form used by the simplifier. -/
@[simp]
theorem lowArityFamily_add_three (n : ℕ) : lowArityFamily c₀ c₁ c₂ (n + 3) = 0 := (rfl)

/-- The members with at least three arguments vanish. -/
theorem lowArityFamily_eq_zero {n : ℕ} (hn : 3 ≤ n) : lowArityFamily c₀ c₁ c₂ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lowArityFamily_add_three _ _ _ m

/-- If `c₂` vanishes, so do the members with at least two arguments. -/
theorem lowArityFamily_zero_right_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    lowArityFamily c₀ c₁ 0 n = 0 := by
  rcases hn.eq_or_lt with rfl | hn
  · exact MultilinearMap.ext fun a => by simp
  · exact lowArityFamily_eq_zero _ _ _ hn

/-- The family with vanishing constant, linear and bilinear members vanishes. -/
@[simp]
theorem lowArityFamily_zero_zero_zero (n : ℕ) :
    lowArityFamily (0 : V) (0 : A →ₗ[R] V) 0 n = 0 := by
  match n with
  | 0 | 1 => exact MultilinearMap.ext fun a => by simp
  | n + 2 => exact lowArityFamily_zero_right_eq_zero_of_two_le _ _ (by omega)

/-- The sum of two such families, member by member. -/
theorem lowArityFamily_add (c₀' : V) (c₁' : A →ₗ[R] V) (c₂' : A →ₗ[R] A →ₗ[R] V) (n : ℕ) :
    lowArityFamily (c₀ + c₀') (c₁ + c₁') (c₂ + c₂') n =
      lowArityFamily c₀ c₁ c₂ n + lowArityFamily c₀' c₁' c₂' n := by
  refine MultilinearMap.ext fun a => ?_
  match n with
  | 0 | 1 | 2 | n + 3 => simp

end Family

end TauCeti
