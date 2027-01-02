/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Families of multilinear maps with at most two arguments

The operations of an `A∞` module or of a type `DA` bimodule are a family `act n` of multilinear maps
in `n` arguments, one for every `n`. In the examples computed by hand, almost all of them vanish.
`TauCeti.lowArityFamily c₀ c₁ c₂` is the family whose only nonzero members are a constant `c₀`, a
linear map `c₁` and a bilinear map `c₂`, so that such an example is given by three maps instead of
by a definition by cases on the number of arguments.

The structure relations of these objects are sums over the ways of cutting a tuple `a₁, …, aₙ` in
two consecutive blocks. `TauCeti.sum_cut_zero` to `TauCeti.sum_cut_four` write out such sums for
`n ≤ 4`, with the two blocks as explicit tuples `![a₁, …, aₖ]` and `![aₖ₊₁, …, aₙ]`. When the
summand vanishes on blocks of length at least three these are all the sums that are not trivially
zero (`TauCeti.sum_cut_eq_zero`).

## Main definitions

* `TauCeti.lowArityFamily`: the family with members `c₀`, `c₁`, `c₂`, `0`, `0`, ….

## Main results

* `TauCeti.lowArityFamily_zero`, `TauCeti.lowArityFamily_one`, `TauCeti.lowArityFamily_two`,
  `TauCeti.lowArityFamily_eq_zero`, `TauCeti.lowArityFamily_eq_zero_of_two_le`,
  `TauCeti.lowArityFamily_zero_zero_zero`: its members.
* `TauCeti.lowArityFamily_add`: sums of such families.
* `TauCeti.sum_cut_zero`, `TauCeti.sum_cut_one`, `TauCeti.sum_cut_two`, `TauCeti.sum_cut_three`,
  `TauCeti.sum_cut_four`, `TauCeti.sum_cut_eq_zero`: sums over the cuts of a tuple in two blocks.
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

/-- The members with at least three arguments vanish. -/
theorem lowArityFamily_eq_zero {n : ℕ} (hn : 3 ≤ n) : lowArityFamily c₀ c₁ c₂ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- If `c₂` vanishes, so do the members with at least two arguments. -/
theorem lowArityFamily_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : lowArityFamily c₀ c₁ 0 n = 0 := by
  rcases hn.eq_or_lt with rfl | hn
  · exact MultilinearMap.ext fun a => by simp
  · exact lowArityFamily_eq_zero _ _ _ hn

/-- The family with vanishing constant, linear and bilinear members vanishes. -/
theorem lowArityFamily_zero_zero_zero (n : ℕ) :
    lowArityFamily (0 : V) (0 : A →ₗ[R] V) 0 n = 0 := by
  match n with
  | 0 | 1 => exact MultilinearMap.ext fun a => by simp
  | n + 2 => exact lowArityFamily_eq_zero_of_two_le _ _ (by omega)

/-- The sum of two such families, member by member. -/
theorem lowArityFamily_add (c₀' : V) (c₁' : A →ₗ[R] V) (c₂' : A →ₗ[R] A →ₗ[R] V) (n : ℕ) :
    lowArityFamily (c₀ + c₀') (c₁ + c₁') (c₂ + c₂') n =
      lowArityFamily c₀ c₁ c₂ n + lowArityFamily c₀' c₁' c₂' n := by
  refine MultilinearMap.ext fun a => ?_
  match n with
  | 0 | 1 | 2 => simp
  | n + 3 => simp [lowArityFamily_eq_zero _ _ _ (show 3 ≤ n + 3 by omega)]

end Family

/-! ### Sums over the cuts of a tuple in two blocks -/

section Cut

variable {A V : Type*} [AddCommMonoid V] (F : (i j : ℕ) → (Fin i → A) → (Fin j → A) → V)

/-- The only cut of the empty tuple. -/
theorem sum_cut_zero (a : Fin 0 → A) :
    ∑ k : Fin 1, F k (0 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) = F 0 0 ![] ![] := by
  rw [Fin.sum_univ_one]
  exact congrArg₂ (F 0 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The two cuts of a tuple of length one. -/
theorem sum_cut_one (a : Fin 1 → A) :
    ∑ k : Fin 2, F k (1 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 1 ![] ![a 0] + F 1 0 ![a 0] ![] := by
  rw [Fin.sum_univ_two]
  refine congrArg₂ _ (congrArg₂ (F 0 1) (Subsingleton.elim _ _) ?_)
    (congrArg₂ (F 1 0) ?_ (Subsingleton.elim _ _)) <;>
    exact funext fun l => by fin_cases l; rfl

/-- The three cuts of a tuple of length two. -/
theorem sum_cut_two (a : Fin 2 → A) :
    ∑ k : Fin 3, F k (2 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 2 ![] ![a 0, a 1] + F 1 1 ![a 0] ![a 1] + F 2 0 ![a 0, a 1] ![] := by
  rw [Fin.sum_univ_three]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ (F 0 2) ?_ ?_) (congrArg₂ (F 1 1) ?_ ?_))
    (congrArg₂ (F 2 0) ?_ ?_) <;>
    exact funext fun l => by fin_cases l <;> rfl

/-- The four cuts of a tuple of length three. -/
theorem sum_cut_three (a : Fin 3 → A) :
    ∑ k : Fin 4, F k (3 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 3 ![] ![a 0, a 1, a 2] + F 1 2 ![a 0] ![a 1, a 2] + F 2 1 ![a 0, a 1] ![a 2] +
          F 3 0 ![a 0, a 1, a 2] ![] := by
  rw [Fin.sum_univ_four]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ (F 0 3) ?_ ?_)
    (congrArg₂ (F 1 2) ?_ ?_)) (congrArg₂ (F 2 1) ?_ ?_)) (congrArg₂ (F 3 0) ?_ ?_) <;>
    exact funext fun l => by fin_cases l <;> rfl

/-- The five cuts of a tuple of length four. -/
theorem sum_cut_four (a : Fin 4 → A) :
    ∑ k : Fin 5, F k (4 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 4 ![] ![a 0, a 1, a 2, a 3] + F 1 3 ![a 0] ![a 1, a 2, a 3] +
          F 2 2 ![a 0, a 1] ![a 2, a 3] + F 3 1 ![a 0, a 1, a 2] ![a 3] +
          F 4 0 ![a 0, a 1, a 2, a 3] ![] := by
  rw [Fin.sum_univ_five]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ (F 0 4) ?_ ?_)
    (congrArg₂ (F 1 3) ?_ ?_)) (congrArg₂ (F 2 2) ?_ ?_)) (congrArg₂ (F 3 1) ?_ ?_))
    (congrArg₂ (F 4 0) ?_ ?_) <;>
    exact funext fun l => by fin_cases l <;> rfl

/-- If the summand vanishes whenever one of the blocks has length at least three, the sum over the
cuts of a tuple of length at least five vanishes. -/
theorem sum_cut_eq_zero (hF₁ : ∀ i j b b', 3 ≤ i → F i j b b' = 0)
    (hF₂ : ∀ i j b b', 3 ≤ j → F i j b b' = 0) {n : ℕ} (hn : 5 ≤ n) (a : Fin n → A) :
    ∑ k : Fin (n + 1), F k (n - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rcases le_or_gt 3 (k : ℕ) with hk | hk
    · exact hF₁ _ _ _ _ hk
    · exact hF₂ _ _ _ _ (by omega)

end Cut

end TauCeti
