/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.SignTwist
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units
import TauCeti.Order.Interval.Finset.Basic

/-!
# Reversal in an incidence algebra of polynomials

Let `ρ` be a natural-valued function on a locally finite order, for example the rank of a graded
poset. `IncidenceAlgebra.reflect ρ` reverses each entry `f(a, b)` of an incidence function with
polynomial values in degree `ρ b - ρ a`: it exchanges the coefficients of `t ^ i` and
`t ^ (ρ b - ρ a - i)` for `i ≤ ρ b - ρ a`, and leaves the coefficients in degrees above `ρ b - ρ a`
in place. So if `f(a, b)` has degree at most `ρ b - ρ a`, its reversal is
`t ^ (ρ b - ρ a) f(a, b)(t⁻¹)`. If `ρ` is monotone, the incidence functions whose entries satisfy
this bound are closed under convolution, and on them this additive involution is multiplicative
(`IncidenceAlgebra.reflect_mul`).

An incidence function is a *Kazhdan–Lusztig function* when it is `1` on the diagonal and its entry
at each `a < b` has degree less than `(ρ b - ρ a) / 2`. This bound passes to the inverse
(`IncidenceAlgebra.two_mul_natDegree_apply_lt_of_mul_eq_one`). If `κ` is the *kernel* of `f`, that
is, the reversal of `f` is `κ * f` and the reversal of `κ` is its inverse, then the reversal of the
inverse `g` of `f` is `g` times the reversal of `κ`
(`IncidenceAlgebra.reflect_eq_mul_reflect_of_mul_eq_one`).

## References

* R. P. Stanley, *Subdivisions and local h-vectors*, J. Amer. Math. Soc. 5 (1992), §6.
* N. Proudfoot, *The algebraic geometry of Kazhdan–Lusztig–Stanley polynomials*,
  arXiv:1712.01250, §2.
-/

public section

open Finset Polynomial

/-- Sign twisting preserves the degree of every entry. -/
theorem TauCeti.natDegree_incidenceSignTwist_apply {R α : Type*} [Ring R] [Preorder α]
    [LocallyFiniteOrder α] (σ : α → ℕ) (f : IncidenceAlgebra R[X] α) (a b : α) :
    (incidenceSignTwist σ f a b).natDegree = (f a b).natDegree := by
  obtain h | h := neg_one_pow_eq_or R[X] (σ a + σ b) <;> simp [h]

namespace IncidenceAlgebra

variable {R α : Type*}

section LE

variable [Semiring R] [LE α] (ρ : α → ℕ)

/-- The entrywise reversal of an incidence function with polynomial values: the entry at `(a, b)`
is reversed in degree `ρ b - ρ a`. If `f(a, b)` has degree at most `ρ b - ρ a`, its reversal is
`t ^ (ρ b - ρ a) f(a, b)(t⁻¹)`; coefficients in degrees above `ρ b - ρ a` are left in place. -/
noncomputable def reflect (f : IncidenceAlgebra R[X] α) : IncidenceAlgebra R[X] α where
  toFun a b := (f a b).reflect (ρ b - ρ a)
  eq_zero_of_not_le' a b hab := by rw [apply_eq_zero_of_not_le hab, Polynomial.reflect_zero]

/-- The entries of the reversal of an incidence function. -/
@[simp]
theorem reflect_apply (f : IncidenceAlgebra R[X] α) (a b : α) :
    reflect ρ f a b = (f a b).reflect (ρ b - ρ a) := (rfl)

/-- Reversing an incidence function twice gives it back. -/
@[simp]
theorem reflect_reflect (f : IncidenceAlgebra R[X] α) : reflect ρ (reflect ρ f) = f := by
  refine IncidenceAlgebra.ext fun a b _ ↦ ?_
  simp

/-- The reversal of the zero incidence function is zero. -/
@[simp]
theorem reflect_zero : reflect ρ (0 : IncidenceAlgebra R[X] α) = 0 :=
  IncidenceAlgebra.ext fun _ _ _ ↦ Polynomial.reflect_zero

/-- Reversal is additive. -/
@[simp]
theorem reflect_add (f g : IncidenceAlgebra R[X] α) :
    reflect ρ (f + g) = reflect ρ f + reflect ρ g :=
  IncidenceAlgebra.ext fun _ _ _ ↦ Polynomial.reflect_add _ _ _

/-- Reversal commutes with negation. -/
@[simp]
theorem reflect_neg {R : Type*} [Ring R] (f : IncidenceAlgebra R[X] α) :
    reflect ρ (-f) = -reflect ρ f :=
  IncidenceAlgebra.ext fun _ _ _ ↦ Polynomial.reflect_neg _ _

/-- Reversal commutes with subtraction. -/
@[simp]
theorem reflect_sub {R : Type*} [Ring R] (f g : IncidenceAlgebra R[X] α) :
    reflect ρ (f - g) = reflect ρ f - reflect ρ g :=
  IncidenceAlgebra.ext fun _ _ _ ↦ Polynomial.reflect_sub _ _ _

end LE

section Preorder

variable [Semiring R] [Preorder α] (ρ : α → ℕ)

/-- Reversal fixes the identity of the incidence algebra. -/
@[simp]
theorem reflect_one [DecidableEq α] : reflect ρ (1 : IncidenceAlgebra R[X] α) = 1 := by
  refine IncidenceAlgebra.ext fun a b _ ↦ ?_
  obtain rfl | hab := eq_or_ne a b <;> simp [*]

/-- Reversal commutes with sign twisting. -/
theorem reflect_incidenceSignTwist {R : Type*} [Ring R] [LocallyFiniteOrder α] (σ : α → ℕ)
    (f : IncidenceAlgebra R[X] α) :
    reflect ρ (TauCeti.incidenceSignTwist σ f) = TauCeti.incidenceSignTwist σ (reflect ρ f) := by
  refine IncidenceAlgebra.ext fun a b _ ↦ ?_
  obtain h | h := neg_one_pow_eq_or R[X] (σ a + σ b) <;> simp [h, Polynomial.reflect_neg]

variable {ρ} [LocallyFiniteOrder α] {f g : IncidenceAlgebra R[X] α}

/-- Incidence functions whose entries at `(a, b)` have degree at most `ρ b - ρ a` are closed under
convolution. -/
theorem natDegree_mul_apply_le (hρ : Monotone ρ)
    (hf : ∀ a b, a ≤ b → (f a b).natDegree ≤ ρ b - ρ a)
    (hg : ∀ a b, a ≤ b → (g a b).natDegree ≤ ρ b - ρ a) (a b : α) :
    ((f * g) a b).natDegree ≤ ρ b - ρ a := by
  rw [mul_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun x hx ↦ ?_
  obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
  have h₁ := hρ hax
  have h₂ := hρ hxb
  have h₃ := hf a x hax
  have h₄ := hg x b hxb
  exact natDegree_mul_le.trans (by omega)

/-- **Reversal is multiplicative.** If the entries of `f` and `g` at `(a, b)` have degree at most
`ρ b - ρ a`, then the reversal of `f * g` is the product of the reversals. -/
theorem reflect_mul (hρ : Monotone ρ)
    (hf : ∀ a b, a ≤ b → (f a b).natDegree ≤ ρ b - ρ a)
    (hg : ∀ a b, a ≤ b → (g a b).natDegree ≤ ρ b - ρ a) :
    reflect ρ (f * g) = reflect ρ f * reflect ρ g := by
  refine IncidenceAlgebra.ext fun a b _ ↦ ?_
  simp only [reflect_apply, mul_apply, Polynomial.reflect_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
  rw [← Nat.sub_add_sub_cancel (hρ hxb) (hρ hax), add_comm,
    Polynomial.reflect_mul _ _ (hf a x hax) (hg x b hxb)]

/-- **Reciprocity for the inverse.** Let `f` and `g` be inverse to each other, with entries at
`(a, b)` of degree at most `ρ b - ρ a`. If the reversal of `f` is `κ * f`, where the reversal of `κ`
is a right inverse of `κ`, then the reversal of `g` is `g` times the reversal of `κ`. -/
theorem reflect_eq_mul_reflect_of_mul_eq_one [DecidableEq α] {κ : IncidenceAlgebra R[X] α}
    (hρ : Monotone ρ) (hf : ∀ a b, a ≤ b → (f a b).natDegree ≤ ρ b - ρ a)
    (hg : ∀ a b, a ≤ b → (g a b).natDegree ≤ ρ b - ρ a) (hfg : f * g = 1) (hgf : g * f = 1)
    (hκ : κ * reflect ρ κ = 1) (h : reflect ρ f = κ * f) :
    reflect ρ g = g * reflect ρ κ := by
  -- Reversing `g * f = 1` gives a left inverse `reflect ρ g * κ` of `f`, which must be `g`.
  have hg' : reflect ρ g * κ = g := by
    refine left_inv_eq_right_inv ?_ hfg
    rw [mul_assoc, ← h, ← reflect_mul hρ hg hf, hgf, reflect_one]
  rw [← mul_one (reflect ρ g), ← hκ, ← mul_assoc, hg']

end Preorder

/-- The inverse of a Kazhdan–Lusztig function satisfies the same strict half-degree bound: if
`f * g = 1`, where `f` is `1` on the diagonal and `2 deg f(a, b) < ρ b - ρ a` for all `a < b`, then
`2 deg g(a, b) < ρ b - ρ a` for all `a < b`. -/
theorem two_mul_natDegree_apply_lt_of_mul_eq_one [Ring R] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {ρ : α → ℕ} (hρ : Monotone ρ) {f g : IncidenceAlgebra R[X] α} (hfg : f * g = 1)
    (hdiag : ∀ a, f a a = 1) (hf : ∀ a b, a < b → 2 * (f a b).natDegree < ρ b - ρ a) {a b : α}
    (hab : a < b) : 2 * (g a b).natDegree < ρ b - ρ a := by
  obtain ⟨hself, hrec⟩ := mul_eq_one_iff.1 hfg
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  have hgab := hrec a b hab
  rw [hdiag, one_mul] at hgab
  -- it suffices to bound each term of the recursion for `g(a, b)`
  suffices h : (g a b).natDegree ≤ (ρ b - ρ a - 1) / 2 by
    have := hf a b hab
    omega
  rw [hgab, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun x hx ↦ ?_
  obtain ⟨hax, hxb⟩ := mem_Ioc.1 hx
  have h₁ := hf a x hax
  have h₂ := hρ hxb
  refine natDegree_mul_le.trans ?_
  obtain rfl | hxb' := hxb.eq_or_lt
  · have hone : g x x = 1 := by simpa [hdiag] using hself x
    rw [hone, natDegree_one]
    omega
  · have h₃ := ih _ (hn ▸ card_Icc_lt_card_Icc_left hab.le hax le_rfl) hxb' rfl
    omega

end IncidenceAlgebra
