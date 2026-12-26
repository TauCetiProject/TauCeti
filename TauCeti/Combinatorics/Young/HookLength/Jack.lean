/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.Combinatorics.Young.HookLength.Basic
import Mathlib.Tactic.Positivity

/-!
# Upper and lower hook lengths of a Young diagram

For a cell `c` of a Young diagram `μ` with arm length `a(c)` and leg length `l(c)`, and an element
`α` of a semiring, Stanley defines two `α`-refinements of the hook length `a(c) + l(c) + 1`:
the *lower hook length* `l(c) + 1 + α a(c)` (`YoungDiagram.jackLowerHookLength`) and the
*upper hook length* `l(c) + α (a(c) + 1)` (`YoungDiagram.jackUpperHookLength`). Both are the hook
length at `α = 1`.

Their products over the cells of `μ`, written `c_μ(α)` (lower) and `c'_μ(α)` (upper) by Macdonald,
are the normalising constants of the Jack symmetric functions of shape `μ`. Stanley's integral
form `J_μ`, normalised so that its coefficient at `m_{(1^n)}` is `n!`, has coefficient `c_μ(α)` at
`m_μ`, so that `J_μ = c_μ(α) P_μ` for the monic `P_μ`; and the Jack scalar product of `J_μ` with
itself is `c_μ(α) c'_μ(α)`. This file proves neither statement: it supplies the constants and their
elementary properties.

In an ordered semiring, for `α ≥ 0` the lower hook lengths are at least `1` and the upper ones at
least `α`. Hence products of lower hook lengths are positive for `α ≥ 0` in a nontrivial ordered
commutative semiring, and products of upper hook lengths are positive for `α > 0` in a strictly
ordered commutative semiring. For `α` transcendental over `ℤ`, such as the indeterminate of
`ℚ(α)`, the hook lengths are nonzero in any ring and their products are nonzero in any commutative
ring.

For a cell `c ∉ μ` the arm and leg lengths are `0`, so the lower hook length is `1` and the upper
one is `α`.

## Main definitions

* `YoungDiagram.jackLowerHookLength μ α c`: the lower hook length `α a(c) + l(c) + 1`.
* `YoungDiagram.jackUpperHookLength μ α c`: the upper hook length `α (a(c) + 1) + l(c)`.
* `YoungDiagram.jackLowerHookProduct μ α`, `YoungDiagram.jackUpperHookProduct μ α`: their
  products `c_μ(α)` and `c'_μ(α)` over the cells of `μ`.

## Main results

* `YoungDiagram.jackLowerHookLength_one`, `YoungDiagram.jackUpperHookLength_one`: at `α = 1` both
  are the hook length; so `c_μ(1)` and `c'_μ(1)` are the product of the hook lengths
  (`YoungDiagram.jackLowerHookProduct_one`, `YoungDiagram.jackUpperHookProduct_one`).
* `YoungDiagram.one_le_jackLowerHookLength`, `YoungDiagram.le_jackUpperHookLength`: for `α ≥ 0`
  the lower hook lengths are at least `1` and the upper ones at least `α`.
* `YoungDiagram.jackLowerHookProduct_pos`, `YoungDiagram.jackUpperHookProduct_pos`,
  `YoungDiagram.jackLowerHookProduct_ne_zero`, `YoungDiagram.jackUpperHookProduct_ne_zero`: the
  special cases for `c_μ(α)` and `c'_μ(α)` of the two results below.
* `YoungDiagram.prod_jackLowerHookLength_pos`, `YoungDiagram.prod_jackUpperHookLength_pos`:
  products of hook lengths over any finite set of cells are positive, for `α ≥ 0` in a nontrivial
  ordered commutative semiring (lower) and for `α > 0` in a strictly ordered commutative semiring
  (upper).
* `YoungDiagram.prod_jackLowerHookLength_ne_zero`, `YoungDiagram.prod_jackUpperHookLength_ne_zero`:
  products of hook lengths over any finite set of cells are nonzero for `α` transcendental over
  `ℤ`.

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115: Theorem 1.1, pp. 77–78, for the normalisation of `J_λ` by the coefficient `n!`
  of `m_{(1^n)}`; §5, p. 95, for the upper and lower hook lengths `h^*_λ(s)` and `h_*^λ(s)`;
  Theorem 5.6, p. 97, that the coefficient of `m_λ` in `J_λ` is `∏ₛ h_*^λ(s)`; Theorem 5.8, p. 97,
  that `⟨J_λ, J_λ⟩ = ∏ₛ h^*_λ(s) h_*^λ(s)`.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §10, for `c_λ(α)` and `c'_λ(α)` and the normalisation `J_λ = c_λ(α) P_λ`.
-/

public section

open Finset Polynomial

namespace YoungDiagram

section Semiring

variable {R : Type*} [Semiring R] (μ : YoungDiagram) (α : R) (c : ℕ × ℕ)

/-- Stanley's lower hook length of the cell `c` of `μ` with parameter `α`: `α a(c) + l(c) + 1`,
where `a(c)` and `l(c)` are the arm and leg lengths. It is the hook length at `α = 1`. -/
def jackLowerHookLength : R :=
  α * armLength μ c + legLength μ c + 1

/-- Stanley's upper hook length of the cell `c` of `μ` with parameter `α`: `α (a(c) + 1) + l(c)`,
where `a(c)` and `l(c)` are the arm and leg lengths. It is the hook length at `α = 1`. -/
def jackUpperHookLength : R :=
  α * (armLength μ c + 1) + legLength μ c

/-- The defining formula of `YoungDiagram.jackLowerHookLength`. -/
theorem jackLowerHookLength_def :
    μ.jackLowerHookLength α c = α * armLength μ c + legLength μ c + 1 :=
  (rfl)

/-- The defining formula of `YoungDiagram.jackUpperHookLength`. -/
theorem jackUpperHookLength_def :
    μ.jackUpperHookLength α c = α * (armLength μ c + 1) + legLength μ c :=
  (rfl)

/-- The lower hook length at `α = 1` is the hook length. -/
@[simp]
theorem jackLowerHookLength_one : μ.jackLowerHookLength (1 : R) c = hookLength μ c := by
  simp [jackLowerHookLength_def, hookLength_def]

/-- The upper hook length at `α = 1` is the hook length. -/
@[simp]
theorem jackUpperHookLength_one : μ.jackUpperHookLength (1 : R) c = hookLength μ c := by
  simp only [jackUpperHookLength_def, hookLength_def, one_mul, Nat.cast_add, Nat.cast_one]
  abel

/-- The lower hook length at `α = 0` is `l(c) + 1`. -/
@[simp]
theorem jackLowerHookLength_zero : μ.jackLowerHookLength (0 : R) c = legLength μ c + 1 := by
  simp [jackLowerHookLength_def]

/-- The upper hook length at `α = 0` is the leg length. -/
@[simp]
theorem jackUpperHookLength_zero : μ.jackUpperHookLength (0 : R) c = legLength μ c := by
  simp [jackUpperHookLength_def]

/-- The upper hook length plus `1` is the lower hook length plus `α`. -/
theorem jackUpperHookLength_add_one :
    μ.jackUpperHookLength α c + 1 = μ.jackLowerHookLength α c + α := by
  simp only [jackUpperHookLength_def, jackLowerHookLength_def, mul_add, mul_one]
  abel

/-- Ring homomorphisms commute with the lower hook length. -/
@[simp]
theorem map_jackLowerHookLength {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) : f (μ.jackLowerHookLength α c) = μ.jackLowerHookLength (f α) c := by
  simp [jackLowerHookLength_def]

/-- Ring homomorphisms commute with the upper hook length. -/
@[simp]
theorem map_jackUpperHookLength {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) : f (μ.jackUpperHookLength α c) = μ.jackUpperHookLength (f α) c := by
  simp [jackUpperHookLength_def]

end Semiring

/-! ### The products `c_μ(α)` and `c'_μ(α)` -/

section Product

variable {R : Type*} [CommSemiring R] (μ : YoungDiagram) (α : R)

/-- Macdonald's `c_μ(α) = ∏_{c ∈ μ} (α a(c) + l(c) + 1)`, the product of the lower hook lengths of
the cells of `μ`. -/
def jackLowerHookProduct : R :=
  ∏ c ∈ μ.cells, μ.jackLowerHookLength α c

/-- Macdonald's `c'_μ(α) = ∏_{c ∈ μ} (α (a(c) + 1) + l(c))`, the product of the upper hook lengths
of the cells of `μ`. -/
def jackUpperHookProduct : R :=
  ∏ c ∈ μ.cells, μ.jackUpperHookLength α c

/-- The defining formula of `YoungDiagram.jackLowerHookProduct`. -/
theorem jackLowerHookProduct_def :
    μ.jackLowerHookProduct α = ∏ c ∈ μ.cells, μ.jackLowerHookLength α c :=
  (rfl)

/-- The defining formula of `YoungDiagram.jackUpperHookProduct`. -/
theorem jackUpperHookProduct_def :
    μ.jackUpperHookProduct α = ∏ c ∈ μ.cells, μ.jackUpperHookLength α c :=
  (rfl)

/-- The empty diagram has `c_⊥(α) = 1`. -/
@[simp]
theorem jackLowerHookProduct_bot : (⊥ : YoungDiagram).jackLowerHookProduct α = 1 := by
  simp [jackLowerHookProduct_def]

/-- The empty diagram has `c'_⊥(α) = 1`. -/
@[simp]
theorem jackUpperHookProduct_bot : (⊥ : YoungDiagram).jackUpperHookProduct α = 1 := by
  simp [jackUpperHookProduct_def]

/-- At `α = 1`, `c_μ(1)` is the product of the hook lengths. -/
@[simp]
theorem jackLowerHookProduct_one :
    μ.jackLowerHookProduct (1 : R) = ∏ c ∈ μ.cells, hookLength μ c := by
  simp [jackLowerHookProduct_def]

/-- At `α = 1`, `c'_μ(1)` is the product of the hook lengths. -/
@[simp]
theorem jackUpperHookProduct_one :
    μ.jackUpperHookProduct (1 : R) = ∏ c ∈ μ.cells, hookLength μ c := by
  simp [jackUpperHookProduct_def]

/-- Ring homomorphisms commute with `c_μ(α)`. -/
@[simp]
theorem map_jackLowerHookProduct {S F : Type*} [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) : f (μ.jackLowerHookProduct α) = μ.jackLowerHookProduct (f α) := by
  simp [jackLowerHookProduct_def]

/-- Ring homomorphisms commute with `c'_μ(α)`. -/
@[simp]
theorem map_jackUpperHookProduct {S F : Type*} [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) : f (μ.jackUpperHookProduct α) = μ.jackUpperHookProduct (f α) := by
  simp [jackUpperHookProduct_def]

end Product

/-! ### Positivity and nonvanishing -/

section Order

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] (μ : YoungDiagram) {α : R}

/-- For `α ≥ 0` the lower hook lengths are at least `1`. -/
theorem one_le_jackLowerHookLength (hα : 0 ≤ α) (c : ℕ × ℕ) : 1 ≤ μ.jackLowerHookLength α c := by
  rw [jackLowerHookLength_def]
  exact le_add_of_nonneg_left (by positivity)

/-- For `α ≥ 0` the upper hook lengths are at least `α`. -/
theorem le_jackUpperHookLength (hα : 0 ≤ α) (c : ℕ × ℕ) : α ≤ μ.jackUpperHookLength α c := by
  rw [jackUpperHookLength_def]
  exact le_add_of_le_of_nonneg
    (le_mul_of_one_le_right hα (le_add_of_nonneg_left (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

/-- For `α ≥ 0` the lower hook lengths are positive. -/
theorem jackLowerHookLength_pos [Nontrivial R] (hα : 0 ≤ α) (c : ℕ × ℕ) :
    0 < μ.jackLowerHookLength α c :=
  zero_lt_one.trans_le (μ.one_le_jackLowerHookLength hα c)

/-- For `α > 0` the upper hook lengths are positive. -/
theorem jackUpperHookLength_pos (hα : 0 < α) (c : ℕ × ℕ) : 0 < μ.jackUpperHookLength α c :=
  hα.trans_le (μ.le_jackUpperHookLength hα.le c)

end Order

section OrderedComm

variable {R : Type*} [CommSemiring R] [PartialOrder R] (μ : YoungDiagram) {α : R}

/-- For `α ≥ 0` every product of lower hook lengths is positive. -/
theorem prod_jackLowerHookLength_pos [IsOrderedRing R] [Nontrivial R] (hα : 0 ≤ α)
    (s : Finset (ℕ × ℕ)) : 0 < ∏ c ∈ s, μ.jackLowerHookLength α c :=
  zero_lt_one.trans_le (one_le_prod₀ fun c _ => μ.one_le_jackLowerHookLength hα c)

/-- For `α > 0` every product of upper hook lengths is positive. -/
theorem prod_jackUpperHookLength_pos [IsStrictOrderedRing R] (hα : 0 < α) (s : Finset (ℕ × ℕ)) :
    0 < ∏ c ∈ s, μ.jackUpperHookLength α c :=
  prod_pos fun c _ => μ.jackUpperHookLength_pos hα c

/-- For `α ≥ 0`, `c_μ(α)` is positive. -/
theorem jackLowerHookProduct_pos [IsOrderedRing R] [Nontrivial R] (hα : 0 ≤ α) :
    0 < μ.jackLowerHookProduct α :=
  μ.prod_jackLowerHookLength_pos hα μ.cells

/-- For `α > 0`, `c'_μ(α)` is positive. -/
theorem jackUpperHookProduct_pos [IsStrictOrderedRing R] (hα : 0 < α) :
    0 < μ.jackUpperHookProduct α :=
  μ.prod_jackUpperHookLength_pos hα μ.cells

end OrderedComm

/-! Nonvanishing for transcendental `α`: the hook lengths at `α` are the images under
`Polynomial.aeval α` of those at `X : ℤ[X]`, which are nonzero since they are positive at `X = 1`.
-/

section Transcendental

variable (μ : YoungDiagram)

/-- For `α` transcendental over `ℤ` the lower hook lengths are nonzero. -/
theorem jackLowerHookLength_ne_zero {R : Type*} [Ring R] {α : R} (hα : Transcendental ℤ α)
    (c : ℕ × ℕ) : μ.jackLowerHookLength α c ≠ 0 := fun h =>
  (μ.jackLowerHookLength_pos (zero_le_one' ℤ) c).ne' <| by
    simpa using congrArg (evalRingHom 1)
      (transcendental_iff.mp hα (μ.jackLowerHookLength (X : ℤ[X]) c) (by simpa using h))

/-- For `α` transcendental over `ℤ` the upper hook lengths are nonzero. -/
theorem jackUpperHookLength_ne_zero {R : Type*} [Ring R] {α : R} (hα : Transcendental ℤ α)
    (c : ℕ × ℕ) : μ.jackUpperHookLength α c ≠ 0 := fun h =>
  (μ.jackUpperHookLength_pos (zero_lt_one' ℤ) c).ne' <| by
    simpa using congrArg (evalRingHom 1)
      (transcendental_iff.mp hα (μ.jackUpperHookLength (X : ℤ[X]) c) (by simpa using h))

variable {R : Type*} [CommRing R] {α : R}

/-- For `α` transcendental over `ℤ` every product of lower hook lengths is nonzero. -/
theorem prod_jackLowerHookLength_ne_zero (hα : Transcendental ℤ α) (s : Finset (ℕ × ℕ)) :
    ∏ c ∈ s, μ.jackLowerHookLength α c ≠ 0 := fun h =>
  (μ.prod_jackLowerHookLength_pos (zero_le_one' ℤ) s).ne' <| by
    simpa [map_prod] using congrArg (evalRingHom 1)
      (transcendental_iff.mp hα (∏ c ∈ s, μ.jackLowerHookLength (X : ℤ[X]) c)
        (by simpa [map_prod] using h))

/-- For `α` transcendental over `ℤ` every product of upper hook lengths is nonzero. -/
theorem prod_jackUpperHookLength_ne_zero (hα : Transcendental ℤ α) (s : Finset (ℕ × ℕ)) :
    ∏ c ∈ s, μ.jackUpperHookLength α c ≠ 0 := fun h =>
  (μ.prod_jackUpperHookLength_pos (zero_lt_one' ℤ) s).ne' <| by
    simpa [map_prod] using congrArg (evalRingHom 1)
      (transcendental_iff.mp hα (∏ c ∈ s, μ.jackUpperHookLength (X : ℤ[X]) c)
        (by simpa [map_prod] using h))

/-- For `α` transcendental over `ℤ`, `c_μ(α)` is nonzero. -/
theorem jackLowerHookProduct_ne_zero (hα : Transcendental ℤ α) : μ.jackLowerHookProduct α ≠ 0 :=
  μ.prod_jackLowerHookLength_ne_zero hα μ.cells

/-- For `α` transcendental over `ℤ`, `c'_μ(α)` is nonzero. -/
theorem jackUpperHookProduct_ne_zero (hα : Transcendental ℤ α) : μ.jackUpperHookProduct α ≠ 0 :=
  μ.prod_jackUpperHookLength_ne_zero hα μ.cells

end Transcendental

end YoungDiagram
