/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Latin squares and orthogonal Latin squares

An array `L : ι → κ → β`, with rows indexed by `ι`, columns by `κ` and symbols in `β`, is a
**Latin square** (`TauCeti.IsLatinSquare`) if every row `L i` and every column `fun i ↦ L i j` is a
bijection: every symbol occurs exactly once in each row and in each column. Two arrays `L` and `M`
of the same shape are **orthogonal** (`TauCeti.IsOrthogonalSquares`) if superposing them gives
every ordered pair of symbols at most once, that is, if `(i, j) ↦ (L i j, M i j)` is injective.

In a group `G` the Cayley table `(i, j) ↦ i * j` is a Latin square, and so is the addition table
`(i, j) ↦ i + j` of an additive group. In a ring `R` the
square `(i, j) ↦ i + a j` is Latin exactly when `a` is a unit, and the squares `i + a j` and
`i + b j` are orthogonal exactly when `a - b` is not a left zero divisor; in a ring without zero
divisors this holds for all `a ≠ b`. Over a division ring, in particular over `ZMod p` for a prime
`p`, the squares `(i, j) ↦ i + a j` for distinct nonzero `a` are therefore Latin and mutually
orthogonal; in `ZMod 4` the square `i + 2 j` is not Latin.

## Main definitions

* `TauCeti.IsLatinSquare L`: every row and every column of `L` is a bijection.
* `TauCeti.IsOrthogonalSquares L M`: the superposition `(i, j) ↦ (L i j, M i j)` is injective.

## Main results

* `TauCeti.isLatinSquare_mul`, `TauCeti.isLatinSquare_add`: the Cayley table of a group, and the
  addition table of an additive group, are Latin squares.
* `TauCeti.isLatinSquare_add_mul_iff`: `(i, j) ↦ i + a j` is Latin if and only if `a` is a unit.
* `TauCeti.isOrthogonalSquares_add_mul_iff`: `i + a j` and `i + b j` are orthogonal if and only if
  `a - b` is not a left zero divisor.
* `TauCeti.isLatinSquare_add_mul`: over a division ring, `i + a j` is Latin for `a ≠ 0`.
* `TauCeti.isOrthogonalSquares_add_mul`: in a ring without zero divisors, `i + a j` and `i + b j`
  are orthogonal for `a ≠ b`.

## References

* D. R. Cox and N. Reid, *The Theory of the Design of Experiments*, Chapman & Hall/CRC, 2000,
  §4.1.1, §4.1.3 and Appendix B.3.

The definitions follow `CKSD.IsLatinSquare` and `CKSD.OrthogonalLatinSquares` in B. Braams,
`lean-CKSD`, `CKSD/LinearModels/Basic.lean`, and the orthogonality argument follows
`CKSD.exists_orthogonalLatinSquares_of_equiv` in `CKSD/LinearModels/Design.lean`
<https://github.com/bjbraams/lean-CKSD>.
-/

public section

namespace TauCeti

open Function

variable {ι κ β γ : Type*}

/-- An array `L : ι → κ → β` is a **Latin square** if every row `L i` and every column
`fun i ↦ L i j` is a bijection onto the symbols `β`. -/
def IsLatinSquare (L : ι → κ → β) : Prop :=
  (∀ i, Bijective (L i)) ∧ ∀ j, Bijective fun i ↦ L i j

/-- The defining property of a Latin square: its rows and its columns are bijections. -/
theorem isLatinSquare_iff {L : ι → κ → β} :
    IsLatinSquare L ↔ (∀ i, Bijective (L i)) ∧ ∀ j, Bijective fun i ↦ L i j :=
  Iff.rfl

/-- Every row of a Latin square is a bijection. -/
theorem IsLatinSquare.bijective_row {L : ι → κ → β} (h : IsLatinSquare L) (i : ι) :
    Bijective (L i) :=
  (isLatinSquare_iff.1 h).1 i

/-- Every column of a Latin square is a bijection. -/
theorem IsLatinSquare.bijective_col {L : ι → κ → β} (h : IsLatinSquare L) (j : κ) :
    Bijective fun i ↦ L i j :=
  (isLatinSquare_iff.1 h).2 j

/-- The transpose of an array is a Latin square if and only if the array is. -/
@[simp]
theorem isLatinSquare_swap_iff {L : ι → κ → β} : IsLatinSquare (swap L) ↔ IsLatinSquare L := by
  simp only [isLatinSquare_iff, swap]
  exact and_comm

/-- Two arrays `L : ι → κ → β` and `M : ι → κ → γ` of the same shape are **orthogonal** if
superposing them gives every ordered pair of symbols at most once: the map
`(i, j) ↦ (L i j, M i j)` is injective. -/
def IsOrthogonalSquares (L : ι → κ → β) (M : ι → κ → γ) : Prop :=
  Injective fun z : ι × κ ↦ (L z.1 z.2, M z.1 z.2)

/-- The defining property of orthogonality: the superposition `(i, j) ↦ (L i j, M i j)` is
injective. -/
theorem isOrthogonalSquares_iff_injective {L : ι → κ → β} {M : ι → κ → γ} :
    IsOrthogonalSquares L M ↔ Injective fun z : ι × κ ↦ (L z.1 z.2, M z.1 z.2) :=
  Iff.rfl

/-- Two arrays are orthogonal if and only if two cells carrying the same symbol in both arrays
are the same cell. -/
theorem isOrthogonalSquares_iff {L : ι → κ → β} {M : ι → κ → γ} :
    IsOrthogonalSquares L M ↔
      ∀ i i' j j', L i j = L i' j' → M i j = M i' j' → i = i' ∧ j = j' := by
  rw [isOrthogonalSquares_iff_injective]
  refine ⟨fun h i i' j j' hL hM ↦ Prod.mk_inj.1 (@h (i, j) (i', j') (Prod.ext hL hM)),
    fun h z z' hz ↦ ?_⟩
  obtain ⟨hi, hj⟩ := h z.1 z'.1 z.2 z'.2 (Prod.ext_iff.1 hz).1 (Prod.ext_iff.1 hz).2
  exact Prod.ext hi hj

/-- Orthogonality of two arrays is symmetric. -/
theorem IsOrthogonalSquares.symm {L : ι → κ → β} {M : ι → κ → γ} (h : IsOrthogonalSquares L M) :
    IsOrthogonalSquares M L :=
  isOrthogonalSquares_iff.2 fun i i' j j' hM hL ↦ isOrthogonalSquares_iff.1 h i i' j j' hL hM

/-- Orthogonality of two arrays does not depend on their order. -/
theorem isOrthogonalSquares_comm {L : ι → κ → β} {M : ι → κ → γ} :
    IsOrthogonalSquares L M ↔ IsOrthogonalSquares M L :=
  ⟨IsOrthogonalSquares.symm, IsOrthogonalSquares.symm⟩

/-- The Cayley table `(i, j) ↦ i * j` of a group is a Latin square. -/
@[to_additive isLatinSquare_add
  /-- The addition table `(i, j) ↦ i + j` of an additive group is a Latin square. -/]
theorem isLatinSquare_mul (G : Type*) [Group G] : IsLatinSquare fun i j : G ↦ i * j :=
  isLatinSquare_iff.2
    ⟨fun i ↦ (Equiv.mulLeft i).bijective, fun j ↦ (Equiv.mulRight j).bijective⟩

/-- In a ring, the square `(i, j) ↦ i + a j` is Latin if and only if `a` is a unit. -/
theorem isLatinSquare_add_mul_iff {R : Type*} [Ring R] {a : R} :
    IsLatinSquare (fun i j : R ↦ i + a * j) ↔ IsUnit a := by
  refine ⟨fun h ↦ IsUnit.isUnit_iff_mulLeft_bijective.2 ?_, fun ha ↦ isLatinSquare_iff.2
    ⟨fun i ↦ ?_, fun j ↦ (Equiv.addRight (a * j)).bijective⟩⟩
  · simpa only [zero_add] using h.bijective_row 0
  · exact (Equiv.addLeft i).bijective.comp (IsUnit.isUnit_iff_mulLeft_bijective.1 ha)

/-- In a ring, the squares `(i, j) ↦ i + a j` and `(i, j) ↦ i + b j` are orthogonal if and only if
`a - b` is not a left zero divisor. -/
theorem isOrthogonalSquares_add_mul_iff {R : Type*} [Ring R] {a b : R} :
    IsOrthogonalSquares (fun i j : R ↦ i + a * j) (fun i j ↦ i + b * j) ↔
      a - b ∈ nonZeroDivisorsLeft R := by
  rw [isOrthogonalSquares_iff, mem_nonZeroDivisorsLeft_iff]
  refine ⟨fun h d hd ↦ ?_, fun h i i' j j' hL hM ↦ ?_⟩
  · -- The cells `(0, d)` and `(a d, 0)` carry the same symbols when `(a - b) d = 0`.
    refine (h 0 (a * d) d 0 (by simp) ?_).2
    rw [sub_mul, sub_eq_zero] at hd
    simp [hd]
  · -- Subtracting the two equations gives `(a - b) j = (a - b) j'`.
    have h1 : a * j - b * j = a * j' - b * j' := by
      simpa only [add_sub_add_left_eq_sub] using congrArg₂ (fun u v ↦ u - v) hL hM
    have hj : j = j' := sub_eq_zero.1 (h _ (by rw [mul_sub, sub_mul, sub_mul, sub_eq_zero.2 h1]))
    subst hj
    exact ⟨add_right_cancel hL, rfl⟩

/-- Over a division ring, the square `(i, j) ↦ i + a j` with `a ≠ 0` is Latin. -/
theorem isLatinSquare_add_mul {K : Type*} [DivisionRing K] {a : K} (ha : a ≠ 0) :
    IsLatinSquare fun i j : K ↦ i + a * j :=
  isLatinSquare_add_mul_iff.2 (Ne.isUnit ha)

/-- In a ring without zero divisors, the squares `(i, j) ↦ i + a j` and `(i, j) ↦ i + b j` with
`a ≠ b` are orthogonal. -/
theorem isOrthogonalSquares_add_mul {R : Type*} [Ring R] [NoZeroDivisors R] {a b : R}
    (hab : a ≠ b) : IsOrthogonalSquares (fun i j : R ↦ i + a * j) (fun i j ↦ i + b * j) :=
  isOrthogonalSquares_add_mul_iff.2 ((mem_nonZeroDivisorsLeft_iff R).2 fun _ hd ↦
    (mul_eq_zero.1 hd).resolve_left (sub_ne_zero.2 hab))

end TauCeti
