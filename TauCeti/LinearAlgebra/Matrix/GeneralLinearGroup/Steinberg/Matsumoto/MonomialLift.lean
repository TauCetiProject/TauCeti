/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.Cocycle

import TauCeti.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Monomial matrices with a symbol attached

Let `F` be a field. The central extension of the general linear group behind Matsumoto's theorem is
a group of permutations of the set of pairs `(g, y)`, where `g` is an invertible matrix and `y`
lifts the monomial matrix in the Bruhat cell of `g` by an element of the symbol group of `F`. This
file constructs the lifts `y` (`TauCeti.Matsumoto.MonomialLift`) and the operations on them that
lift left and right multiplication by diagonal matrices and by the matrices `[0, -1; 1, 0]` in two
adjacent rows.

Multiplying `u y u'`, with `u` and `u'` upper unitriangular, by `[0, -1; 1, 0]` either permutes the
rows of `y` or, when this would shorten the permutation and the relevant entry `a` of `u` is not
zero, multiplies them by `a⁻¹` and `a`. This is `TauCeti.Matsumoto.MonomialLift.leftStep`, and
`TauCeti.Matsumoto.MonomialLift.rightStep` is its analogue on the right. A left step also changes
the entries of `u'`, and a right step those of `u`. The main result is that left and right steps
commute once these changes are taken into account; it reduces to identities in rank one, and the
generic one of these applies the Steinberg relation directly.

## Main definitions

* `TauCeti.Matsumoto.MonomialLift`: a monomial matrix with an element of the symbol group.
* `TauCeti.Matsumoto.MonomialLift.leftDiag`, `TauCeti.Matsumoto.MonomialLift.rightDiag`: the lifts
  of multiplication by diagonal matrices.
* `TauCeti.Matsumoto.MonomialLift.leftStep`, `TauCeti.Matsumoto.MonomialLift.rightStep`: the lifts
  of multiplication by a simple reflection.

## Main results

* `TauCeti.Matsumoto.MonomialLift.leftStep_rightStep`: left and right steps commute.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §12,
  where the central extension is constructed as a group of permutations. The explicit formulas
  used here are a variant of that construction.
* H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*, Ann. Sci.
  École Norm. Sup. (4) 2 (1969), 1–62.
-/

public section

noncomputable section

namespace TauCeti.Matsumoto

open SymbolGroup

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

/-- A monomial matrix together with an element of the symbol group: the diagonal part `diag`
relative to Tits' lift of the permutation `perm`, and the element `val`. -/
@[ext]
structure MonomialLift (ι R : Type*) [CommRing R] where
  /-- The diagonal part. -/
  diag : ι → Rˣ
  /-- The permutation. -/
  perm : Equiv.Perm ι
  /-- The element of the symbol group. -/
  val : SymbolGroup R

namespace MonomialLift

/-- Translation of the symbol-group coordinate. -/
def shift (a : SymbolGroup R) (y : MonomialLift ι R) : MonomialLift ι R :=
  ⟨y.diag, y.perm, y.val + a⟩

/-- The lift of left multiplication by the diagonal matrix with entries `e`. -/
def leftDiag (e : ι → Rˣ) (y : MonomialLift ι R) : MonomialLift ι R :=
  ⟨e * y.diag, y.perm, y.val + cocycle e y.diag⟩

/-- The lift of right multiplication by the diagonal matrix with entries `e`. -/
def rightDiag (e : ι → Rˣ) (y : MonomialLift ι R) : MonomialLift ι R :=
  ⟨y.diag * e ∘ y.perm.symm, y.perm,
    y.val + twist y.perm e + cocycle y.diag (e ∘ y.perm.symm)⟩

/-- The lift of left multiplication by the matrix `[0, -1; 1, 0]` in the adjacent rows `k, l`. The
two cases are those in which the reflection lengthens or shortens the permutation. -/
def leftReflection (k l : ι) (y : MonomialLift ι R) : MonomialLift ι R :=
  if y.perm.symm k < y.perm.symm l then
    ⟨y.diag ∘ Equiv.swap k l, Equiv.swap k l * y.perm, y.val - symbol (-y.diag k) (y.diag l)⟩
  else
    ⟨y.diag ∘ Equiv.swap k l * coroot k l (-1), Equiv.swap k l * y.perm,
      y.val - symbol (y.diag k) (y.diag l)⟩

/-- Right multiplication of the permutation alone by a transposition. -/
private def rightSwap (m n : ι) (y : MonomialLift ι R) : MonomialLift ι R :=
  ⟨y.diag, y.perm * Equiv.swap m n, y.val⟩

/-- The lift of right multiplication by the diagonal matrix of the coroot of parameter `r`,
normalized by the symbol `{r, r}`. -/
def rightCoroot (m n : ι) (r : Rˣ) (y : MonomialLift ι R) : MonomialLift ι R :=
  shift (-symbol r r) (rightDiag (coroot m n r) y)

/-- The lift of right multiplication by the matrix `[0, 1; -1, 0]` in the adjacent columns `m, n`.
-/
def rightReflection (m n : ι) (y : MonomialLift ι R) : MonomialLift ι R :=
  if y.perm n < y.perm m then rightSwap m n y
  else rightCoroot m n (-1) (rightSwap m n y)

/-! ### Translations and diagonal matrices -/

omit [Fintype ι] [LinearOrder ι] in
/-- Translation does not change the diagonal part. -/
@[simp]
theorem shift_diag (c : SymbolGroup R) (y : MonomialLift ι R) :
    (shift c y).diag = y.diag := (rfl)

omit [Fintype ι] [LinearOrder ι] in
/-- Translation adds to the symbol. -/
@[simp]
theorem shift_val (c : SymbolGroup R) (y : MonomialLift ι R) :
    (shift c y).val = y.val + c := (rfl)

omit [Fintype ι] [LinearOrder ι] in
/-- Translation does not change the permutation. -/
@[simp]
theorem shift_perm (c : SymbolGroup R) (y : MonomialLift ι R) :
    (shift c y).perm = y.perm := (rfl)

/-- Left multiplication by a diagonal matrix multiplies the diagonal part. -/
@[simp]
theorem leftDiag_diag (e : ι → Rˣ) (y : MonomialLift ι R) :
    (leftDiag e y).diag = e * y.diag := (rfl)

/-- Left multiplication by a diagonal matrix adds a value of the diagonal cocycle to the symbol. -/
@[simp]
theorem leftDiag_val (e : ι → Rˣ) (y : MonomialLift ι R) :
    (leftDiag e y).val = y.val + cocycle e y.diag := (rfl)

/-- Left multiplication by a diagonal matrix does not change the permutation. -/
@[simp]
theorem leftDiag_perm (e : ι → Rˣ) (y : MonomialLift ι R) :
    (leftDiag e y).perm = y.perm := (rfl)

/-- Right multiplication by a diagonal matrix multiplies the diagonal part by the entries permuted
to the rows. -/
@[simp]
theorem rightDiag_diag (e : ι → Rˣ) (y : MonomialLift ι R) :
    (rightDiag e y).diag = y.diag * e ∘ y.perm.symm := (rfl)

/-- Right multiplication by a diagonal matrix adds to the symbol the correction term `twist` and a
value of the diagonal cocycle. -/
@[simp]
theorem rightDiag_val (e : ι → Rˣ) (y : MonomialLift ι R) :
    (rightDiag e y).val = y.val + twist y.perm e + cocycle y.diag (e ∘ y.perm.symm) := (rfl)

/-- Right multiplication by a diagonal matrix does not change the permutation. -/
@[simp]
theorem rightDiag_perm (e : ι → Rˣ) (y : MonomialLift ι R) :
    (rightDiag e y).perm = y.perm := (rfl)

/-- Left multiplications by diagonal matrices compose up to the diagonal cocycle. -/
theorem leftDiag_leftDiag (e f : ι → Rˣ) (y : MonomialLift ι R) :
    leftDiag e (leftDiag f y) = shift (cocycle e f) (leftDiag (e * f) y) := by
  ext1
  · simp [leftDiag, shift, mul_assoc]
  · rfl
  · simp only [leftDiag, shift, cocycle_mul_left, cocycle_mul_right]
    abel

omit [Fintype ι] [LinearOrder ι] in
/-- Translations add. -/
theorem shift_shift (c c' : SymbolGroup R) (y : MonomialLift ι R) :
    shift c (shift c' y) = shift (c + c') y := by
  ext1
  · rfl
  · rfl
  · simp only [shift]; abel

omit [Fintype ι] [LinearOrder ι] in
/-- Translation by zero is the identity. -/
@[simp]
theorem shift_zero (y : MonomialLift ι R) : shift 0 y = y := by
  ext1 <;> simp [shift]

omit [Fintype ι] [LinearOrder ι] in
/-- Distinct elements of the symbol group translate a lift to distinct lifts. -/
theorem shift_left_injective (y : MonomialLift ι R) :
    Function.Injective fun c ↦ shift c y := fun c c' h ↦ by
  simpa [shift] using congrArg val h

/-- Left and right multiplications by diagonal matrices commute. -/
theorem leftDiag_rightDiag (e f : ι → Rˣ) (y : MonomialLift ι R) :
    leftDiag e (rightDiag f y) = rightDiag f (leftDiag e y) := by
  ext1
  · simp [leftDiag, rightDiag, mul_assoc]
  · rfl
  · simp only [leftDiag, rightDiag, cocycle_mul_left, cocycle_mul_right]
    abel

/-- Left multiplication by a diagonal matrix commutes with translations. -/
theorem leftDiag_shift (e : ι → Rˣ) (w : SymbolGroup R) (y : MonomialLift ι R) :
    leftDiag e (shift w y) = shift w (leftDiag e y) := by
  ext1 <;> simp [leftDiag, shift, add_right_comm]

omit [Fintype ι] in
/-- A left reflection commutes with translations. -/
theorem leftReflection_shift (k l : ι) (w : SymbolGroup R) (y : MonomialLift ι R) :
    leftReflection k l (shift w y) = shift w (leftReflection k l y) := by
  by_cases h : y.perm.symm k < y.perm.symm l
  · ext1 <;> simp [leftReflection, shift, h, sub_add_eq_add_sub]
  · ext1 <;> simp [leftReflection, shift, h, sub_add_eq_add_sub]

/-- Right multiplication by a diagonal matrix commutes with translations. -/
theorem rightDiag_shift (e : ι → Rˣ) (w : SymbolGroup R) (y : MonomialLift ι R) :
    rightDiag e (shift w y) = shift w (rightDiag e y) := by
  ext1 <;> simp [rightDiag, shift, add_right_comm]

/-- The definition of `rightCoroot` as a translate of `rightDiag`. -/
theorem rightCoroot_eq (m n : ι) (r : Rˣ) (y : MonomialLift ι R) :
    rightCoroot m n r y = shift (-symbol r r) (rightDiag (coroot m n r) y) := (rfl)

/-- Right multiplication by a coroot multiplies the diagonal part by the permuted coroot. -/
@[simp]
theorem rightCoroot_diag (m n : ι) (r : Rˣ) (y : MonomialLift ι R) :
    (rightCoroot m n r y).diag = y.diag * coroot (y.perm m) (y.perm n) r := by
  rw [rightCoroot, shift_diag, rightDiag_diag, coroot_comp_symm]

/-- Right multiplication by a coroot does not change the permutation. -/
@[simp]
theorem rightCoroot_perm (m n : ι) (r : Rˣ) (y : MonomialLift ι R) :
    (rightCoroot m n r y).perm = y.perm := (rfl)

/-- The symbol of a lift after right multiplication by a coroot. -/
@[simp]
theorem rightCoroot_val (m n : ι) (r : Rˣ) (y : MonomialLift ι R) :
    (rightCoroot m n r y).val = y.val + twist y.perm (coroot m n r) +
      cocycle y.diag (coroot (y.perm m) (y.perm n) r) - symbol r r := by
  rw [rightCoroot, shift_val, rightDiag_val, coroot_comp_symm, sub_eq_add_neg]

omit [Fintype ι] in
/-- The coordinates of a left reflection that lengthens the permutation. -/
theorem leftReflection_of_lt {k l : ι} {y : MonomialLift ι R}
    (h : y.perm.symm k < y.perm.symm l) :
    leftReflection k l y = ⟨y.diag ∘ Equiv.swap k l, Equiv.swap k l * y.perm,
      y.val - symbol (-y.diag k) (y.diag l)⟩ := by
  rw [leftReflection, ite_eq_left h]

omit [Fintype ι] in
/-- The coordinates of a left reflection that does not lengthen the permutation. -/
theorem leftReflection_of_not_lt {k l : ι} {y : MonomialLift ι R}
    (h : ¬y.perm.symm k < y.perm.symm l) :
    leftReflection k l y = ⟨y.diag ∘ Equiv.swap k l * coroot k l (-1), Equiv.swap k l * y.perm,
      y.val - symbol (y.diag k) (y.diag l)⟩ := by
  rw [leftReflection, ite_eq_right h]

/-- A right reflection that shortens the permutation changes the permutation only. -/
theorem rightReflection_of_gt {m n : ι} {y : MonomialLift ι R} (h : y.perm n < y.perm m) :
    rightReflection m n y = ⟨y.diag, y.perm * Equiv.swap m n, y.val⟩ := by
  rw [rightReflection, ite_eq_left h, rightSwap]

/-- A right reflection that does not shorten the permutation changes the permutation and multiplies
by the coroot of parameter `-1`. -/
theorem rightReflection_of_not_gt {m n : ι} {y : MonomialLift ι R} (h : ¬y.perm n < y.perm m) :
    rightReflection m n y =
      rightCoroot m n (-1) ⟨y.diag, y.perm * Equiv.swap m n, y.val⟩ := by
  rw [rightReflection, ite_eq_right h, rightSwap]

/-- Right coroot multiplications commute with translations. -/
theorem rightCoroot_shift (m n : ι) (r : Rˣ) (c : SymbolGroup R) (y : MonomialLift ι R) :
    rightCoroot m n r (shift c y) = shift c (rightCoroot m n r y) := by
  rw [rightCoroot, rightCoroot, rightDiag_shift, shift_shift, shift_shift, add_comm]

/-- Right reflections commute with translations. -/
theorem rightReflection_shift (m n : ι) (c : SymbolGroup R) (y : MonomialLift ι R) :
    rightReflection m n (shift c y) = shift c (rightReflection m n y) := by
  have hs : rightSwap m n (shift c y) = shift c (rightSwap m n y) := rfl
  by_cases h : y.perm n < y.perm m
  · simp only [rightReflection, shift_perm, h, ite_true, hs]
  · simp only [rightReflection, shift_perm, h, ite_false, hs, rightCoroot_shift]

/-- Left diagonal multiplications commute with right coroot multiplications. -/
theorem leftDiag_rightCoroot (e : ι → Rˣ) (m n : ι) (r : Rˣ) (y : MonomialLift ι R) :
    leftDiag e (rightCoroot m n r y) = rightCoroot m n r (leftDiag e y) := by
  rw [rightCoroot, leftDiag_shift, leftDiag_rightDiag, rightCoroot]

/-- Left diagonal multiplications commute with right reflections. -/
theorem leftDiag_rightReflection (e : ι → Rˣ) (m n : ι) (y : MonomialLift ι R) :
    leftDiag e (rightReflection m n y) = rightReflection m n (leftDiag e y) := by
  by_cases h : y.perm n < y.perm m
  · simp [rightReflection, h, leftDiag, rightSwap]
  · have h' : ¬(leftDiag e y).perm n < (leftDiag e y).perm m := h
    rw [rightReflection, rightReflection, ite_eq_right h, ite_eq_right h', leftDiag_rightCoroot]
    -- `rightSwap` changes the permutation only and `leftDiag` the other two components.
    rfl

/-! ### Reflections and diagonal matrices -/

section Field

variable {F : Type*} [Field F]

/-- Left reflections commute with right diagonal multiplications. -/
theorem leftReflection_rightDiag {k l : ι} (h : k ⋖ l) (e : ι → Fˣ) (y : MonomialLift ι F) :
    leftReflection k l (rightDiag e y) = rightDiag e (leftReflection k l y) := by
  obtain ⟨d, p, z⟩ := y
  have hcomp : e ∘ (Equiv.swap k l * p).symm = (e ∘ p.symm) ∘ Equiv.swap k l := by
    funext i
    simp [Equiv.Perm.mul_symm_apply]
  have hE := cocycle_comp_swap h d (e ∘ p.symm)
  rcases lt_or_ge (p.symm k) (p.symm l) with hp | hp
  · simp only [leftReflection, rightDiag, hp, ite_true]
    ext1
    · rfl
    · rfl
    · simp only [hcomp, hE, twist_swap_mul h p hp, Pi.mul_apply, Function.comp_apply,
        symbol_mul_left, symbol_mul_right, symbol_neg_left]
      rw [symbol_swap (e (p.symm k)) (d l)]
      abel
  · have hp' : p.symm l < p.symm k := lt_of_le_of_ne hp (p.symm.injective.ne h.lt.ne')
    have ht := twist_swap_mul h (Equiv.swap k l * p) (by simpa [← Equiv.Perm.inv_def] using hp') e
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at ht
    simp only [leftReflection, rightDiag, hp.not_gt, ite_false]
    ext1
    · simp only [hcomp]
      funext i
      simp [mul_right_comm]
    · rfl
    · simp only [hcomp, hE, ht, Pi.mul_apply, Function.comp_apply, cocycle_mul_left,
        cocycle_coroot_left h, symbol_mul_left, symbol_mul_right, symbol_neg_left]
      rw [Equiv.Perm.mul_symm_apply, Equiv.Perm.mul_symm_apply, Equiv.symm_swap,
        Equiv.swap_apply_left, Equiv.swap_apply_right, symbol_swap (e (p.symm k)) (d l),
        symbol_swap (e (p.symm l)) (e (p.symm k)), symbol_one_left]
      linear_combination (norm := module) -two_nsmul_symbol_neg_one (e (p.symm k))

/-! ### Left and right steps -/

open scoped Classical in
/-- The effect on the monomial part of left multiplication by the matrix `[0, -1; 1, 0]` in the
adjacent rows `k, l`, when the matrix has the form `u y u'` with `u` upper unitriangular of
`(k, l)` entry `a`. If `a ≠ 0` and the reflection shortens the permutation, then the rank-one
identity `[0, -1; 1, a] = [1, -a⁻¹; 0, 1] [a⁻¹, 0; 0, a] [1, 0; a⁻¹, 1]` replaces the reflection
by a diagonal matrix. -/
def leftStep (k l : ι) (a : F) (y : MonomialLift ι F) : MonomialLift ι F :=
  if h : a = 0 ∨ y.perm.symm k < y.perm.symm l then leftReflection k l y
  else leftDiag (coroot k l (Units.mk0 a fun ha ↦ h (.inl ha))⁻¹) y

open scoped Classical in
/-- The effect on the monomial part of right multiplication by the matrix `[0, 1; -1, 0]` in the
adjacent columns `m, n`, when the matrix has the form `u y u'` with `u'` upper unitriangular of
`(m, n)` entry `b`. -/
def rightStep (m n : ι) (b : F) (y : MonomialLift ι F) : MonomialLift ι F :=
  if h : b = 0 ∨ y.perm m < y.perm n then rightReflection m n y
  else rightCoroot m n (-Units.mk0 b fun hb ↦ h (.inl hb)) y

/-- A left step of parameter zero is the reflection. -/
@[simp]
theorem leftStep_zero (k l : ι) (y : MonomialLift ι F) :
    leftStep k l 0 y = leftReflection k l y := by simp [leftStep]

/-- A right step of parameter zero is the reflection. -/
@[simp]
theorem rightStep_zero (m n : ι) (y : MonomialLift ι F) :
    rightStep m n 0 y = rightReflection m n y := by simp [rightStep]

/-- A left step that lengthens the permutation is the reflection. -/
theorem leftStep_of_lt {k l : ι} (a : F) {y : MonomialLift ι F}
    (h : y.perm.symm k < y.perm.symm l) : leftStep k l a y = leftReflection k l y := by
  simp [leftStep, h]

/-- A right step that lengthens the permutation is the reflection. -/
theorem rightStep_of_lt {m n : ι} (b : F) {y : MonomialLift ι F}
    (h : y.perm m < y.perm n) : rightStep m n b y = rightReflection m n y := by
  simp [rightStep, h]

/-- A left step of nonzero parameter that does not lengthen the permutation is a diagonal
multiplication. -/
theorem leftStep_coe {k l : ι} (a : Fˣ) {y : MonomialLift ι F}
    (h : ¬y.perm.symm k < y.perm.symm l) :
    leftStep k l (a : F) y = leftDiag (coroot k l a⁻¹) y := by
  simp [leftStep, h]

/-- A right step of nonzero parameter that does not lengthen the permutation is a diagonal
multiplication. -/
theorem rightStep_coe {m n : ι} (b : Fˣ) {y : MonomialLift ι F}
    (h : ¬y.perm m < y.perm n) :
    rightStep m n (b : F) y = rightCoroot m n (-b) y := by
  simp [rightStep, h]

/-- The nonzero entry in row `a` of the monomial matrix, including the Tits sign. -/
def entry (y : MonomialLift ι R) (a : ι) : Rˣ := y.diag a * titsSign y.perm a

/-- The nonzero entry in row `a` is the diagonal part times the Tits sign of the permutation. -/
theorem entry_apply (y : MonomialLift ι R) (a : ι) :
    y.entry a = y.diag a * titsSign y.perm a := (rfl)

/-- The change in the `(m, n)` entry of the right unipotent factor under a left step of parameter
`a` in rows `k, l`. It vanishes unless the permutation matches the two pairs of indices. -/
def leftCorrection (k l m n : ι) (a : F) (y : MonomialLift ι F) : F :=
  if y.perm m = k ∧ y.perm n = l then (y.entry k : F)⁻¹ * a * y.entry l
  else if y.perm m = l ∧ y.perm n = k then (y.entry l : F)⁻¹ * a⁻¹ * y.entry k else 0

/-- The change in the `(k, l)` entry of the left unipotent factor under a right step of parameter
`b` in columns `m, n`. It vanishes unless the permutation matches the two pairs of indices. -/
def rightCorrection (k l m n : ι) (b : F) (y : MonomialLift ι F) : F :=
  if y.perm m = k ∧ y.perm n = l then y.entry k * b * (y.entry l : F)⁻¹
  else if y.perm m = l ∧ y.perm n = k then y.entry k * b⁻¹ * (y.entry l : F)⁻¹ else 0

omit [Fintype ι] [LinearOrder ι] in
private theorem symm_eq_iff (p : Equiv.Perm ι) (k l m n : ι) :
    p.symm k = m ∧ p.symm l = n ↔ p m = k ∧ p n = l := by
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, eq_comm, @eq_comm _ l]

/-- A left step of parameter zero does not change the right unipotent factor. -/
@[simp]
theorem leftCorrection_zero (k l m n : ι) (y : MonomialLift ι F) :
    leftCorrection k l m n 0 y = 0 := by
  simp [leftCorrection]

/-- A right step of parameter zero does not change the left unipotent factor. -/
@[simp]
theorem rightCorrection_zero (k l m n : ι) (y : MonomialLift ι F) :
    rightCorrection k l m n 0 y = 0 := by
  simp [rightCorrection]

/-- The correction of a left step that lengthens the permutation. -/
theorem leftCorrection_of_lt {k l m n : ι} (hmn : m < n) (a : F) {y : MonomialLift ι F}
    (h : y.perm.symm k < y.perm.symm l) : leftCorrection k l m n a y =
      if y.perm.symm k = m ∧ y.perm.symm l = n then ((y.entry k)⁻¹ : Fˣ) * a * y.entry l
      else 0 := by
  have h2 : ¬(y.perm m = l ∧ y.perm n = k) := by
    rw [← symm_eq_iff]
    rintro ⟨rfl, rfl⟩
    exact h.not_gt hmn
  simp [leftCorrection, symm_eq_iff, h2]

/-- The correction of a left step that shortens the permutation. -/
theorem leftCorrection_of_gt {k l m n : ι} (hmn : m < n) (a : F) {y : MonomialLift ι F}
    (h : y.perm.symm l < y.perm.symm k) : leftCorrection k l m n a y =
      if y.perm.symm l = m ∧ y.perm.symm k = n then ((y.entry l)⁻¹ : Fˣ) * a⁻¹ * y.entry k
      else 0 := by
  have h2 : ¬(y.perm m = k ∧ y.perm n = l) := by
    rw [← symm_eq_iff]
    rintro ⟨rfl, rfl⟩
    exact h.not_gt hmn
  simp [leftCorrection, symm_eq_iff, h2]

/-- The correction of a right step that lengthens the permutation. -/
theorem rightCorrection_of_lt {k l m n : ι} (hkl : k < l) (b : F) {y : MonomialLift ι F}
    (h : y.perm m < y.perm n) : rightCorrection k l m n b y =
      if y.perm m = k ∧ y.perm n = l then
        y.entry (y.perm m) * b * ((y.entry (y.perm n))⁻¹ : Fˣ) else 0 := by
  have h2 : ¬(y.perm m = l ∧ y.perm n = k) := by
    rintro ⟨rfl, rfl⟩
    exact h.not_gt hkl
  by_cases h1 : y.perm m = k ∧ y.perm n = l <;> simp [rightCorrection, h1, h2]

/-- The correction of a right step that shortens the permutation. -/
theorem rightCorrection_of_gt {k l m n : ι} (hkl : k < l) (b : F) {y : MonomialLift ι F}
    (h : y.perm n < y.perm m) : rightCorrection k l m n b y =
      if y.perm m = l ∧ y.perm n = k then
        y.entry (y.perm n) * b⁻¹ * ((y.entry (y.perm m))⁻¹ : Fˣ) else 0 := by
  have h2 : ¬(y.perm m = k ∧ y.perm n = l) := by
    rintro ⟨rfl, rfl⟩
    exact h.not_gt hkl
  by_cases h1 : y.perm m = l ∧ y.perm n = k <;> simp [rightCorrection, h1, h2, hkl.ne']

/-! ### Rank-one identities -/

section RankOne

variable {k l m n : ι} {d : ι → Fˣ} {p : Equiv.Perm ι} {z : SymbolGroup F}

section CommRing

variable {d : ι → Rˣ} {z : SymbolGroup R}

private theorem rightCoroot_mk (h : m ⋖ n) (hkl : k ⋖ l) (hm : p m = l) (hn : p n = k) {r : Rˣ}
    (hr : symbol (-r) r = 0) :
    rightCoroot m n r ⟨d, p, z⟩ =
      ⟨d * coroot k l r⁻¹, p, z + symbol (d k) r - symbol r r⟩ := by
  subst hm hn
  have hc : coroot (p m) (p n) r = coroot (p n) (p m) r⁻¹ := coroot_symm _ _ _
  ext1
  · simp [rightCoroot, rightDiag, shift, coroot_comp_symm, hc]
  · rfl
  · simp [rightCoroot, rightDiag, shift, coroot_comp_symm, twist_coroot h p (.inr hkl) hr, hc,
      cocycle_coroot_right hkl, sub_eq_add_neg]

private theorem leftDiag_coroot_mk (hkl : k ⋖ l) (a : Rˣ) :
    leftDiag (coroot k l a) ⟨d, p, z⟩ = ⟨coroot k l a * d, p, z + symbol a (d l)⟩ := by
  ext1 <;> simp [leftDiag, cocycle_coroot_left hkl]

private theorem rightReflection_mk_of_neg (hkl : k ⋖ l) (hm : p m = l) (hn : p n = k) :
    rightReflection m n ⟨d, p, z⟩ = ⟨d, p * Equiv.swap m n, z⟩ := by
  simp [rightReflection, rightSwap, hkl.lt, hm, hn]

private theorem rightReflection_mk_of_pos (h : m ⋖ n) (hkl : k ⋖ l) (hm : p m = k) (hn : p n = l) :
    rightReflection m n ⟨d, p, z⟩ =
      ⟨d * coroot k l (-1), p * Equiv.swap m n, z + symbol (d k) (-1) - symbol (-1) (-1)⟩ := by
  rw [rightReflection, ite_eq_right (by simp [hm, hn, hkl.lt.le]), rightSwap,
    rightCoroot_mk h hkl (by simp [hn]) (by simp [hm]) (by simp), inv_neg, inv_one]

omit [Fintype ι] in
private theorem leftReflection_mk_of_pos (h : m ⋖ n) (hm : p m = k) (hn : p n = l) :
    leftReflection k l ⟨d, p, z⟩ =
      ⟨d ∘ Equiv.swap k l, p * Equiv.swap m n, z - symbol (-d k) (d l)⟩ := by
  subst hm hn
  ext1
  · simp [leftReflection, h.lt]
  · simp [leftReflection, h.lt, Equiv.mul_swap_eq_swap_mul]
  · simp [leftReflection, h.lt]

omit [Fintype ι] in
private theorem leftReflection_mk_of_neg (h : m ⋖ n) (hm : p m = l) (hn : p n = k) :
    leftReflection k l ⟨d, p, z⟩ =
      ⟨d ∘ Equiv.swap k l * coroot k l (-1), p * Equiv.swap m n, z - symbol (d k) (d l)⟩ := by
  subst hm hn
  ext1
  · simp [leftReflection, h.lt.not_gt]
  · simp [leftReflection, h.lt.not_gt, Equiv.mul_swap_eq_swap_mul, Equiv.swap_comm]
  · simp [leftReflection, h.lt.not_gt]

end CommRing

private theorem rightCoroot_mk_of_neg (h : m ⋖ n) (hkl : k ⋖ l) (hm : p m = l) (hn : p n = k)
    (r : Fˣ) :
    rightCoroot m n r ⟨d, p, z⟩ =
      ⟨d * coroot k l r⁻¹, p, z + symbol (d k) r - symbol r (-1)⟩ := by
  rw [rightCoroot_mk h hkl hm hn (symbol_neg_self_left r), symbol_self r]

omit [Fintype ι] in
private theorem ext_pair (k l : ι) {d d' : ι → Rˣ} (hk : d k = d' k) (hl : d l = d' l)
    (h : ∀ i, i ≠ k → i ≠ l → d i = d' i) : d = d' := by
  funext i
  by_cases hik : i = k
  · exact hik ▸ hk
  by_cases hil : i = l
  · exact hil ▸ hl
  exact h i hik hil

/-- Rules for bringing symbols with signs to a normal form: `ε` stands for `-1`, but is kept opaque
so that rewriting `-u` to `ε * u` terminates. -/
private theorem exists_neg_one : ∃ ε : Fˣ, (∀ u : Fˣ, -u = ε * u) ∧
    (∀ u : Fˣ, symbol u u = symbol u ε) ∧ (∀ u : Fˣ, symbol ε u = symbol u ε) ∧
    ∀ u : Fˣ, 2 • symbol u ε = 0 :=
  ⟨-1, fun u ↦ (neg_one_mul u).symm, symbol_self, isSteinbergPairing_symbol.map_neg_one_left,
    two_nsmul_symbol_neg_one⟩

private theorem leftReflection_rightReflection_of_pos {d : ι → Rˣ} {z : SymbolGroup R} (h : m ⋖ n)
    (hkl : k ⋖ l) (hm : p m = k) (hn : p n = l) :
    leftReflection k l (rightReflection m n ⟨d, p, z⟩) =
      rightReflection m n (leftReflection k l ⟨d, p, z⟩) := by
  have hkl' := hkl.lt.ne
  rw [rightReflection_mk_of_pos h hkl hm hn, leftReflection_mk_of_pos h hm hn,
    leftReflection_mk_of_neg h (by simp [hn]) (by simp [hm]),
    rightReflection_mk_of_neg hkl (by simp [hn]) (by simp [hm])]
  ext1
  · refine ext_pair k l ?_ ?_ fun i h1 h2 ↦ ?_
    · simp [coroot_apply_left hkl', coroot_apply_right hkl']
    · simp [coroot_apply_left hkl', coroot_apply_right hkl']
    · simp [coroot_apply_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp [mul_assoc]
  · have h1 : symbol (d k * -1) (d l * -1) =
        symbol (-d k) (d l) + (symbol (d k) (-1) + symbol (-1) (-1)) := by
      rw [mul_neg_one, symbol_mul_right, ← neg_one_mul (d k), symbol_mul_left (-1) (d k) (-1),
        add_comm (symbol (d k) (-1))]
    simp only [Pi.mul_apply, coroot_apply_left hkl', coroot_apply_right hkl', inv_neg, inv_one, h1]
    linear_combination (norm := module) -two_nsmul_symbol_neg_one (-1 : Rˣ)

private theorem leftReflection_rightReflection_of_neg (h : m ⋖ n) (hkl : k ⋖ l) (hm : p m = l)
    (hn : p n = k) :
    leftReflection k l (rightReflection m n ⟨d, p, z⟩) =
      rightReflection m n (leftReflection k l ⟨d, p, z⟩) := by
  have hkl' := hkl.lt.ne
  obtain ⟨ε, hε, _, hc, ht⟩ := exists_neg_one (F := F)
  rw [rightReflection_mk_of_neg hkl hm hn, leftReflection_mk_of_neg h hm hn,
    leftReflection_mk_of_pos h (by simp [hn]) (by simp [hm]),
    rightReflection_mk_of_pos h hkl (by simp [hn]) (by simp [hm])]
  ext1
  · refine ext_pair k l ?_ ?_ fun i h1 h2 ↦ ?_
    · simp [coroot_apply_left hkl']
    · simp [coroot_apply_right hkl']
    · simp [coroot_apply_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp [mul_assoc]
  · simp only [Pi.mul_apply, Function.comp_apply, Equiv.swap_apply_left,
      coroot_apply_left hkl', hε, mul_one, symbol_mul_left, hc]
    linear_combination (norm := module) -ht (d l)

private theorem leftDiag_rightReflection_eq_rightCoroot_leftReflection (h : m ⋖ n) (hkl : k ⋖ l)
    (hm : p m = k) (hn : p n = l) (a : Fˣ) :
    leftDiag (coroot k l a⁻¹) (rightReflection m n ⟨d, p, z⟩) =
      rightCoroot m n (-(a * d l * (d k)⁻¹)) (leftReflection k l ⟨d, p, z⟩) := by
  have hkl' := hkl.lt.ne
  obtain ⟨ε, hε, hs, hc, ht⟩ := exists_neg_one (F := F)
  rw [rightReflection_mk_of_pos h hkl hm hn, leftReflection_mk_of_pos h hm hn,
    leftDiag_coroot_mk hkl, rightCoroot_mk_of_neg h hkl (by simp [hn]) (by simp [hm])]
  ext1
  · refine ext_pair k l ?_ ?_ fun i h1 h2 ↦ ?_
    · simp [coroot_apply_left hkl', Units.ext_iff]
      field_simp
    · simp [coroot_apply_right hkl']
    · simp [coroot_apply_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp
  · simp only [Pi.mul_apply, Function.comp_apply, Equiv.swap_apply_left,
      coroot_apply_right hkl', hε, mul_one, symbol_mul_left,
      symbol_mul_right, symbol_inv_left, symbol_inv_right, hs, hc]
    linear_combination (norm := module) symbol_swap (d k) (d l) - symbol_swap a (d l) + ht a

private theorem leftReflection_rightReflection_eq_rightCoroot_leftDiag (h : m ⋖ n) (hkl : k ⋖ l)
    (hm : p m = l) (hn : p n = k) (a : Fˣ) :
    leftReflection k l (rightReflection m n ⟨d, p, z⟩) =
      rightCoroot m n (d k * (a * d l)⁻¹) (leftDiag (coroot k l a⁻¹) ⟨d, p, z⟩) := by
  have hkl' := hkl.lt.ne
  obtain ⟨ε, hε, hs, hc, ht⟩ := exists_neg_one (F := F)
  rw [rightReflection_mk_of_neg hkl hm hn, leftReflection_mk_of_pos h (by simp [hn]) (by simp [hm]),
    leftDiag_coroot_mk hkl,
    rightCoroot_mk_of_neg h hkl hm hn]
  ext1
  · refine ext_pair k l ?_ ?_ fun i h1 h2 ↦ ?_
    · simp [coroot_apply_left hkl', Units.ext_iff]
      field_simp
    · simp [coroot_apply_right hkl', Units.ext_iff]
      field_simp
    · simp [coroot_apply_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp [mul_assoc]
  · simp only [Pi.mul_apply,
      coroot_apply_left hkl', hε, mul_one, symbol_mul_left,
      symbol_mul_right, symbol_inv_left, symbol_inv_right, hs, hc]
    linear_combination (norm := module) symbol_swap (d k) a - ht (d l) - ht a

private theorem leftDiag_rightCoroot_eq_rightReflection_leftReflection (h : m ⋖ n) (hkl : k ⋖ l)
    (hm : p m = l) (hn : p n = k) (r : Fˣ) :
    leftDiag (coroot k l (d k * (r * d l)⁻¹)⁻¹) (rightCoroot m n r ⟨d, p, z⟩) =
      rightReflection m n (leftReflection k l ⟨d, p, z⟩) := by
  have hkl' := hkl.lt.ne
  obtain ⟨ε, hε, hs, _, _⟩ := exists_neg_one (F := F)
  rw [rightCoroot_mk_of_neg h hkl hm hn, leftDiag_coroot_mk hkl, leftReflection_mk_of_neg h hm hn,
    rightReflection_mk_of_pos h hkl (by simp [hn]) (by simp [hm])]
  ext1
  · refine ext_pair k l ?_ ?_ fun i h1 h2 ↦ ?_
    · simp [coroot_apply_left hkl']
    · simp [coroot_apply_right hkl', Units.ext_iff]
      field_simp
    · simp [coroot_apply_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp [mul_assoc]
  · simp only [Pi.mul_apply, Function.comp_apply, Equiv.swap_apply_left,
      coroot_apply_left hkl', coroot_apply_right hkl', hε, mul_one, symbol_mul_left,
      symbol_mul_right, symbol_inv_left, symbol_inv_right, hs]
    linear_combination (norm := module) symbol_swap r (d l)

private theorem rightReflection_leftDiag_eq_leftReflection_rightCoroot (h : m ⋖ n) (hkl : k ⋖ l)
    (hm : p m = l) (hn : p n = k) (a : Fˣ) :
    rightReflection m n (leftDiag (coroot k l a⁻¹) ⟨d, p, z⟩) =
      leftReflection k l (rightCoroot m n (-(d k * (a * d l)⁻¹)) ⟨d, p, z⟩) := by
  have hkl' := hkl.lt.ne
  obtain ⟨ε, hε, hs, hc, ht⟩ := exists_neg_one (F := F)
  rw [rightCoroot_mk_of_neg h hkl hm hn, leftDiag_coroot_mk hkl, leftReflection_mk_of_neg h hm hn,
    rightReflection_mk_of_neg hkl hm hn]
  ext1
  · refine ext_pair k l ?_ ?_ fun i h1 h2 ↦ ?_
    · simp [coroot_apply_left hkl', coroot_apply_right hkl', Units.ext_iff]
      field_simp
    · simp [coroot_apply_left hkl', coroot_apply_right hkl']
    · simp [coroot_apply_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp
  · simp only [Pi.mul_apply,
      coroot_apply_left hkl', coroot_apply_right hkl', hε, mul_one, symbol_mul_left,
      symbol_mul_right, symbol_inv_left, symbol_inv_right, hs, hc]
    linear_combination (norm := module) symbol_swap (d k) a + symbol_swap (d k) (d l) -
      symbol_swap a (d l) - ht (d k)

/-- The generic rank-one identity. Its two sides differ by the symbol `{w, q}`, which vanishes by
the Steinberg relation because `q + w = 1`. -/
private theorem rightCoroot_leftDiag_eq_leftDiag_rightCoroot (h : m ⋖ n) (hkl : k ⋖ l)
    (hm : p m = l) (hn : p n = k) (a b q w : Fˣ)
    (hx : d k = a * b * d l * w) (hq : (q : F) + w = 1) :
    rightCoroot m n (-(b * q)) (leftDiag (coroot k l a⁻¹) ⟨d, p, z⟩) =
      leftDiag (coroot k l (a * q)⁻¹) (rightCoroot m n (-b) ⟨d, p, z⟩) := by
  have hkl' := hkl.lt.ne
  obtain ⟨ε, hε, hs, _, _⟩ := exists_neg_one (F := F)
  have hqw : symbol w q = 0 := symbol_eq_zero_of_add_eq_one (by rw [add_comm, hq])
  rw [leftDiag_coroot_mk hkl, rightCoroot_mk_of_neg h hkl hm hn, leftDiag_coroot_mk hkl,
    rightCoroot_mk_of_neg h hkl hm hn]
  ext1
  · refine ext_pair k l ?_ ?_ fun i h1 h2 ↦ ?_
    · simp [coroot_apply_left hkl', Units.ext_iff]
      field_simp
    · simp [coroot_apply_right hkl', Units.ext_iff]
      field_simp
    · simp [coroot_apply_of_ne h1 h2]
  · simp
  · simp only [Pi.mul_apply,
      coroot_apply_left hkl', coroot_apply_right hkl', hε, mul_one, symbol_mul_left,
      symbol_mul_right, symbol_inv_left, symbol_inv_right, hs, hx]
    linear_combination (norm := module) symbol_swap b q + symbol_swap (d l) q + hqw

end RankOne

/-! ### Left operations commute with right operations -/

section Commute

variable {k l m n : ι}

/-- Left reflections commute with right coroot multiplications. -/
theorem leftReflection_rightCoroot (hkl : k ⋖ l) (m n : ι) (r : Fˣ) (y : MonomialLift ι F) :
    leftReflection k l (rightCoroot m n r y) = rightCoroot m n r (leftReflection k l y) := by
  rw [rightCoroot, leftReflection_shift, leftReflection_rightDiag hkl, rightCoroot]

omit [Fintype ι] in
/-- A left reflection multiplies the permutation by the transposition on the left. -/
@[simp]
theorem leftReflection_perm (k l : ι) (y : MonomialLift ι R) :
    (leftReflection k l y).perm = Equiv.swap k l * y.perm := by
  rw [leftReflection]; split_ifs <;> rfl

/-- A right reflection multiplies the permutation by the transposition on the right. -/
@[simp]
theorem rightReflection_perm (m n : ι) (y : MonomialLift ι R) :
    (rightReflection m n y).perm = y.perm * Equiv.swap m n := by
  rw [rightReflection]; split_ifs <;> rfl

omit [Fintype ι] in
private theorem leftReflection_rightSwap (h : m ⋖ n) (y : MonomialLift ι R)
    (h₁ : ¬(y.perm m = k ∧ y.perm n = l)) (h₂ : ¬(y.perm m = l ∧ y.perm n = k)) :
    leftReflection k l (rightSwap m n y) = rightSwap m n (leftReflection k l y) := by
  have hlt := Equiv.Perm.mul_swap_symm_apply_lt_iff h y.perm h₁ h₂
  by_cases hy : y.perm.symm k < y.perm.symm l
  · simp [leftReflection, rightSwap, hlt, hy, mul_assoc]
  · simp [leftReflection, rightSwap, hlt, hy, mul_assoc]

/-- Left and right reflections commute. -/
theorem leftReflection_rightReflection (hkl : k ⋖ l) (h : m ⋖ n) (y : MonomialLift ι F) :
    leftReflection k l (rightReflection m n y) = rightReflection m n (leftReflection k l y) := by
  by_cases h₁ : y.perm m = k ∧ y.perm n = l
  · exact leftReflection_rightReflection_of_pos h hkl h₁.1 h₁.2
  by_cases h₂ : y.perm m = l ∧ y.perm n = k
  · exact leftReflection_rightReflection_of_neg h hkl h₂.1 h₂.2
  have hlt : (leftReflection k l y).perm n < (leftReflection k l y).perm m ↔
      y.perm n < y.perm m := by
    rw [leftReflection_perm]
    exact Equiv.swap_apply_lt_swap_apply_iff hkl (by tauto) (by tauto)
  by_cases hy : y.perm n < y.perm m
  · rw [rightReflection, ite_eq_left hy, rightReflection, ite_eq_left (hlt.2 hy),
      leftReflection_rightSwap h y h₁ h₂]
  · rw [rightReflection, ite_eq_right hy, rightReflection, ite_eq_right (mt hlt.1 hy),
      leftReflection_rightCoroot hkl, leftReflection_rightSwap h y h₁ h₂]

private theorem leftStep_rightStep_of_ne (hkl : k ⋖ l) (h : m ⋖ n) (a b : F) (y : MonomialLift ι F)
    (h₁ : ¬(y.perm m = k ∧ y.perm n = l)) (h₂ : ¬(y.perm m = l ∧ y.perm n = k)) :
    leftStep k l a (rightStep m n b y) = rightStep m n b (leftStep k l a y) := by
  have hL : ∀ x : MonomialLift ι F, (x.perm = y.perm ∨ x.perm = y.perm * Equiv.swap m n) →
      (x.perm.symm k < x.perm.symm l ↔ y.perm.symm k < y.perm.symm l) := by
    rintro x (hx | hx)
    · rw [hx]
    · rw [hx, Equiv.Perm.mul_swap_symm_apply_lt_iff h y.perm h₁ h₂]
  have hR : ∀ x : MonomialLift ι F, (x.perm = y.perm ∨ x.perm = Equiv.swap k l * y.perm) →
      (x.perm m < x.perm n ↔ y.perm m < y.perm n) := by
    rintro x (hx | hx)
    · rw [hx]
    · rw [hx]
      exact Equiv.swap_apply_lt_swap_apply_iff hkl h₁ h₂
  by_cases ha : a = 0 ∨ y.perm.symm k < y.perm.symm l <;>
  by_cases hb : b = 0 ∨ y.perm m < y.perm n
  · have h3 := hL (rightReflection m n y) (.inr (rightReflection_perm _ _ _))
    have h4 := hR (leftReflection k l y) (.inr (leftReflection_perm _ _ _))
    simp only [rightStep, leftStep, ha, hb, h3, h4, dite_true, leftReflection_rightReflection hkl h]
  · have h3 := hL (rightCoroot m n (-Units.mk0 b fun h ↦ hb (.inl h)) y) (.inl rfl)
    have h4 := hR (leftReflection k l y) (.inr (leftReflection_perm _ _ _))
    simp only [rightStep, leftStep, ha, hb, h3, h4, dite_true, dite_false,
      leftReflection_rightCoroot hkl]
  · have h3 := hL (rightReflection m n y) (.inr (rightReflection_perm _ _ _))
    have h4 := hR (leftDiag (coroot k l (Units.mk0 a fun h ↦ ha (.inl h))⁻¹) y) (.inl rfl)
    simp only [rightStep, leftStep, ha, hb, h3, h4, dite_true, dite_false, leftDiag_rightReflection]
  · have h3 := hL (rightCoroot m n (-Units.mk0 b fun h ↦ hb (.inl h)) y) (.inl rfl)
    have h4 := hR (leftDiag (coroot k l (Units.mk0 a fun h ↦ ha (.inl h))⁻¹) y) (.inl rfl)
    simp only [rightStep, leftStep, ha, hb, h3, h4, dite_false, leftDiag_rightCoroot]

private theorem leftStep_rightStep_of_pos (hkl : k ⋖ l) (h : m ⋖ n) (a b : F) (y : MonomialLift ι F)
    (hm : y.perm m = k) (hn : y.perm n = l) :
    leftStep k l (a + rightCorrection k l m n b y) (rightStep m n b y) =
      rightStep m n (b + leftCorrection k l m n a y) (leftStep k l a y) := by
  obtain ⟨d, p, z⟩ := y
  replace hm : p m = k := hm
  replace hn : p n = l := hn
  have hs : titsSign (R := F) p k = titsSign p l := by
    subst hm hn; exact titsSign_apply_eq h p hkl
  rw [rightStep_of_lt b (by simpa [hm, hn] using hkl.lt),
    leftStep_of_lt a (by simpa [← hm, ← hn] using h.lt)]
  simp only [rightCorrection, leftCorrection, hm, hn, entry, hs, and_self, ite_true,
    Units.val_mul]
  generalize titsSign (R := F) p l = t
  have ht := t.ne_zero
  have hk := (d k).ne_zero
  have hl := (d l).ne_zero
  by_cases h0 : a + d k * t * b * (d l * t : F)⁻¹ = 0
  · have h0' : b + (d k * t : F)⁻¹ * a * (d l * t) = 0 := by
      field_simp at h0 ⊢
      linear_combination h0
    rw [h0, h0', leftStep_zero, rightStep_zero, leftReflection_rightReflection hkl h]
  · have h0' : b + (d k * t : F)⁻¹ * a * (d l * t) =
        ((Units.mk0 _ h0 * d l * (d k)⁻¹ : Fˣ) : F) := by
      simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [h0', rightStep_coe _ (by simp [leftReflection_perm, hm, hn, hkl.lt.le]),
      ← leftDiag_rightReflection_eq_rightCoroot_leftReflection h hkl hm hn,
      ← leftStep_coe _ (by simp [Equiv.Perm.mul_symm_apply, ← hm, ← hn, h.lt.le]),
      Units.val_mk0]

private theorem leftCorrection_of_neg (hkl : k ⋖ l) (h : m ⋖ n) (a : F) (y : MonomialLift ι F)
    (hm : y.perm m = l) (hn : y.perm n = k) :
    leftCorrection k l m n a y = -(y.diag k * a⁻¹ * (y.diag l : F)⁻¹) := by
  have hs : titsSign (R := F) y.perm k = -titsSign y.perm l := by
    subst hm hn; exact titsSign_apply_eq_neg h y.perm hkl
  simp only [leftCorrection, hm, hn, entry, hs, and_self, ite_true, Units.val_mul,
    hkl.lt.ne, hkl.lt.ne', ite_false, Units.val_neg]
  field_simp

private theorem rightCorrection_of_neg (hkl : k ⋖ l) (h : m ⋖ n) (b : F) (y : MonomialLift ι F)
    (hm : y.perm m = l) (hn : y.perm n = k) :
    rightCorrection k l m n b y = -(y.diag k * b⁻¹ * (y.diag l : F)⁻¹) := by
  have hs : titsSign (R := F) y.perm k = -titsSign y.perm l := by
    subst hm hn; exact titsSign_apply_eq_neg h y.perm hkl
  simp only [rightCorrection, hm, hn, entry, hs, and_self, ite_true, Units.val_mul,
    hkl.lt.ne, hkl.lt.ne', ite_false, Units.val_neg]
  field_simp

/-- The case of `leftStep_rightStep` in which both parameters are nonzero and both steps shorten the
permutation. If the corrected parameters vanish, both sides are reflections of diagonal multiples;
otherwise this is the generic rank-one identity. -/
private theorem leftStep_rightStep_coe_of_neg (hkl : k ⋖ l) (h : m ⋖ n) (a b : Fˣ)
    (d : ι → Fˣ) (p : Equiv.Perm ι) (z : SymbolGroup F) (hm : p m = l) (hn : p n = k) :
    leftStep k l (a + -(d k * (b : F)⁻¹ * (d l : F)⁻¹)) (rightCoroot m n (-b) ⟨d, p, z⟩) =
      rightStep m n (b + -(d k * (a : F)⁻¹ * (d l : F)⁻¹))
        (leftDiag (coroot k l a⁻¹) ⟨d, p, z⟩) := by
  have hpk : ¬p.symm k < p.symm l := by simp [← hm, ← hn, h.lt.le]
  have hpm : ¬p m < p n := by simp [hm, hn, hkl.lt.le]
  by_cases h0 : (a * b * d l : F) = d k
  · have hb' : -b = -(d k * (a * d l)⁻¹) := by
      ext; push_cast; field_simp; linear_combination -h0
    have h1 : (a + -(d k * (b : F)⁻¹ * (d l : F)⁻¹) : F) = 0 := by
      field_simp; linear_combination h0
    have h2 : (b + -(d k * (a : F)⁻¹ * (d l : F)⁻¹) : F) = 0 := by
      field_simp; linear_combination h0
    rw [h1, h2, leftStep_zero, rightStep_zero,
      rightReflection_leftDiag_eq_leftReflection_rightCoroot h hkl hm hn, hb']
  · have hq : (1 - d k * (a * b * d l : F)⁻¹ : F) ≠ 0 := by
      intro hq
      field_simp at hq
      exact h0 (by linear_combination hq)
    have h1 : (a + -(d k * (b : F)⁻¹ * (d l : F)⁻¹) : F) = (a * Units.mk0 _ hq : Fˣ) := by
      push_cast; rw [Units.val_mk0]; field_simp; ring
    have h2 : (b + -(d k * (a : F)⁻¹ * (d l : F)⁻¹) : F) = (b * Units.mk0 _ hq : Fˣ) := by
      push_cast; rw [Units.val_mk0]; field_simp; ring
    rw [h1, h2, leftStep_coe _ hpk, rightStep_coe _ hpm]
    refine (rightCoroot_leftDiag_eq_leftDiag_rightCoroot h hkl hm hn a b _
      (d k * (a * b * d l)⁻¹) ?_ ?_).symm
    · ext; push_cast; field_simp
    · push_cast; rw [Units.val_mk0]; ring

private theorem leftStep_rightStep_of_neg (hkl : k ⋖ l) (h : m ⋖ n) (a b : F)
    (y : MonomialLift ι F) (hm : y.perm m = l) (hn : y.perm n = k) :
    leftStep k l (a + rightCorrection k l m n b y) (rightStep m n b y) =
      rightStep m n (b + leftCorrection k l m n a y) (leftStep k l a y) := by
  rw [leftCorrection_of_neg hkl h a y hm hn, rightCorrection_of_neg hkl h b y hm hn]
  obtain ⟨d, p, z⟩ := y
  replace hm : p m = l := hm
  replace hn : p n = k := hn
  have hpk : ¬p.symm k < p.symm l := by simp [← hm, ← hn, h.lt.le]
  have hpm : ¬p m < p n := by simp [hm, hn, hkl.lt.le]
  have hpk' : (rightReflection m n ⟨d, p, z⟩).perm.symm k <
      (rightReflection m n ⟨d, p, z⟩).perm.symm l := by
    simp [rightReflection_perm, Equiv.Perm.mul_symm_apply, ← hm, ← hn, h.lt]
  have hpm' : (leftReflection k l ⟨d, p, z⟩).perm m < (leftReflection k l ⟨d, p, z⟩).perm n := by
    simp [leftReflection_perm, hm, hn, hkl.lt]
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp [leftReflection_rightReflection hkl h]
  · lift b to Fˣ using hb.isUnit
    rw [leftStep_zero, rightStep_coe b hpm, rightStep_of_lt _ hpm',
      ← leftDiag_rightCoroot_eq_rightReflection_leftReflection h hkl hm hn (-b),
      ← leftStep_coe _ hpk]
    congr 1
    simp
    ring
  · lift a to Fˣ using ha.isUnit
    rw [rightStep_zero, leftStep_coe a hpk, leftStep_of_lt _ hpk',
      leftReflection_rightReflection_eq_rightCoroot_leftDiag h hkl hm hn a,
      ← neg_neg (d k * (a * d l)⁻¹), ← rightStep_coe _ hpm]
    congr 1
    simp
    ring
  · lift a to Fˣ using ha.isUnit
    lift b to Fˣ using hb.isUnit
    rw [rightStep_coe b hpm, leftStep_coe a hpk]
    exact leftStep_rightStep_coe_of_neg hkl h a b d p z hm hn

/-- **Left and right steps commute**, once each parameter is corrected for the effect of the other
step: `rightCorrection` is the change that the right step makes to the parameter of the left step,
and `leftCorrection` is the change that the left step makes to the parameter of the right step. -/
theorem leftStep_rightStep (hkl : k ⋖ l) (h : m ⋖ n) (a b : F) (y : MonomialLift ι F) :
    leftStep k l (a + rightCorrection k l m n b y) (rightStep m n b y) =
      rightStep m n (b + leftCorrection k l m n a y) (leftStep k l a y) := by
  -- Only the generic case of `leftStep_rightStep_of_neg` applies the Steinberg relation directly.
  -- The other cases use its consequences `{a, b} = -{b, a}` and `{a, a} = {a, -1}`.
  by_cases h₁ : y.perm m = k ∧ y.perm n = l
  · exact leftStep_rightStep_of_pos hkl h a b y h₁.1 h₁.2
  by_cases h₂ : y.perm m = l ∧ y.perm n = k
  · exact leftStep_rightStep_of_neg hkl h a b y h₂.1 h₂.2
  simpa [rightCorrection, leftCorrection, h₁, h₂] using
    leftStep_rightStep_of_ne hkl h a b y h₁ h₂

/-- Left steps commute with right diagonal multiplications. -/
theorem leftStep_rightDiag (hkl : k ⋖ l) (a : F) (e : ι → Fˣ) (y : MonomialLift ι F) :
    leftStep k l a (rightDiag e y) = rightDiag e (leftStep k l a y) := by
  have hp : (rightDiag e y).perm = y.perm := rfl
  by_cases h : a = 0 ∨ y.perm.symm k < y.perm.symm l
  · simp only [leftStep, hp, h, dite_true, leftReflection_rightDiag hkl]
  · simp only [leftStep, hp, h, dite_false, leftDiag_rightDiag]

/-- Left diagonal multiplications commute with right steps. -/
theorem leftDiag_rightStep (m n : ι) (b : F) (e : ι → Fˣ) (y : MonomialLift ι F) :
    leftDiag e (rightStep m n b y) = rightStep m n b (leftDiag e y) := by
  have hp : (leftDiag e y).perm = y.perm := rfl
  by_cases h : b = 0 ∨ y.perm m < y.perm n
  · simp only [rightStep, hp, h, dite_true, leftDiag_rightReflection]
  · simp only [rightStep, hp, h, dite_false, leftDiag_rightCoroot]

/-- Left steps commute with translations. -/
theorem leftStep_shift (a : F) (c : SymbolGroup F) (y : MonomialLift ι F) :
    leftStep k l a (shift c y) = shift c (leftStep k l a y) := by
  have hp : (shift c y).perm = y.perm := rfl
  by_cases h : a = 0 ∨ y.perm.symm k < y.perm.symm l
  · simp only [leftStep, hp, h, dite_true, leftReflection_shift]
  · simp only [leftStep, hp, h, dite_false, leftDiag_shift]

/-- Right steps commute with translations. -/
theorem rightStep_shift (m n : ι) (b : F) (c : SymbolGroup F) (y : MonomialLift ι F) :
    rightStep m n b (shift c y) = shift c (rightStep m n b y) := by
  have hp : (shift c y).perm = y.perm := rfl
  by_cases h : b = 0 ∨ y.perm m < y.perm n
  · simp only [rightStep, hp, h, dite_true, rightReflection_shift]
  · simp only [rightStep, hp, h, dite_false, rightCoroot_shift]

end Commute

end Field

/-! ### Entries of the underlying monomial matrix -/

section Entry

/-- Left multiplication by a diagonal matrix multiplies the entries by row. -/
theorem entry_leftDiag (e : ι → Rˣ) (y : MonomialLift ι R) :
    (leftDiag e y).entry = e * y.entry := by
  funext i; simp [entry, leftDiag, mul_assoc]

/-- Right multiplication by a diagonal matrix multiplies the entries by column. -/
theorem entry_rightDiag (e : ι → Rˣ) (y : MonomialLift ι R) :
    (rightDiag e y).entry = y.entry * (e ∘ y.perm.symm) := by
  funext i; simp [entry, rightDiag, mul_right_comm]

/-- Translation does not change the entries. -/
@[simp]
theorem entry_shift (c : SymbolGroup R) (y : MonomialLift ι R) :
    (shift c y).entry = y.entry := (rfl)

variable {k l m n : ι}

/-- The entries after a left reflection. -/
theorem entry_leftReflection (hkl : k ⋖ l) (y : MonomialLift ι R) :
    (leftReflection k l y).entry = Pi.mulSingle k (-1) * y.entry ∘ Equiv.swap k l := by
  funext i
  have h := titsSign_swap_mul (R := R) hkl y.perm (Equiv.swap k l i)
  rw [Equiv.swap_apply_self] at h
  have hl : Equiv.swap k l i = l ↔ i = k := by simp [Equiv.swap_apply_eq_iff]
  have hk : Equiv.swap k l i = k ↔ i = l := by simp [Equiv.swap_apply_eq_iff]
  rcases eq_or_ne i k with rfl | hi
  · rw [Equiv.swap_apply_left] at h
    by_cases hy : y.perm.symm i < y.perm.symm l <;>
      simp [entry, leftReflection, h, hy, hkl.lt.ne', coroot_apply_left hkl.lt.ne]
  · by_cases hy : y.perm.symm k < y.perm.symm l
    · simp [entry, leftReflection, h, hy, hl, hi]
    · rcases eq_or_ne i l with rfl | hi'
      · simp [entry, leftReflection, h, hy, hi, coroot_apply_right hkl.lt.ne]
      · simp [entry, leftReflection, h, hy, hi, hi', hk, coroot_apply_of_ne hi hi']

/-- The entries after a right reflection. -/
theorem entry_rightReflection (h : m ⋖ n) (y : MonomialLift ι R) :
    (rightReflection m n y).entry = y.entry * Pi.mulSingle (y.perm n) (-1) := by
  funext i
  have hne := y.perm.injective.ne h.lt.ne
  by_cases hy : y.perm n < y.perm m
  · have ht := titsSign_mul_swap (R := R) h (y.perm * Equiv.swap m n) (by simpa using hy) i
    simp only [mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left] at ht
    rcases eq_or_ne i (y.perm n) with rfl | hi <;> simp_all [entry, rightReflection, rightSwap]
  · have ht := titsSign_mul_swap (R := R) h y.perm (lt_of_le_of_ne (not_lt.1 hy) hne) i
    rcases eq_or_ne i (y.perm n) with rfl | hi
    · simp [entry, rightReflection, rightSwap, rightCoroot, rightDiag, shift, hy, ht, hne.symm,
        Equiv.Perm.mul_symm_apply, coroot_apply_left h.lt.ne]
    · rcases eq_or_ne i (y.perm m) with rfl | hi'
      · simp [entry, rightReflection, rightSwap, rightCoroot, rightDiag, shift, hy, ht, hne,
          Equiv.Perm.mul_symm_apply, coroot_apply_right h.lt.ne]
      · have h1 : (y.perm * Equiv.swap m n).symm i ≠ m := by
          rwa [ne_eq, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have h2 : (y.perm * Equiv.swap m n).symm i ≠ n := by
          rwa [ne_eq, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        simp [entry, rightReflection, rightSwap, rightCoroot, rightDiag, shift, hy, ht, hi, hi',
          coroot_apply_of_ne h1 h2]

/-- Every pair of nonzero entries and a permutation comes from a lift. -/
theorem exists_entry_eq_and_perm_eq (e : ι → Rˣ) (p : Equiv.Perm ι) :
    ∃ y : MonomialLift ι R, y.entry = e ∧ y.perm = p :=
  ⟨⟨fun i ↦ e i * (titsSign p i)⁻¹, p, 0⟩, funext fun i ↦ by simp [entry], rfl⟩

/-- Two lifts with the same entries and permutation differ by a translation. -/
theorem exists_shift_eq {y y' : MonomialLift ι R} (h : y.entry = y'.entry)
    (hp : y.perm = y'.perm) : ∃ c, shift c y = y' := by
  refine ⟨y'.val - y.val, ?_⟩
  ext1
  · funext i
    have := congrFun h i
    simpa [entry, hp, shift] using this
  · exact hp
  · simp [shift]

end Entry

end MonomialLift

end TauCeti.Matsumoto
