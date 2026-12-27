/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Examples.LinearAlgebra.Matrix.Irreducible.CycleLengths
public import TauCeti.Examples.LinearAlgebra.Matrix.Irreducible.Period
public import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Irreducible.PositiveEntries
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Cyclic classes of small matrices

Examples for the cyclic labellings of `Matrix.exists_cyclicClasses`: maps `c` from the indices to
`ZMod m` with `c k = c j + 1` whenever `0 < A j k`.

* The directed `m`-cycle `0 → 1 → ⋯ → m - 1 → 0` has period `m`, the largest possible value, and its
  cyclic labellings by `ZMod m` are the maps `j ↦ j + a`. Its `m`-th power is the identity matrix.
* The 4-cycle `0 → 1 → 2 → 3 → 0` with the extra arrow `0 → 3` has period `2`. Its cyclic
  labellings by `ZMod 2` are `(0, 1, 0, 1)` and `(1, 0, 1, 0)`, and it has a cyclic labelling by
  `ZMod m` only for `m = 1` and `m = 2`, by `Matrix.dvd_period_iff_exists_forall_eq_add_one`;
  not for `m = 4`, although it contains a cycle of length `4`. Its square vanishes between the
  classes `{0, 2}` and `{1, 3}` and is primitive on each of them (`Matrix.pow_period_block`).
* The primitive matrix `[[1, 1], [1, 0]]`, of period `1`, has no cyclic labelling by `ZMod 2`.
* Two disjoint 2-cycles `0 ⇄ 1` and `2 ⇄ 3` give a matrix of period `2` at every index with the
  cyclic labellings `(0, 1, 0, 1)` and `(0, 1, 1, 0)`, which do not differ by a constant: the
  uniqueness in `Matrix.exists_cyclicClasses` needs irreducibility.
* At the second index of `[[1, 0], [0, 0]]` the period is `0`, which `2` divides, but the loop at
  the first index rules out every cyclic labelling by `ZMod 2`: the characterization of the divisors
  of the period needs irreducibility too.
-/

public section

namespace TauCeti.CyclicClassesExamples

open Matrix

/-! ### The directed cycle -/

/-- The matrix of the directed cycle `0 → 1 → ⋯ → m - 1 → 0` on `Fin m`: the permutation matrix
of the rotation `finRotate m`. -/
def cycleMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Equiv.Perm.permMatrix ℝ (finRotate m)

variable {m : ℕ} [NeZero m]

/-- The entry of the directed `m`-cycle from `i` to `j` is `1` if `j = i + 1` and `0` otherwise. -/
@[simp]
theorem cycleMatrix_apply (i j : Fin m) : cycleMatrix m i j = if j = i + 1 then 1 else 0 := by
  simp [cycleMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, finRotate_apply, eq_comm]

/-- The matrix of the directed cycle is irreducible. -/
theorem isIrreducible_cycleMatrix : (cycleMatrix m).IsIrreducible :=
  isIrreducible_of_forall_pos_add_one (fun i j ↦ by simp only [cycleMatrix_apply]; positivity)
    fun i ↦ by simp

omit [NeZero m] in
/-- Reading an index of the directed `m`-cycle in `ZMod m` gives a cyclic labelling. -/
theorem natCast_val_eq_add_one_of_cycleMatrix_pos {j k : Fin m} (h : 0 < cycleMatrix m j k) :
    ((k : ℕ) : ZMod m) = (j : ℕ) + 1 := by
  have := j.neZero
  obtain rfl : k = j + 1 := by
    by_contra hk
    simp [hk] at h
  simp [Fin.val_add, ZMod.natCast_mod]

omit [NeZero m] in
/-- Every index of the directed `m`-cycle has period `m`, the number of indices. -/
theorem period_cycleMatrix (i : Fin m) : (cycleMatrix m).period i = m := by
  have := i.neZero
  have h := period_mem_Icc isIrreducible_cycleMatrix i
  rw [Fintype.card_fin] at h
  exact le_antisymm h.2 (Nat.le_of_dvd h.1 (dvd_period_of_forall_eq_add_one
    isIrreducible_cycleMatrix.nonneg (fun _ _ ↦ natCast_val_eq_add_one_of_cycleMatrix_pos) i))

/-- The cyclic labellings of the directed `m`-cycle by `ZMod m` are the maps `j ↦ j + a`. -/
theorem forall_eq_add_one_cycleMatrix_iff {c : Fin m → ZMod m} :
    (∀ j k, 0 < cycleMatrix m j k → c k = c j + 1) ↔ ∃ a, ∀ j, c j = (j : ℕ) + a := by
  constructor
  · intro hc
    have h := exists_cyclicClasses isIrreducible_cycleMatrix (0 : Fin m)
    rw [period_cycleMatrix] at h
    obtain ⟨c₀, -, -, huniq⟩ := h
    obtain ⟨a, ha⟩ := huniq c hc
    obtain ⟨b, hb⟩ := huniq _ fun _ _ ↦ natCast_val_eq_add_one_of_cycleMatrix_pos
    exact ⟨a - b, fun j ↦ by linear_combination ha j - hb j⟩
  · rintro ⟨a, ha⟩ j k h
    rw [ha, ha, natCast_val_eq_add_one_of_cycleMatrix_pos h]
    ring

omit [NeZero m] in
/-- The `k`-th power of the directed `m`-cycle is the permutation matrix of the `k`-th power of
the rotation `finRotate m`, since `Matrix.permMatrixHom` is a monoid hom. -/
theorem cycleMatrix_pow (k : ℕ) : cycleMatrix m ^ k = (finRotate m ^ k).permMatrix ℝ := by
  have h (σ : Equiv.Perm (Fin m)) : σ.permMatrix ℝ = permMatrixHom (R := ℝ) σ⁻¹ := by simp
  rw [cycleMatrix, h, h, ← map_pow, inv_pow]

open Fin.CommRing in
/-- The `k`-th power of the directed `m`-cycle moves each index `k` steps forward. -/
theorem cycleMatrix_pow_apply (k : ℕ) (i j : Fin m) :
    (cycleMatrix m ^ k) i j = if j = i + k then 1 else 0 := by
  simp [cycleMatrix_pow, PEquiv.toMatrix_apply, Fin.ext_iff, Fin.coe_finRotate_pow, Fin.val_add,
    eq_comm]

omit [NeZero m] in
/-- The `m`-th power of the directed `m`-cycle is the identity matrix. -/
theorem cycleMatrix_pow_self : cycleMatrix m ^ m = 1 := by
  rw [cycleMatrix_pow, Fin.finRotate_pow_self, permMatrix_one]

/-! ### The 4-cycle with a chord -/

/-- The 4-cycle `0 → 1 → 2 → 3 → 0` with the extra arrow `0 → 3`. -/
def chordedCycle : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]

/-- The entries of the 4-cycle with the arrow `0 → 3`. -/
theorem chordedCycle_eq : chordedCycle = !![0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0] :=
  (rfl)

/-- The 4-cycle with the arrow `0 → 3` is irreducible. -/
theorem isIrreducible_chordedCycle : chordedCycle.IsIrreducible :=
  isIrreducible_of_forall_pos_add_one
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [chordedCycle])
    fun i ↦ by fin_cases i <;> simp [chordedCycle]

/-- The 4-cycle with the arrow `0 → 3` has period two. -/
theorem period_chordedCycle : chordedCycle.period 0 = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 2) ?_)
    (dvd_period_of_forall_eq_add_one isIrreducible_chordedCycle.nonneg (c := ![0, 1, 0, 1])
      (fun j k ↦ ?_) 0)
  · simp [chordedCycle, sq, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [chordedCycle]

/-- The labelling `(0, 1, 0, 1)` of the 4-cycle with the arrow `0 → 3` by `ZMod 2`. -/
theorem forall_eq_add_one_chordedCycle :
    ∀ j k, 0 < chordedCycle j k → (![0, 1, 0, 1] : Fin 4 → ZMod 2) k = ![0, 1, 0, 1] j + 1 := by
  intro j k
  fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [chordedCycle]

/-- The cyclic labellings by `ZMod 2` of the 4-cycle with the arrow `0 → 3` are `(0, 1, 0, 1)` and
`(1, 0, 1, 0)`. -/
theorem forall_eq_add_one_chordedCycle_iff {c : Fin 4 → ZMod 2} :
    (∀ j k, 0 < chordedCycle j k → c k = c j + 1) ↔ c = ![0, 1, 0, 1] ∨ c = ![1, 0, 1, 0] := by
  constructor
  · intro hc
    have h₁ := hc 0 1 (by simp [chordedCycle])
    have h₂ := hc 1 2 (by simp [chordedCycle])
    have h₃ := hc 2 3 (by simp [chordedCycle])
    -- There are only sixteen maps `Fin 4 → ZMod 2`; the arrows `0 → 1 → 2 → 3` leave two.
    have key : ∀ c : Fin 4 → ZMod 2, c 1 = c 0 + 1 → c 2 = c 1 + 1 → c 3 = c 2 + 1 →
        c = ![0, 1, 0, 1] ∨ c = ![1, 0, 1, 0] := by
      decide
    exact key c h₁ h₂ h₃
  · rintro (rfl | rfl) j k
    · exact forall_eq_add_one_chordedCycle j k
    · fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [chordedCycle]

/-- The 4-cycle with the arrow `0 → 3` has a cyclic labelling by `ZMod m` exactly for `m = 1` and
`m = 2`, the divisors of its period, although `4` is the length of one of its cycles. -/
theorem exists_forall_eq_add_one_chordedCycle_iff (m : ℕ) :
    (∃ c : Fin 4 → ZMod m, ∀ j k, 0 < chordedCycle j k → c k = c j + 1) ↔ m = 1 ∨ m = 2 := by
  rw [← dvd_period_iff_exists_forall_eq_add_one isIrreducible_chordedCycle 0, period_chordedCycle,
    Nat.dvd_prime Nat.prime_two]

/-- The square of the 4-cycle with the arrow `0 → 3`. -/
theorem chordedCycle_sq :
    chordedCycle ^ 2 = !![1, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chordedCycle, sq, Matrix.mul_apply, Fin.sum_univ_four]

/-- The square of the 4-cycle with the arrow `0 → 3` vanishes between the classes `{0, 2}` and
`{1, 3}` of the labelling `(0, 1, 0, 1)`, and is primitive on each of them. -/
theorem chordedCycle_sq_block :
    (∀ j k, (![0, 1, 0, 1] : Fin 4 → ZMod 2) j ≠ ![0, 1, 0, 1] k → (chordedCycle ^ 2) j k = 0) ∧
      ∀ a : ZMod 2, ((chordedCycle ^ 2).submatrix
        (Subtype.val : {j // (![0, 1, 0, 1] : Fin 4 → ZMod 2) j = a} → Fin 4)
        Subtype.val).IsPrimitive := by
  have h := pow_period_block isIrreducible_chordedCycle 0
  rw [period_chordedCycle] at h
  exact h _ forall_eq_add_one_chordedCycle

/-! ### A primitive matrix -/

open PeriodExamples in
/-- The primitive matrix `[[1, 1], [1, 0]]` has no cyclic labelling by `ZMod 2`. -/
theorem not_exists_forall_eq_add_one_fib :
    ¬∃ c : Fin 2 → ZMod 2, ∀ j k, 0 < fib j k → c k = c j + 1 := by
  rw [← dvd_period_iff_exists_forall_eq_add_one isPrimitive_fib.isIrreducible 0,
    period_fib_zero]
  decide

/-! ### Two disjoint 2-cycles -/

/-- The matrix of the two disjoint 2-cycles `0 ⇄ 1` and `2 ⇄ 3`. -/
def twoSwaps : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- The labelling `(0, 1, 0, 1)` of the two disjoint 2-cycles by `ZMod 2`. -/
theorem forall_eq_add_one_twoSwaps :
    ∀ j k, 0 < twoSwaps j k → (![0, 1, 0, 1] : Fin 4 → ZMod 2) k = ![0, 1, 0, 1] j + 1 := by
  intro j k
  fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [twoSwaps]

/-- The labelling `(0, 1, 1, 0)` of the two disjoint 2-cycles by `ZMod 2`. -/
theorem forall_eq_add_one_twoSwaps' :
    ∀ j k, 0 < twoSwaps j k → (![0, 1, 1, 0] : Fin 4 → ZMod 2) k = ![0, 1, 1, 0] j + 1 := by
  intro j k
  fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [twoSwaps]

/-- Every index of the two disjoint 2-cycles has period two. -/
theorem period_twoSwaps (i : Fin 4) : twoSwaps.period i = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 2) ?_)
    (dvd_period_of_forall_eq_add_one (fun j k ↦ ?_) forall_eq_add_one_twoSwaps i)
  · fin_cases i <;> simp [twoSwaps, sq, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases j <;> fin_cases k <;> simp [twoSwaps]

/-- The two disjoint 2-cycles do not form an irreducible matrix, since their cyclic labellings
`(0, 1, 0, 1)` and `(0, 1, 1, 0)` by `ZMod 2` do not differ by a constant. -/
theorem not_isIrreducible_twoSwaps : ¬twoSwaps.IsIrreducible := fun hA ↦ by
  have h := exists_cyclicClasses hA 0
  rw [period_twoSwaps] at h
  obtain ⟨c, -, -, huniq⟩ := h
  obtain ⟨a, ha⟩ := huniq _ forall_eq_add_one_twoSwaps
  obtain ⟨b, hb⟩ := huniq _ forall_eq_add_one_twoSwaps'
  have hne : ¬∃ a : ZMod 2, ∀ j, (![0, 1, 1, 0] : Fin 4 → ZMod 2) j = ![0, 1, 0, 1] j + a := by
    decide
  exact hne ⟨b - a, fun j ↦ by linear_combination hb j - ha j⟩

/-! ### A loop and an index without closed walks -/

open CycleLengthsExamples

/-- The second index of `[[1, 0], [0, 0]]` has period `0`, which `2` divides, but the loop at the
first index rules out every cyclic labelling by `ZMod 2`. -/
theorem dvd_period_loopOnly_and_not_exists_forall_eq_add_one :
    2 ∣ loopOnly.period 1 ∧ ¬∃ c : Fin 2 → ZMod 2, ∀ j k, 0 < loopOnly j k → c k = c j + 1 := by
  refine ⟨period_loopOnly_one ▸ dvd_zero 2, fun ⟨c, hc⟩ ↦ ?_⟩
  have h := hc 0 0 (by simp [loopOnly_eq])
  exact one_ne_zero (left_eq_add.mp h)

end TauCeti.CyclicClassesExamples
