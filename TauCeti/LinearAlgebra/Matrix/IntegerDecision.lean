/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.LinearAlgebra.Matrix.IntegerCertificate
/-!
# Computed original row obstructions and total integer decisions

Supplied finite integer data are checked exactly. No normal-form existence or
algorithm is assumed. Includes signed, zero, rectangular and empty cases.
Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
@[expose] public section
open Function
namespace TauCeti.IntegerFibre

/-- Computable data: an actual original row index, integer modulus and finite integer linear
functional. -/
structure ComputedIntegerObstructionRow (m : ℕ) where
  /-- The original row index actually returned by finite search. -/
  index : Fin m
  /-- The supplied signed diagonal modulus, or zero for a remaining row. -/
  modulus : ℤ
  /-- The exact original integer row linear functional. -/
  row : Fin m → ℤ

/-- Common rows retain the signed diagonal; all remaining rows have modulus zero. -/
@[noinline, nospecialize]
def RawIntegerCertificate.obstructionModulus {m n : ℕ} (r : RawIntegerCertificate m n)
    (i : Fin m) : ℤ := if i.val < n then r.diagonal i else 0

/-- Every returned functional is precisely the ORIGINAL ith row of U. -/
@[noinline, nospecialize]
def RawIntegerCertificate.obstructionRowData {m n : ℕ} (r : RawIntegerCertificate m n)
    (i : Fin m) : ComputedIntegerObstructionRow m := ⟨i, r.obstructionModulus i, r.U i⟩

/-- Boolean failure of the exact signed/zero modulus divisibility check on one original row. -/
@[noinline, nospecialize]
def RawIntegerCertificate.failedObstructionRow {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) (i : Fin m) : Bool :=
  !decide (r.obstructionModulus i ∣ r.U.mulVec t i)

/-- Direct finite row search, in List.finRange order; no existentially selected index. -/
@[noinline, nospecialize]
def RawIntegerCertificate.findObstructionRow {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) : Option (Fin m) :=
  (List.finRange m).find? (r.failedObstructionRow t)

/-- An invalid raw certificate is rejected, otherwise the finite search returns its actual
row/modulus data. -/
@[noinline, nospecialize]
def RawIntegerCertificate.computedIntegerObstruction {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) : Option (ComputedIntegerObstructionRow m) :=
  if r.check M then (r.findObstructionRow t).map r.obstructionRowData else none

/-- A common row uses its exact supplied signed diagonal, including zero. -/
theorem RawIntegerCertificate.obstructionModulus_common {m n : ℕ} (r : RawIntegerCertificate m n)
    (i : Fin m) (hi : i.val < n) : r.obstructionModulus i = r.diagonal i := by
  simp [obstructionModulus, hi]

/-- A remaining row uses modulus zero, so its failed check is a nonzero transformed target row. -/
theorem RawIntegerCertificate.obstructionModulus_remaining {m n : ℕ} (r : RawIntegerCertificate m n)
    (i : Fin m) (hi : ¬i.val < n) : r.obstructionModulus i = 0 := by
  simp [obstructionModulus, hi]

/-- None from the exhaustive finite search is precisely successful original target checking. -/
theorem RawIntegerCertificate.findObstructionRow_none_iff {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) : r.findObstructionRow t = none ↔ r.checkTarget t = true := by
  simp [findObstructionRow, List.find?_eq_none, failedObstructionRow, obstructionModulus,
    RawIntegerCertificate.checkTarget, Matrix.mulVec, dotProduct]

/-- The actually found original row fails its exact modulus/target pairing. -/
theorem RawIntegerCertificate.findObstructionRow_some_bad {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) (i : Fin m) (hf : r.findObstructionRow t = some i) :
    ¬r.obstructionModulus i ∣ r.U.mulVec t i := by
  have hb := List.find?_some hf
  simpa [failedObstructionRow] using hb

/-- Failed target checking forces the actual finite computation to return some row. -/
theorem RawIntegerCertificate.findObstructionRow_complete {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) (ht : r.checkTarget t = false) :
    ∃ i : Fin m, r.findObstructionRow t = some i := by
  cases hf : r.findObstructionRow t with
  | none =>
    have he := (r.findObstructionRow_none_iff t).mp hf
    simp [ht] at he
  | some i => exact ⟨i, rfl⟩

/-- Raw invalidity gives none only as rejection, without any integer infeasibility conclusion. -/
theorem RawIntegerCertificate.computedIntegerObstruction_rejected {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : r.check M = false) (t : Fin m → ℤ) : r.computedIntegerObstruction M t = none := by
  simp [computedIntegerObstruction, hr]

/-- Some retains raw validity and EXACT data from the actually searched original row. -/
theorem RawIntegerCertificate.computedIntegerObstruction_some_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (w : ComputedIntegerObstructionRow m) :
    r.computedIntegerObstruction M t = some w ↔
      r.check M = true ∧ ∃ i, r.findObstructionRow t = some i ∧ r.obstructionRowData i = w := by
  cases hv : r.check M <;> simp [computedIntegerObstruction, hv, Option.map_eq_some_iff]

/-- Every returned row/modulus directly satisfies the ORIGINAL matrix column checks and failed
target check. -/
theorem RawIntegerCertificate.computedIntegerObstruction_some_sound {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (w : ComputedIntegerObstructionRow m) (hw : r.computedIntegerObstruction M t = some w) :
    (∀ j : Fin n, w.modulus ∣ ∑ k : Fin m, w.row k * M k j) ∧
      ¬w.modulus ∣ ∑ k : Fin m, w.row k * t k := by
  obtain ⟨hv, i, hf, rfl⟩ := (r.computedIntegerObstruction_some_iff M t w).mp hw
  constructor
  · intro j
    exact diagonalCongruence_column_dvd (r.toChange M hv) (r.toDiagonal M hv) i j
  · simpa only [obstructionRowData, Matrix.mulVec, dotProduct] using
      r.findObstructionRow_some_bad t i hf

/-- The returned index is the exact failed original row, useful for actual row reindexing. -/
theorem RawIntegerCertificate.computedIntegerObstruction_some_index_bad {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (w : ComputedIntegerObstructionRow m) (hw : r.computedIntegerObstruction M t = some w) :
    ¬r.obstructionModulus w.index ∣ ∑ k : Fin m, r.U w.index k * t k := by
  obtain ⟨_, i, hf, rfl⟩ := (r.computedIntegerObstruction_some_iff M t w).mp hw
  simpa only [obstructionRowData, Matrix.mulVec, dotProduct] using r.findObstructionRow_some_bad
    t i hf

/-- Valid raw data and failed target checking produce an actual computed obstruction, not chosen row
data. -/
theorem RawIntegerCertificate.computedIntegerObstruction_complete {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (ht : r.checkTarget t = false) :
    ∃ w : ComputedIntegerObstructionRow m, r.computedIntegerObstruction M t = some w := by
  obtain ⟨i, hf⟩ := r.findObstructionRow_complete t ht
  exact ⟨r.obstructionRowData i, by simp [computedIntegerObstruction, hv, hf]⟩

/-- Under raw validity, none is precisely integer feasibility, using the accepted target reflection.
-/
theorem RawIntegerCertificate.computedIntegerObstruction_none_iff_feasible {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) : r.computedIntegerObstruction M t = none ↔ ∃ a : Fin n → ℤ, M.mulVec a = t
      := by
  simpa only [computedIntegerObstruction, hv, Bool.true_eq, ite_true, Option.map_eq_none_iff] using
    (r.findObstructionRow_none_iff t).trans (r.checkTarget_feasible_iff M hv t)

/-- None separates invalid rejection from VALID feasibility; invalid certificates imply no family
conclusion. -/
theorem RawIntegerCertificate.computedIntegerObstruction_none_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) :
    r.computedIntegerObstruction M t = none ↔
      r.check M = false ∨ (r.check M = true ∧ ∃ a : Fin n → ℤ, M.mulVec a = t) := by
  cases hv : r.check M
  · simp [computedIntegerObstruction, hv]
  · simpa [hv] using r.computedIntegerObstruction_none_iff_feasible M hv t

/-- The computed row/modulus is the accepted root-standard exact ORIGINAL matrix obstruction. -/
def RawIntegerCertificate.computedIntegerObstructionToRoot {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (w : ComputedIntegerObstructionRow m) (hw : r.computedIntegerObstruction M t = some w) :
    IntegralCongruenceObstruction M t where
  modulus := w.modulus
  row := w.row
  column_dvd := (r.computedIntegerObstruction_some_sound M t w hw).1
  target_not_dvd := (r.computedIntegerObstruction_some_sound M t w hw).2

/-- Some excludes every integer solution by accepted root soundness, preserving arbitrary
signed/zero moduli. -/
theorem RawIntegerCertificate.computedIntegerObstruction_some_infeasible {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (w : ComputedIntegerObstructionRow m) (hw : r.computedIntegerObstruction M t = some w) :
    ¬∃ a : Fin n → ℤ, M.mulVec a = t :=
  (r.computedIntegerObstructionToRoot M t w hw).no_integer_solution

/-- A failed target has an original row/modulus obstruction, and every such obstruction excludes
solutions. -/
theorem RawIntegerCertificate.checkTarget_root_obstruction_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) :
    r.checkTarget t = false ↔ Nonempty (IntegralCongruenceObstruction M t) := by
  constructor
  · intro ht
    obtain ⟨w, hw⟩ := r.computedIntegerObstruction_complete M hv t ht
    exact ⟨r.computedIntegerObstructionToRoot M t w hw⟩
  · rintro ⟨w⟩
    exact (r.checkTarget_infeasible_iff M hv t).mpr w.no_integer_solution

/-- The finite search result has an actual index when the target check fails. -/
@[noinline, nospecialize]
def RawIntegerCertificate.certifiedObstructionIndex {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) (ht : r.checkTarget t ≠ true) : Fin m :=
  (r.findObstructionRow t).get (Option.isSome_iff_ne_none.mpr
    (fun hn ↦ ht ((r.findObstructionRow_none_iff t).mp hn)))

/-- The extracted index belongs to the actual computed Option, not an arbitrary existential witness.
-/
theorem RawIntegerCertificate.certifiedObstructionIndex_spec {m n : ℕ}
    (r : RawIntegerCertificate m n) (t : Fin m → ℤ) (ht : r.checkTarget t ≠ true) :
    r.findObstructionRow t = some (r.certifiedObstructionIndex t ht) :=
  (Option.some_get _).symm

/-- Ordinary computable total Sum: direct integer solution OR actually searched original
row/modulus. -/
@[noinline, nospecialize]
def RawIntegerCertificate.certifiedIntegerDecision {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) : (Fin n → ℤ) ⊕ ComputedIntegerObstructionRow m :=
  if ht : r.checkTarget t = true then Sum.inl (r.integerSolutionVector t)
  else Sum.inr (r.obstructionRowData (r.certifiedObstructionIndex t ht))

/-- Raw invalidity is rejected separately from the ordinary total decision on valid inputs. -/
@[noinline, nospecialize]
def RawIntegerCertificate.checkedIntegerDecision {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) :
    Option ((Fin n → ℤ) ⊕ ComputedIntegerObstructionRow m) :=
  if r.check M then some (r.certifiedIntegerDecision t) else none

/-- A left output is EXACTLY the accepted direct quotient/V vector with a successful target check.
-/
theorem RawIntegerCertificate.certifiedIntegerDecision_inl_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (t : Fin m → ℤ) (a : Fin n → ℤ) :
    r.certifiedIntegerDecision t = Sum.inl a ↔
      r.checkTarget t = true ∧ a = r.integerSolutionVector t := by
  by_cases ht : r.checkTarget t = true <;> simp [certifiedIntegerDecision, ht, eq_comm]

/-- The right output is the same obstruction returned by the accepted finite Option search. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_inr_toOption {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (w : ComputedIntegerObstructionRow m)
    (hw : r.certifiedIntegerDecision t = Sum.inr w) : r.computedIntegerObstruction M t = some w
      := by
  by_cases ht : r.checkTarget t = true
  · simp [certifiedIntegerDecision, ht] at hw
  · have he : r.obstructionRowData (r.certifiedObstructionIndex t ht) = w :=
      Sum.inr.inj (by simpa only [certifiedIntegerDecision, dite_eq_right ht] using hw)
    simp only [computedIntegerObstruction, hv, ite_true,
      r.certifiedObstructionIndex_spec t ht, Option.map_some]
    exact congrArg some he

/-- Left branch holds exactly for successful target checking, independent of raw validity. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_left_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (t : Fin m → ℤ) :
    (∃ a : Fin n → ℤ, r.certifiedIntegerDecision t = Sum.inl a) ↔ r.checkTarget t = true := by
  simp only [r.certifiedIntegerDecision_inl_iff, exists_and_left, exists_eq, and_true]

/-- Right branch holds exactly for failed target checking; its row is obtained by computation. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_right_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (t : Fin m → ℤ) :
    (∃ w : ComputedIntegerObstructionRow m, r.certifiedIntegerDecision t = Sum.inr w) ↔
      r.checkTarget t = false := by
  cases ht : r.checkTarget t <;> simp [certifiedIntegerDecision, ht]

/-- The total Sum Boolean branch tag is the original accepted target checker. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_isLeft {m n : ℕ}
    (r : RawIntegerCertificate m n) (t : Fin m → ℤ) :
    (r.certifiedIntegerDecision t).isLeft = r.checkTarget t := by
  cases ht : r.checkTarget t <;> simp [certifiedIntegerDecision, ht]

/-- Raw-valid left output solves the ORIGINAL matrix with the actual computed integer vector. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_inl_sound {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (a : Fin n → ℤ) (ha : r.certifiedIntegerDecision t = Sum.inl a) :
    M.mulVec a = t := by
  obtain ⟨ht, rfl⟩ := (r.certifiedIntegerDecision_inl_iff t a).mp ha
  exact r.integerSolutionVector_sound M hv t ht

/-- Raw-valid right output has every ORIGINAL column divisible and the target not divisible. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_inr_sound {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (w : ComputedIntegerObstructionRow m)
    (hw : r.certifiedIntegerDecision t = Sum.inr w) :
    (∀ j, w.modulus ∣ ∑ k : Fin m, w.row k * M k j) ∧
      ¬w.modulus ∣ ∑ k : Fin m, w.row k * t k :=
  r.computedIntegerObstruction_some_sound M t w (r.certifiedIntegerDecision_inr_toOption M hv t
    w hw)

/-- Left is equivalent to ORIGINAL integer feasibility, consuming the accepted reflection theorem.
-/
theorem RawIntegerCertificate.certifiedIntegerDecision_left_iff_feasible {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) :
    (∃ a : Fin n → ℤ, r.certifiedIntegerDecision t = Sum.inl a) ↔ ∃ a : Fin n → ℤ, M.mulVec a = t :=
  (r.certifiedIntegerDecision_left_iff t).trans (r.checkTarget_feasible_iff M hv t)

/-- Right is equivalent to ORIGINAL integer infeasibility, consuming the accepted reflection
theorem. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_right_iff_infeasible {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) :
    (∃ w : ComputedIntegerObstructionRow m, r.certifiedIntegerDecision t = Sum.inr w) ↔
      ¬∃ a : Fin n → ℤ, M.mulVec a = t :=
  (r.certifiedIntegerDecision_right_iff t).trans (r.checkTarget_infeasible_iff M hv t)

/-- The ordinary Sum branches are exclusive and exhaustive, with no choice of vector or row. -/
theorem RawIntegerCertificate.certifiedIntegerDecision_exclusive_exhaustive {m n : ℕ}
    (r : RawIntegerCertificate m n) (t : Fin m → ℤ) :
    ((∃ a, r.certifiedIntegerDecision t = Sum.inl a) ∨
      (∃ w, r.certifiedIntegerDecision t = Sum.inr w)) ∧
    ¬((∃ a, r.certifiedIntegerDecision t = Sum.inl a) ∧
      (∃ w, r.certifiedIntegerDecision t = Sum.inr w)) := by
  cases hd : r.certifiedIntegerDecision t <;> simp

/-- Invalid raw input is rejected only; it never asserts infeasibility of the matrix or actual
family. -/
theorem RawIntegerCertificate.checkedIntegerDecision_none_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) :
    r.checkedIntegerDecision M t = none ↔ r.check M = false := by
  cases hv : r.check M <;> simp [checkedIntegerDecision, hv]

/-- Valid raw input returns the ordinary total Sum without any missing-result branch. -/
theorem RawIntegerCertificate.checkedIntegerDecision_success {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) : r.checkedIntegerDecision M t = some (r.certifiedIntegerDecision t) := by
  simp [checkedIntegerDecision, hv]

end TauCeti.IntegerFibre
