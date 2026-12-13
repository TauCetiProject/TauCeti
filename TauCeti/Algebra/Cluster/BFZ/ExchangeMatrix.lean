/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.Cluster.BFZ.Successor

/-!
# The extended exchange matrix of a BFZ double word

The rows are the word vertices and the columns are the exchangeable vertices. Horizontal
edges join a vertex to its successor. Inclined edges use the lengths of the prefixes
ending at each endpoint and its successor. A missing successor is later than every
actual word prefix. The Cartan entry uses the column colour first, as required for
`RootPairing.Base.cartanMatrix`.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), Definitions 2.2–2.3 and Remark 2.4.
-/

public section

namespace List

variable {I : Type*} [DecidableEq I]

namespace BfzVertex

variable {w : List (I ⊕ I)}

/-- The sign of a vertex's letter as an integer, positive for `Sum.inl`. -/
def sign (v : w.BfzVertex) : ℤ :=
  if v.letter.isLeft then 1 else -1

/-- The vertex sign is determined by the sign of its ending letter. -/
theorem sign_def (v : w.BfzVertex) : v.sign = if v.letter.isLeft then 1 else -1 := by
  rfl

/-- A positive-level vertex with prefix length `a + 1` has the sign of letter `a`. -/
theorem sign_of_wordPrefix_length_eq (v : w.BfzVertex) (hv : 0 < v.level)
    {a : Fin w.length} (hlen : v.wordPrefix.length = a.val + 1) :
    v.sign = if w[a].isLeft then 1 else -1 := by
  rw [sign_def, v.letter_of_wordPrefix_length_eq hv hlen]

/-- At the initial boundary the vertex sign is negative. -/
@[simp]
theorem sign_of_level_eq_zero (v : w.BfzVertex) (h : v.level = 0) : v.sign = -1 := by
  simp [sign, h]

/-- A vertex ending at a positive letter has sign `1`. -/
@[simp]
theorem sign_ofPrefix_inl (p : List (I ⊕ I)) (i : I) (h : p ++ [.inl i] <+: w) :
    (ofPrefix p (.inl i) h).sign = 1 := by
  simp [sign]

/-- A vertex ending at a negative letter has sign `-1`. -/
@[simp]
theorem sign_ofPrefix_inr (p : List (I ⊕ I)) (i : I) (h : p ++ [.inr i] <+: w) :
    (ofPrefix p (.inr i) h).sign = -1 := by
  simp [sign]

/-- Each letter sign is a unit. -/
@[simp]
theorem isUnit_sign (v : w.BfzVertex) : IsUnit v.sign := by
  unfold sign
  split <;> simp

/-- The order and sign conditions for an inclined edge. Its coefficient in the matrix
is supplied by the Cartan entry. The later endpoint must precede both successors,
and its sign must agree with the left successor if it comes first, or be opposite
to the right successor if it comes first. -/
def IsInclinedPair (u v : w.BfzVertex) : Prop :=
  u.wordPrefix.length < v.wordPrefix.length ∧
    ((↑v.wordPrefix.length < u.successorPrefixLength ∧
      u.successorPrefixLength < v.successorPrefixLength ∧
      u.successor.map sign = some v.sign) ∨
    (↑v.wordPrefix.length < v.successorPrefixLength ∧
      v.successorPrefixLength < u.successorPrefixLength ∧
      v.successor.map sign = some (-v.sign)))

/-- The order and sign test for an inclined pair in prefix coordinates. -/
theorem isInclinedPair_iff (u v : w.BfzVertex) :
    u.IsInclinedPair v ↔ u.wordPrefix.length < v.wordPrefix.length ∧
      ((↑v.wordPrefix.length < u.successorPrefixLength ∧
        u.successorPrefixLength < v.successorPrefixLength ∧
        u.successor.map sign = some v.sign) ∨
      (↑v.wordPrefix.length < v.successorPrefixLength ∧
        v.successorPrefixLength < u.successorPrefixLength ∧
        v.successor.map sign = some (-v.sign))) :=
  Iff.rfl

instance (u v : w.BfzVertex) : Decidable (u.IsInclinedPair v) :=
  decidable_of_iff _ (isInclinedPair_iff u v).symm

/-- The left endpoint of an inclined pair has a shorter prefix. -/
theorem IsInclinedPair.wordPrefix_length_lt {u v : w.BfzVertex} (h : u.IsInclinedPair v) :
    u.wordPrefix.length < v.wordPrefix.length :=
  ((isInclinedPair_iff u v).mp h).1

/-- The right endpoint of an inclined pair is strictly before the left one's successor. -/
theorem IsInclinedPair.wordPrefix_length_lt_successorPrefixLength {u v : w.BfzVertex}
    (h : u.IsInclinedPair v) : (v.wordPrefix.length : WithTop ℕ) < u.successorPrefixLength :=
  ((isInclinedPair_iff u v).mp h).2.elim (fun h ↦ h.1) (fun h ↦ h.1.trans h.2.1)

/-- An inclined pair cannot also be a horizontal successor pair. -/
theorem IsInclinedPair.successor_ne {u v : w.BfzVertex} (h : u.IsInclinedPair v) :
    u.successor ≠ some v := by
  intro hs
  exact h.wordPrefix_length_lt_successorPrefixLength.ne.symm
    (successorPrefixLength_of_successor_eq_some hs)

/-- Vertices of the same colour do not form an inclined pair. -/
theorem not_isInclinedPair_of_color_eq {u v : w.BfzVertex}
    (huv : u.color = v.color) : ¬u.IsInclinedPair v := by
  intro h
  have hlt := h.wordPrefix_length_lt
  have hsp := h.wordPrefix_length_lt_successorPrefixLength
  cases hs : u.successor with
  | none =>
    have hl := (BfzVertex.wordPrefix_length_lt_iff_of_color_eq huv).mp hlt
    have hv := v.level_le
    rw [← huv, ← (BfzVertex.successor_eq_none_iff u).mp hs] at hv
    omega
  | some u' =>
    rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs] at hsp
    have hle := BfzVertex.wordPrefix_length_le_of_successor_eq_some hs huv hlt
    exact (WithTop.coe_lt_coe.mp hsp).not_ge hle

end BfzVertex

/-- The signed contribution of a horizontal or inclined edge in increasing prefix order. -/
private def bfzOrderedEntry {w : List (I ⊕ I)} (a : ℤ) (u v : w.BfzVertex) : ℤ :=
  v.sign * (if u.successor = some v then 1 else if u.IsInclinedPair v then a else 0)

/-- The extended BFZ exchange matrix on the vertices of a double word. Its Cartan parameter
uses the transpose convention relative to the BFZ paper. -/
def bfzExchangeMatrix (w : List (I ⊕ I)) (A : Matrix I I ℤ) :
    Matrix w.BfzVertex w.BfzExchangeable ℤ :=
  fun u v ↦
    let a := A v.val.color u.color
    if u.wordPrefix.length < v.val.wordPrefix.length then bfzOrderedEntry a u v
    else if v.val.wordPrefix.length < u.wordPrefix.length then -bfzOrderedEntry a v u else 0

/-- When the row precedes the column, horizontal edges use the column letter's sign.
Inclined edges multiply that sign by the transposed Cartan entry. -/
theorem bfzExchangeMatrix_apply_of_lt (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (u : w.BfzVertex) (v : w.BfzExchangeable) (h : u.wordPrefix.length < v.val.wordPrefix.length) :
    w.bfzExchangeMatrix A u v = v.val.sign *
      (if u.successor = some v.val then 1
        else if u.IsInclinedPair v then A v.val.color u.color else 0) := by
  simp [bfzExchangeMatrix, h, bfzOrderedEntry]

/-- At a row after the column, the orientation is reversed. The Cartan entry is
still indexed by column colour then row colour. -/
theorem bfzExchangeMatrix_apply_of_gt (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (u : w.BfzVertex) (v : w.BfzExchangeable) (h : v.val.wordPrefix.length < u.wordPrefix.length) :
    w.bfzExchangeMatrix A u v = -(u.sign *
      (if v.val.successor = some u then 1
        else if v.val.IsInclinedPair u then A v.val.color u.color else 0)) := by
  simp [bfzExchangeMatrix, h, h.not_gt, bfzOrderedEntry]

/-- An inclined pair from the row to the column contributes the column letter's sign
times the Cartan entry. -/
theorem bfzExchangeMatrix_apply_of_isInclinedPair (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (u : w.BfzVertex) (v : w.BfzExchangeable) (h : u.IsInclinedPair v) :
    w.bfzExchangeMatrix A u v = v.val.sign * A v.val.color u.color := by
  rw [bfzExchangeMatrix_apply_of_lt w A u v h.wordPrefix_length_lt]
  simp only [ite_eq_right h.successor_ne, ite_eq_left h]

/-- An inclined pair from the column to the row contributes the negative of the row letter's
sign times the Cartan entry. -/
theorem bfzExchangeMatrix_apply_of_isInclinedPair_swap (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (u : w.BfzVertex) (v : w.BfzExchangeable) (h : v.val.IsInclinedPair u) :
    w.bfzExchangeMatrix A u v = -(u.sign * A v.val.color u.color) := by
  rw [bfzExchangeMatrix_apply_of_gt w A u v h.wordPrefix_length_lt]
  simp only [ite_eq_right h.successor_ne, ite_eq_left h]

/-- The exchangeable row and column at the same vertex have zero entry. -/
@[simp]
theorem bfzExchangeMatrix_apply_self (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (v : w.BfzExchangeable) :
    w.bfzExchangeMatrix A v v = 0 := by
  simp [bfzExchangeMatrix]

/-- The predecessor row of an exchangeable column gives its signed horizontal entry. -/
@[simp]
theorem bfzExchangeMatrix_apply_of_successor_eq_some (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (u : w.BfzVertex) (v : w.BfzExchangeable) (h : u.successor = some v.val) :
    w.bfzExchangeMatrix A u v = v.val.sign := by
  rw [bfzExchangeMatrix_apply_of_lt w A u v (BfzVertex.wordPrefix_length_lt_of_successor_eq_some h)]
  simp only [ite_eq_left h, mul_one]

/-- A row whose successor precedes the column has zero entry in that column. -/
theorem bfzExchangeMatrix_apply_eq_zero_of_successorPrefixLength_lt
    (w : List (I ⊕ I)) (A : Matrix I I ℤ) (u : w.BfzVertex) (v : w.BfzExchangeable)
    (h : u.successorPrefixLength < (v.val.wordPrefix.length : WithTop ℕ)) :
    w.bfzExchangeMatrix A u v = 0 := by
  have huv := WithTop.coe_lt_coe.mp (u.wordPrefix_length_lt_successorPrefixLength.trans h)
  have hne : u.successor ≠ some v.val := fun he ↦
    h.ne (BfzVertex.successorPrefixLength_of_successor_eq_some he)
  have hni : ¬u.IsInclinedPair v := fun hi ↦
    lt_asymm h hi.wordPrefix_length_lt_successorPrefixLength
  rw [bfzExchangeMatrix_apply_of_lt w A u v huv, ite_eq_right hne, ite_eq_right hni, mul_zero]

end List
