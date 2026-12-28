/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Signatures of the two theta-lift grids

Each grid node has base indices and two families of added blocks. The added entries are
positive, so the signature is determined by a parity condition on the base. On the diagonal,
the enlarged grid has the signature of the ordinary grid plus one line, whose sign alternates.
At any offset a node has at most as many negative entries as base indices, and around a square
with corners `(o, j + 1)`, `(o, j + 2)`, `(o + 1, j)`, `(o + 1, j + 1)` (offset, number of down
blocks) the two diagonals have the same number of negative entries. At the corner `(0, 0)` the
next offset negates every sign (`gridSign_succ_zero_zero`), and the node `(i, j)` embeds in the node
`(i, j + 1)` (`GridIndex.castSucc`).

The sign convention and the diagonal comparison are those of `New.Data.gridSigns`,
`New.Data.negCount_gridSigns`, and `New.Data.gridDiagEquiv` in
`grh/src/New/UpperBound/Objects/Parameters.lean` of lsernau/grh-lean (revision `72fead1`). The
count around a square is `New.Data.negCount_gridSigns_add` in
`src/New/Determinant/Chain/ChainNorms.lean` of leanprover-community/riemann-hypothesis (commit
`bc0e48a9c6`), and the bound by the number of base indices is `h_neg` in the proof of
`New.Data.negCount_gridSigns_add_lt` there.
-/

public section

namespace TauCeti.ThetaLift

/-- Indices of the node `(i, j)`, with base rank `r` and block length `t`. In the enlarged
node there is one more base index, and the two block lengths are `t + 1` and `t - 1`. -/
abbrev GridIndex (enlarged : Bool) (r t i j : ℕ) :=
  Fin (r + enlarged.toNat) ⊕
    ((Fin i × Fin (t + enlarged.toNat)) ⊕ (Fin j × Fin (t - enlarged.toNat)))

/-- Equality of grid indices is decidable. Instance search does not find this within its default
size for a product of two grid index types, as in the coordinates of `Hom` between two nodes. -/
instance (enlarged : Bool) (r t i j : ℕ) : DecidableEq (GridIndex enlarged r t i j) :=
  inferInstanceAs (DecidableEq (Fin _ ⊕ ((Fin i × Fin _) ⊕ (Fin j × Fin _))))

/-- The sign on a base index `n`: for `a = n + 1 - k` (truncated subtraction), the exponent
of `-1` is `o + a + min (a - o) j`, where `o` is the offset. -/
def gridBaseSign (k o j n : ℕ) : ℤˣ :=
  let a := n + 1 - k
  if Odd (o + a + min (a - o) j) then -1 else 1

/-- The base sign is negative exactly when its exponent is odd. -/
theorem gridBaseSign_def (k o j n : ℕ) :
    gridBaseSign k o j n =
      if Odd (o + (n + 1 - k) + min (n + 1 - k - o) j : ℕ) then -1 else 1 := (rfl)

/-- Grid signs are given by `gridBaseSign` on base indices and are positive on added indices. -/
def gridSign {enlarged : Bool} {r t i j : ℕ} (k o : ℕ) : GridIndex enlarged r t i j → ℤˣ :=
  Sum.elim (fun n ↦ gridBaseSign k o j n) (fun _ ↦ 1)

/-- Restricting the grid signature to base indices gives `gridBaseSign`. -/
theorem gridSign_inl_eq_gridBaseSign {enlarged : Bool} {r t i j : ℕ} (k o : ℕ)
    (n : Fin (r + enlarged.toNat)) :
    gridSign (t := t) (i := i) (j := j) k o (Sum.inl n) = gridBaseSign k o j n := (rfl)

/-- The sign at a base index, expressed through the parity of its exponent. -/
@[simp] theorem gridSign_inl {enlarged : Bool} {r t i j : ℕ} (k o : ℕ)
    (n : Fin (r + enlarged.toNat)) :
    gridSign (t := t) (i := i) (j := j) k o (Sum.inl n) =
      if Odd (o + (n + 1 - k) + min (n + 1 - k - o) j : ℕ) then -1 else 1 := by
  rw [gridSign_inl_eq_gridBaseSign, gridBaseSign_def]

/-- The parity criterion for a negative base index, at arbitrary offset. -/
theorem gridSign_inl_eq_neg_one_iff {enlarged : Bool} {r t i j : ℕ} (k o : ℕ)
    (n : Fin (r + enlarged.toNat)) :
    gridSign (t := t) (i := i) (j := j) k o (Sum.inl n) = -1 ↔
      Odd (o + (n + 1 - k) + min (n + 1 - k - o) j : ℕ) := by
  have hsign : (1 : ℤˣ) ≠ -1 := by decide
  by_cases h : Odd (o + (n + 1 - k) + min (n + 1 - k - o) j : ℕ) <;>
    simp [h, hsign]

/-- Every entry in either family of added blocks is positive. -/
@[simp] theorem gridSign_inr {enlarged : Bool} {r t i j : ℕ} (k o : ℕ)
    (n : (Fin i × Fin (t + enlarged.toNat)) ⊕ (Fin j × Fin (t - enlarged.toNat))) :
    gridSign (r := r) k o (Sum.inr n) = 1 := (rfl)

/-- At offset zero the negative base entries occur at `k + j`, `k + j + 2`, and so on. -/
theorem gridSign_inl_eq_neg_one_iff_even {enlarged : Bool} {r t i j : ℕ} (k : ℕ)
    (n : Fin (r + enlarged.toNat)) :
    gridSign (t := t) (i := i) (j := j) k 0 (Sum.inl n) = -1 ↔
      k + j ≤ (n : ℕ) ∧ Even ((n : ℕ) - (k + j)) := by
  rw [gridSign_inl_eq_neg_one_iff, Nat.odd_iff, Nat.even_iff]
  omega

/-- At the corner `(0, 0)`, the next offset negates every sign. -/
theorem gridSign_succ_zero_zero {enlarged : Bool} {r t : ℕ} (k o : ℕ) :
    gridSign (enlarged := enlarged) (r := r) (t := t) (i := 0) (j := 0) k (o + 1) =
      -gridSign k o := by
  ext (n | (⟨l, _⟩ | ⟨l, _⟩))
  · simp only [gridSign_inl, Pi.neg_apply, min_zero, add_zero]
    rw [add_right_comm o 1]
    split_ifs with h₁ h₂ h₂ <;> simp_all [Nat.odd_add_one]
  · exact l.elim0
  · exact l.elim0

/-- The embedding of the node `(i, j)` into the node `(i, j + 1)`: the identity on the base and on
the blocks of the first kind, and the first `j` blocks of the second kind. -/
def GridIndex.castSucc (enlarged : Bool) (r t i j : ℕ) :
    GridIndex enlarged r t i j ↪ GridIndex enlarged r t i (j + 1) where
  toFun := Sum.map id (Sum.map id (Prod.map Fin.castSucc id))
  inj' := Function.injective_id.sumMap <| Function.injective_id.sumMap <|
    (Fin.castSucc_injective _).prodMap Function.injective_id

/-- Unfolding lemma for `GridIndex.castSucc`. -/
theorem GridIndex.castSucc_apply (enlarged : Bool) (r t i j : ℕ) (a : GridIndex enlarged r t i j) :
    GridIndex.castSucc enlarged r t i j a = Sum.map id (Sum.map id (Prod.map Fin.castSucc id)) a :=
  (rfl)

/-- At offset zero the number of negative entries depends only on the base length and the
number of down blocks, not on the number of up blocks or their lengths. -/
theorem occCount_gridSign_neg_one (enlarged : Bool) (r t i j k : ℕ) :
    Function.occCount (gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j) k 0)
      (-1) = (r + enlarged.toNat + 1 - k - j) / 2 := by
  rw [Function.occCount_def]
  refine (Nat.card_congr (Equiv.symm ?_)).trans (Nat.card_fin _)
  refine Equiv.ofBijective (fun a : Fin ((r + enlarged.toNat + 1 - k - j) / 2) ↦
    ⟨Sum.inl ⟨k + j + 2 * (a : ℕ), by have := a.isLt; omega⟩,
      (gridSign_inl_eq_neg_one_iff_even k _).2 (by
        simp only [Nat.even_iff]
        omega)⟩) ⟨?_, ?_⟩
  · intro a b hab
    have h := Sum.inl.inj (congrArg Subtype.val hab)
    apply Fin.ext
    have he : k + j + 2 * (a : ℕ) = k + j + 2 * (b : ℕ) := congrArg Fin.val h
    omega
  · rintro ⟨n | n, hn⟩
    · obtain ⟨hle, heven⟩ := (gridSign_inl_eq_neg_one_iff_even k n).1 hn
      rw [Nat.even_iff] at heven
      refine ⟨⟨((n : ℕ) - (k + j)) / 2, by have := n.isLt; omega⟩, ?_⟩
      apply Subtype.ext
      apply congrArg Sum.inl
      have hval : k + j + 2 * (((n : ℕ) - (k + j)) / 2) = (n : ℕ) := by omega
      exact Fin.ext hval
    · exact False.elim ((by decide : (1 : ℤˣ) ≠ -1) ((gridSign_inr k 0 n).symm.trans hn))

/-- All signs at offset zero are positive exactly when the base length is at most `k + j`.
In particular, for `r + 1 = k + m` this holds in both grids as soon as `j ≥ m`. -/
theorem gridSign_eq_one_iff {enlarged : Bool} {r t i j k : ℕ} :
    gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j) k 0 = 1 ↔
      r + enlarged.toNat ≤ k + j := by
  constructor
  · intro h
    by_contra! hlt
    let n : Fin (r + enlarged.toNat) := ⟨k + j, hlt⟩
    have hneg := (gridSign_inl_eq_neg_one_iff_even (t := t) (i := i) (j := j) k n).2
      (by simp [n])
    exact (by decide : (1 : ℤˣ) ≠ -1) ((congrFun h (Sum.inl n)).symm.trans hneg)
  · intro h
    funext x
    rcases Int.units_eq_one_or (gridSign k 0 x) with hx | hx
    · exact hx
    rcases x with n | n
    · have := (gridSign_inl_eq_neg_one_iff_even k n).1 hx
      have := n.isLt
      omega
    · exact gridSign_inr k 0 n

/-- The negative entries of a node are counted by the parities of the exponents at its base
indices. -/
private theorem occCount_gridSign_neg_one_eq_sum {enlarged : Bool} {r t i j : ℕ} (k o : ℕ) :
    Function.occCount (gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j) k o)
        (-1) =
      ∑ b : Fin (r + enlarged.toNat),
        if (o + (b + 1 - k) + min (b + 1 - k - o) j) % 2 = 1 then 1 else 0 := by
  rw [Function.occCount_eq_sum, Fintype.sum_sum_type]
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  simp only [gridSign_inl_eq_neg_one_iff, Nat.odd_iff, gridSign_inr, h1, ↓reduceIte,
    Finset.sum_const_zero, add_zero]

/-- At any offset, a node has at most as many negative entries as base indices. -/
theorem occCount_gridSign_neg_one_le {enlarged : Bool} {r t i j : ℕ} (k o : ℕ) :
    Function.occCount (gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j) k o)
      (-1) ≤ r + enlarged.toNat := by
  rw [occCount_gridSign_neg_one_eq_sum, ← Finset.card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **The diagonals of a square have equally many negative entries.** At the nodes `(o, j + 1)`,
`(o + 1, j + 1)` (offset, number of down blocks) there are as many negative entries in total as
at `(o, j + 2)` and `(o + 1, j)`. -/
theorem occCount_gridSign_neg_one_add {enlarged : Bool} {r t i : ℕ} (k o j : ℕ) :
    Function.occCount
          (gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j + 1) k o) (-1) +
        Function.occCount
          (gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j + 1) k (o + 1))
          (-1) =
      Function.occCount
          (gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j + 1 + 1) k o)
          (-1) +
        Function.occCount
          (gridSign (enlarged := enlarged) (r := r) (t := t) (i := i) (j := j) k (o + 1))
          (-1) := by
  simp only [occCount_gridSign_neg_one_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Nat.sub_sub]
  split_ifs <;> omega

/-- On the diagonal and at offset zero, the enlarged node has the signature of the ordinary
node with one additional line of sign `(-1)^j`. The chain length `m` is even,
`r + 1 = k + m`, and `j` has not passed `m`. The comparison reindexes the full signed sets;
it does not assert that this reindexing preserves their doubled parameters. -/
theorem exists_gridIndex_diag_equiv (r t j k m : ℕ) (ht : 0 < t) (hm : Even m)
    (hr : r + 1 = k + m) (hj : j ≤ m) :
    ∃ e : (GridIndex false r t j j ⊕ Unit) ≃ GridIndex true r t j j,
      gridSign k 0 ∘ e = Sum.elim (gridSign k 0) (fun _ ↦ if Odd j then -1 else 1) := by
  classical
  let u : GridIndex false r t j j ⊕ Unit → ℤˣ :=
    Sum.elim (gridSign k 0) (fun _ ↦ if Odd j then -1 else 1)
  let v : GridIndex true r t j j → ℤˣ := gridSign k 0
  have hneg : Function.occCount u (-1) = Function.occCount v (-1) := by
    have hs : Function.occCount u (-1) =
        (m - j) / 2 + (if Odd j then 1 else 0) := by
      have hsign : (1 : ℤˣ) ≠ -1 := by decide
      have hu : Function.occCount u (-1) =
          Function.occCount (gridSign (enlarged := false) (r := r) (t := t) (i := j)
            (j := j) k 0) (-1) + (if Odd j then 1 else 0) := by
        by_cases h : Odd j <;>
          (simp [Function.occCount_eq_sum, Fintype.sum_sum_type, u, h, hsign]; rfl)
      rw [hu, occCount_gridSign_neg_one]
      simp only [Bool.toNat_false, Nat.add_zero]
      omega
    rw [hs, occCount_gridSign_neg_one]
    simp only [Bool.toNat_true]
    have hbase : r + 1 + 1 - k - j = m - j + 1 := by omega
    rw [hbase]
    rw [Nat.even_iff] at hm
    by_cases h : Odd j
    · have hmod := Nat.odd_iff.mp h
      simp only [h, ite_true]
      omega
    · have hmod := Nat.not_odd_iff.mp h
      simp only [h, ite_false]
      omega
  have hcard : Nat.card (GridIndex false r t j j ⊕ Unit) = Nat.card (GridIndex true r t j j) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp [GridIndex, Nat.card_eq_fintype_card, Nat.mul_add]
    omega
  exact Function.exists_equiv_of_card_eq_of_occCount_neg_one_eq hcard hneg

/-- On the subdiagonal and at offset zero, the enlarged node `(j, j + 1)` and the ordinary node
`(j + 1, j)` have the same rank and the same number of negative entries whenever `t > 0`, so a
bijection of their index types preserves signs. -/
theorem exists_gridIndex_subdiag_equiv (r t j k : ℕ) (ht : 0 < t) :
    ∃ e : GridIndex true r t j (j + 1) ≃ GridIndex false r t (j + 1) j,
      gridSign k 0 ∘ e = gridSign k 0 := by
  refine Function.exists_equiv_of_card_eq_of_occCount_neg_one_eq ?_ ?_
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp [GridIndex, Nat.card_eq_fintype_card]
    ring
  · rw [occCount_gridSign_neg_one, occCount_gridSign_neg_one]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero]
    omega

end TauCeti.ThetaLift
