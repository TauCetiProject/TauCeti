/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.IceQuiver.Amalgamation

import Mathlib.Tactic.Ring

/-!
# Elementary BFZ quivers

For an integer matrix `A` on an index type `I` with positive weights `s` satisfying
`s i * A j i = s j * A i j`, each signed letter `l : I × Bool` (`l.2 = true` positive,
`l.2 = false` negative) determines an all-frozen elementary weighted ice quiver
`TauCeti.bfzElementaryQuiver` on `I ⊕ Unit`.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §2.2
  (arXiv:math/0305434).
* A. Goncharov and L. Shen, *Quantum geometry of moduli spaces of local systems and
  representation theory*, §11.2.1 (arXiv:1904.10491), transposed to the column convention.
-/

public section

namespace TauCeti

section Elementary

variable {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- The rational full matrix of the elementary all-frozen quiver `J_∘(i)` (for `(i, true)`) or
`J_∘(ī)` (for `(i, false)`), transposed to the column convention. -/
@[expose] noncomputable def bfzElementaryMatrix (l : I × Bool) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℚ :=
  let i := l.1
  let e : ℚ := if l.2 then 1 else -1
  Matrix.of fun u v ↦ match u, v with
    | .inl a, .inr () => if a = i then e else (e / 2) * A i a
    | .inr (), .inl b => if b = i then -e else -(e / 2) * A b i
    | .inl a, .inl b =>
      if a = i ∧ b ≠ i then (e / 2) * A b i
      else if a ≠ i ∧ b = i then -(e / 2) * A i a
      else 0
    | .inr (), .inr () => 0

@[simp]
theorem bfzElementaryMatrix_inl_self_inr (l : I × Bool) :
    bfzElementaryMatrix A l (.inl l.1) (.inr ()) = if l.2 then 1 else -1 := by
  simp [bfzElementaryMatrix]

@[simp]
theorem bfzElementaryMatrix_inr_inl_self (l : I × Bool) :
    bfzElementaryMatrix A l (.inr ()) (.inl l.1) = -(if l.2 then 1 else -1 : ℚ) := by
  simp [bfzElementaryMatrix]

@[simp]
theorem bfzElementaryMatrix_inl_inr_of_ne (l : I × Bool) {a : I} (ha : a ≠ l.1) :
    bfzElementaryMatrix A l (.inl a) (.inr ()) =
      ((if l.2 then 1 else -1 : ℚ) / 2) * A l.1 a := by
  simp [bfzElementaryMatrix, ha]

@[simp]
theorem bfzElementaryMatrix_inr_inl_of_ne (l : I × Bool) {b : I} (hb : b ≠ l.1) :
    bfzElementaryMatrix A l (.inr ()) (.inl b) =
      -((if l.2 then 1 else -1 : ℚ) / 2) * A b l.1 := by
  simp [bfzElementaryMatrix, hb]

@[simp]
theorem bfzElementaryMatrix_inl_self_inl_of_ne (l : I × Bool) {b : I} (hb : b ≠ l.1) :
    bfzElementaryMatrix A l (.inl l.1) (.inl b) =
      ((if l.2 then 1 else -1 : ℚ) / 2) * A b l.1 := by
  simp [bfzElementaryMatrix, hb]

@[simp]
theorem bfzElementaryMatrix_inl_inl_self_of_ne (l : I × Bool) {a : I} (ha : a ≠ l.1) :
    bfzElementaryMatrix A l (.inl a) (.inl l.1) =
      -((if l.2 then 1 else -1 : ℚ) / 2) * A l.1 a := by
  simp [bfzElementaryMatrix, ha]

@[simp]
theorem bfzElementaryMatrix_inl_self_inl_self (l : I × Bool) :
    bfzElementaryMatrix A l (.inl l.1) (.inl l.1) = 0 := by
  simp [bfzElementaryMatrix]

@[simp]
theorem bfzElementaryMatrix_inl_inl_of_ne (l : I × Bool) {a b : I}
    (ha : a ≠ l.1) (hb : b ≠ l.1) :
    bfzElementaryMatrix A l (.inl a) (.inl b) = 0 := by
  simp [bfzElementaryMatrix, ha, hb]

@[simp]
theorem bfzElementaryMatrix_inr_inr (l : I × Bool) :
    bfzElementaryMatrix A l (.inr ()) (.inr ()) = 0 := by
  simp [bfzElementaryMatrix]

/-- Negating the sign of a letter negates the elementary matrix. -/
@[simp]
theorem bfzElementaryMatrix_prod_not (l : I × Bool) :
    bfzElementaryMatrix A (l.1, !l.2) = -bfzElementaryMatrix A l := by
  ext u v
  rcases l with ⟨i, b⟩
  rcases u with a | ⟨⟩ <;> rcases v with c | ⟨⟩ <;> cases b <;>
    simp only [bfzElementaryMatrix, Matrix.neg_apply, Matrix.of_apply, Bool.not_true,
      Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> ring

/-- The vertex weights `s` (extended to `Unit` by `s l.1`) skew-symmetrize the elementary
matrix when `s i * A j i = s j * A i j`. -/
theorem isSkewSymmetrizer_bfzElementaryMatrix (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I × Bool) :
    (bfzElementaryMatrix A l).IsSkewSymmetrizer
      fun u ↦ ((Sum.elim s (fun _ ↦ s l.1) u : ℤ) : ℚ) := by
  refine ⟨fun u ↦ by rcases u with a | ⟨⟩ <;> exact_mod_cast hs _, fun u v ↦ ?_⟩
  have hq (x : I) : (s l.1 : ℚ) * A x l.1 = (s x : ℚ) * A l.1 x := by exact_mod_cast hA l.1 x
  rcases u with a | ⟨⟩ <;> rcases v with b | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · by_cases ha : a = l.1 <;> by_cases hb : b = l.1
    · simp [bfzElementaryMatrix, ha, hb]
    · subst ha
      rw [bfzElementaryMatrix_inl_self_inl_of_ne A l hb,
        bfzElementaryMatrix_inl_inl_self_of_ne A l hb]
      calc (s l.1 : ℚ) * (((if l.2 then 1 else -1 : ℚ) / 2) * A b l.1)
          = ((if l.2 then 1 else -1 : ℚ) / 2) * ((s l.1 : ℚ) * A b l.1) := by ring
        _ = ((if l.2 then 1 else -1 : ℚ) / 2) * ((s b : ℚ) * A l.1 b) := by rw [hq b]
        _ = -((s b : ℚ) * (-((if l.2 then 1 else -1 : ℚ) / 2) * A l.1 b)) := by ring
    · subst hb
      rw [bfzElementaryMatrix_inl_inl_self_of_ne A l ha,
        bfzElementaryMatrix_inl_self_inl_of_ne A l ha]
      calc (s a : ℚ) * (-((if l.2 then 1 else -1 : ℚ) / 2) * A l.1 a)
          = -((if l.2 then 1 else -1 : ℚ) / 2) * ((s a : ℚ) * A l.1 a) := by ring
        _ = -((if l.2 then 1 else -1 : ℚ) / 2) * ((s l.1 : ℚ) * A a l.1) := by rw [hq a]
        _ = -((s l.1 : ℚ) * (((if l.2 then 1 else -1 : ℚ) / 2) * A a l.1)) := by ring
    · simp [bfzElementaryMatrix, ha, hb]
  · by_cases ha : a = l.1
    · subst ha; simp [bfzElementaryMatrix]
    · rw [bfzElementaryMatrix_inl_inr_of_ne A l ha, bfzElementaryMatrix_inr_inl_of_ne A l ha]
      calc (s a : ℚ) * (((if l.2 then 1 else -1 : ℚ) / 2) * A l.1 a)
          = ((if l.2 then 1 else -1 : ℚ) / 2) * ((s a : ℚ) * A l.1 a) := by ring
        _ = ((if l.2 then 1 else -1 : ℚ) / 2) * ((s l.1 : ℚ) * A a l.1) := by rw [hq a]
        _ = -((s l.1 : ℚ) * (-((if l.2 then 1 else -1 : ℚ) / 2) * A a l.1)) := by ring
  · by_cases hb : b = l.1
    · subst hb; simp [bfzElementaryMatrix]
    · rw [bfzElementaryMatrix_inr_inl_of_ne A l hb, bfzElementaryMatrix_inl_inr_of_ne A l hb]
      calc (s l.1 : ℚ) * (-((if l.2 then 1 else -1 : ℚ) / 2) * A b l.1)
          = -((if l.2 then 1 else -1 : ℚ) / 2) * ((s l.1 : ℚ) * A b l.1) := by ring
        _ = -((if l.2 then 1 else -1 : ℚ) / 2) * ((s b : ℚ) * A l.1 b) := by rw [hq b]
        _ = -((s b : ℚ) * (((if l.2 then 1 else -1 : ℚ) / 2) * A l.1 b)) := by ring
  · simp [bfzElementaryMatrix]

/-- The all-frozen elementary weighted ice quiver associated to a signed letter `l : I × Bool`. -/
noncomputable def bfzElementaryQuiver (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I × Bool) :
    WeightedIceQuiver (Function.Embedding.ofIsEmpty : Empty ↪ I ⊕ Unit) :=
  WeightedIceQuiver.ofFullMatrix
    (Sum.elim s fun _ ↦ s l.1)
    (bfzElementaryMatrix A l)
    ⟨isSkewSymmetrizer_bfzElementaryMatrix A s hs hA l, fun k ↦ k.elim, fun _ k ↦ k.elim⟩

@[simp]
theorem weight_bfzElementaryQuiver (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I × Bool) :
    (bfzElementaryQuiver A s hs hA l).weight =
      Sum.elim s fun _ ↦ s l.1 := by
  simp [bfzElementaryQuiver]

@[simp]
theorem fullMatrix_bfzElementaryQuiver (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I × Bool) :
    (bfzElementaryQuiver A s hs hA l).fullMatrix = bfzElementaryMatrix A l := by
  simp [bfzElementaryQuiver]

end Elementary

end TauCeti
