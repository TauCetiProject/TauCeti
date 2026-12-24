/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# Reduced words for shuffles with a singleton last block

An ascending suffix of the simple transpositions inserts the last letter at a specified
position. These suffixes give reduced words for the minimal representatives of
`Sₙ × S₁` in `Sₙ₊₁`.
-/

public section

namespace TauCeti

open BraidGroup

/-- A suffix of the ascending simple-transposition word inserts the last letter in
position `r`, preserving the order of the other letters. -/
theorem val_wordProd_drop_finRange {n r : ℕ} (hr : r ≤ n) (x : Fin (n + 1)) :
    ((permCoxeterSystem (n + 1)).wordProd ((List.finRange (n + 1 - 1)).drop r) x : ℕ) =
      if (x : ℕ) = n then r else if (x : ℕ) < r then x else (x : ℕ) + 1 := by
  induction hr using Nat.decreasingInduction with
  | of_succ r hr ih =>
    have hlt : r < n + 1 - 1 := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hlt), List.getElem_finRange, Fin.cast_mk,
      CoxeterSystem.wordProd_cons, Equiv.Perm.mul_apply]
    rw [permCoxeterSystem_simple, transposition_eq_swap]
    by_cases hx : (x : ℕ) = n
    · have he : (permCoxeterSystem (n + 1)).wordProd ((List.finRange (n + 1 - 1)).drop (r + 1)) x =
          strandSucc (⟨r, hlt⟩ : Fin (n + 1 - 1)) := by
        apply Fin.ext
        simpa [hx, val_strandSucc] using ih
      rw [he, Equiv.swap_apply_right]
      simp [hx, val_strand]
    · by_cases hx' : (x : ℕ) = r
      · have he : (permCoxeterSystem (n + 1)).wordProd
            ((List.finRange (n + 1 - 1)).drop (r + 1)) x = strand (⟨r, hlt⟩ : Fin (n + 1 - 1)) := by
          apply Fin.ext
          simpa [hx', hr.ne, val_strand] using ih
        rw [he, Equiv.swap_apply_left]
        simp [hx', hr.ne, val_strandSucc]
      · have hn₀ : (permCoxeterSystem (n + 1)).wordProd
            ((List.finRange (n + 1 - 1)).drop (r + 1)) x ≠ strand (⟨r, hlt⟩ : Fin (n + 1 - 1)) := by
          simp only [ne_eq, Fin.ext_iff, val_strand, ih, ite_eq_right hx]
          split <;> omega
        have hn₁ : (permCoxeterSystem (n + 1)).wordProd
            ((List.finRange (n + 1 - 1)).drop (r + 1)) x ≠
              strandSucc (⟨r, hlt⟩ : Fin (n + 1 - 1)) := by
          simp only [ne_eq, Fin.ext_iff, val_strandSucc, ih, ite_eq_right hx]
          split <;> omega
        rw [Equiv.swap_apply_of_ne_of_ne hn₀ hn₁, ih]
        simp only [ite_eq_right hx]
        split <;> split <;> omega
  | self =>
    rw [List.drop_of_length_le (by simp), CoxeterSystem.wordProd_nil, Equiv.Perm.one_apply]
    split <;> first | assumption | (split <;> omega)

/-- The reduced word of an `(n,1)`-shuffle is the ascending suffix beginning at the image of
the final letter. -/
theorem wordProd_drop_finRange_eq_of_isMinimalCosetRep {n : ℕ}
    {u : Equiv.Perm (Fin (n + 1))}
    (hu : (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) u) :
    (permCoxeterSystem (n + 1)).wordProd
        ((List.finRange (n + 1 - 1)).drop (u (Fin.last n))) = u := by
  let r : ℕ := u (Fin.last n)
  let v := (permCoxeterSystem (n + 1)).wordProd ((List.finRange (n + 1 - 1)).drop r)
  have hr : r ≤ n := Nat.le_of_lt_succ (u (Fin.last n)).isLt
  have hv : (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) v := by
    refine isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨fun a b hab ↦ ?_,
      fun a b hab ↦ (not_lt_of_ge (Subsingleton.elim a b).ge hab).elim⟩
    rw [Fin.lt_def, val_wordProd_drop_finRange hr, val_wordProd_drop_finRange hr]
    simp only [Fin.val_castAdd, ite_eq_right a.isLt.ne, ite_eq_right b.isLt.ne]
    simp only [Fin.lt_def] at hab
    split <;> split <;> omega
  have hlast : v (Fin.last n) = u (Fin.last n) := Fin.ext (by
    rw [val_wordProd_drop_finRange hr]
    simp [r])
  refine eq_of_isMinimalCosetRep_blockParabolicSet hv hu fun x ↦ ?_
  have hkey (w : Equiv.Perm (Fin (n + 1))) :
      (w.symm x : ℕ) < n ↔ x ≠ w (Fin.last n) := by
    rw [ne_comm, ne_eq, ← w.eq_symm_apply, Fin.ext_iff, Fin.val_last]
    have := (w.symm x).isLt
    omega
  rw [hkey, hkey, hlast]

end TauCeti
