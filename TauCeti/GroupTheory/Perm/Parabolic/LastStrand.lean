/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# Shuffles with a singleton last block

Each minimal representative of `Sₙ × S₁` in `Sₙ₊₁` is the product of an ascending
suffix of the simple transpositions.
-/

public section

namespace TauCeti

/-- An `(n,1)`-shuffle is the product of the ascending suffix beginning at the image of
the final letter. -/
theorem wordProd_drop_finRange_eq_of_isMinimalCosetRep {n : ℕ}
    {u : Equiv.Perm (Fin (n + 1))}
    (hu : (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) u) :
    (permCoxeterSystem (n + 1)).wordProd
        ((List.finRange (n + 1 - 1)).drop (u (Fin.last n))) = u := by
  let r := u (Fin.last n)
  rw [permCoxeterSystem_wordProd_drop_finRange r]
  have hr := Fin.le_last r
  refine eq_of_isMinimalCosetRep_blockParabolicSet_apply_last ?_ hu (Fin.cycleIcc_of_last hr)
  refine isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨?_,
    fun a b hab ↦ (not_lt_of_ge (Subsingleton.elim a b).ge hab).elim⟩
  have hmono : StrictMono (Fin.cycleIcc r (Fin.last n) ∘ (Fin.last n).succAbove) := by
    rw [Fin.cycleIcc_comp_succAbove _ _ hr]
    exact Fin.strictMono_succAbove _
  rwa [Fin.succAbove_last] at hmono

end TauCeti
