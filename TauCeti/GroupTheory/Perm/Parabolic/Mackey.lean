/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# The middle-block exchange for two parabolic subgroups

Exchanging the middle two of four consecutive blocks gives a shuffle for the original cut
between the second and third blocks. Its inverse is a shuffle for the new cut. These are the
two minimality conditions on the representatives used in the two-block Mackey theorem.
-/

public section

namespace TauCeti

/-- The permutation changing block order from (a,b,c,d) to (a,c,b,d) is a minimal
representative for the parabolic subgroup preserving the source cut. -/
theorem isMinimalCosetRep_blockParabolicSet_finSumFinSumFinComm_trans_finCongr
    (a b c d : ℕ) :
    (permCoxeterSystem ((a + b) + (c + d))).IsMinimalCosetRep
      (blockParabolicSet (a + b) (c + d))
      ((finSumFinSumFinComm a b c d).trans (finCongr (add_add_add_comm a c b d))) := by
  rw [isMinimalCosetRep_blockParabolicSet_iff]
  constructor <;> intro x y <;>
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;>
    refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) y <;>
    intro h <;> simp [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, -Fin.val_fin_lt] at h ⊢ <;>
    omega

/-- In target coordinates the inverse of the middle-block exchange is minimal for the
parabolic subgroup preserving the target cut. -/
theorem isMinimalCosetRep_blockParabolicSet_finSumFinSumFinComm_trans_finCongr_inv
    (a b c d : ℕ) :
    (permCoxeterSystem ((a + c) + (b + d))).IsMinimalCosetRep
      (blockParabolicSet (a + c) (b + d))
      ((finCongr (add_add_add_comm a b c d)).permCongr
        ((finSumFinSumFinComm a b c d).trans (finCongr (add_add_add_comm a c b d)))⁻¹) := by
  have h : (finCongr (add_add_add_comm a b c d)).permCongr
      ((finSumFinSumFinComm a b c d).trans (finCongr (add_add_add_comm a c b d)))⁻¹ =
      (finSumFinSumFinComm a c b d).trans (finCongr (add_add_add_comm a b c d)) := by
    ext x
    simp [Equiv.Perm.inv_def, finCongr_apply]
  rw [h]
  exact isMinimalCosetRep_blockParabolicSet_finSumFinSumFinComm_trans_finCongr a c b d

end TauCeti
