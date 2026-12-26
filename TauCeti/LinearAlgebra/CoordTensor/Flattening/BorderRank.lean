/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.BorderRank
public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Flattening ranks as lower bounds for border rank

Over a field, `TauCeti.CoordTensor.flatRank_le_borderRank` bounds every flattening rank
by the border rank when the set of all parties is finite and nonempty. The bound includes
the empty and full cuts. With no parties the scalar `1/2` over `ℚ` has flattening rank one
but no approximate decomposition, so its border rank is zero.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), Lemma 7.1(2), p. 29, for the lower bound from independent slices.
-/

public section

namespace TauCeti.CoordTensor

variable {F ι : Type*}

/-- For a tensor over a field with a finite nonempty set of parties, the rank of every
flattening is at most the border rank. -/
theorem flatRank_le_borderRank [Field F] [Fintype ι] [Nonempty ι] (t : CoordTensor F ι)
    (S : Finset ι) [DecidablePred (· ∈ S)] : t.flatRank S ≤ t.borderRank := by
  rw [flatRank_def]
  obtain ⟨r, c, hd⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
    (le_refl (t.flattening S).rank)
  -- Pair row i with column i to supply the single tuple family used by the minor bound.
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p))
  let x (i : Fin (t.flattening S).rank) := e.symm (r i, c i)
  refine (Fintype.card_fin _).symm.trans_le (t.card_le_borderRank_of_det_ne_zero (· ∈ S) x ?_)
  have hsplit (i : Fin (t.flattening S).rank) : e (x i) = (r i, c i) := by
    simp only [x, e.apply_symm_apply]
  simp only [e, Equiv.piEquivPiSubtypeProd_apply, Prod.mk.injEq] at hsplit
  have hr : (fun i (p : {p // p ∈ S}) => x i p) = r :=
    funext fun i => (hsplit i).1
  have hc : (fun i (p : {p // p ∉ S}) => x i p) = c :=
    funext fun i => (hsplit i).2
  rw [← submatrix_flattening, hr, hc]
  exact hd

end TauCeti.CoordTensor
