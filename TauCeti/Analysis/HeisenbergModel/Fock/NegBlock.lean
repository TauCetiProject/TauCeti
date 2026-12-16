/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic

/-!
# The block of sign `−1` for the signs `(+1, −1)` on `p ⊕ q`

For the signs `+1` on `p` and `−1` on `q`, the block `u₋₋` of a matrix `u` on `p ⊕ q` on the
coordinates of sign `−1` has the determinant of the lower right block of `u`.

## Main results

* `TauCeti.Fock.det_negBlock_sumElim`: `det (negBlock (Sum.elim 1 (-1)) u) = det u₂₂`.

## References

Used in `New.Space.Splitting.realMultiplier_mul_det_div_norm_nonneg` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti.Fock

/-- For the signs `+1` on `p` and `-1` on `q`, the block `u₋₋` of a matrix `u` on `p ⊕ q` on the
coordinates of sign `-1` has the determinant of the lower right block of `u`. -/
theorem det_negBlock_sumElim {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (u : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    (negBlock (Sum.elim (1 : p → ℤˣ) (-1 : q → ℤˣ)) u).det = u.toBlocks₂₂.det := by
  -- The coordinates of sign `-1` are those of `q`.
  obtain ⟨e, he⟩ : ∃ e : q ≃ {i // Sum.elim (1 : p → ℤˣ) (-1 : q → ℤˣ) i = -1},
      ∀ i, (e i : p ⊕ q) = Sum.inr i :=
    ⟨((Equiv.subtypeEquivRight fun i ↦ by rcases i with i | i <;> simp).trans
      Equiv.sumIsRight).symm, fun i ↦ by simp⟩
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext i j
  rw [submatrix_apply, negBlock_apply, he, he]
  simp only [toBlocks₂₂, of_apply]

end TauCeti.Fock

