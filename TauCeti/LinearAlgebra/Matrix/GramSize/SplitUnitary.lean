/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Inverse
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel

/-!
# Inverse sizes from dual columns of split isometries

For a split isometry that is unitriangular for the flag of the first `l` isotropic vectors,
only the columns at the first `l` dual basis vectors are needed to control its inverse.
The isometry identity bounds the first `l` rows of the inverse. In the other rows only
columns of the original matrix in strictly higher blocks enter back substitution.

This is the inverse estimate used when removing a unipotent shear from a frame representative,
cf. `New.Floors.Size.hasMatrixSize_inv_of_mem_unipotentBelow` in
`grh/src/New/Spanning/Frames/TwoGauges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Matrix Finset

namespace TauCeti.GramSize

/-- For the flag of the first `l` hyperbolic pairs, the blocks consist of the first `l`
isotropic basis vectors, one central block, and the first `l` dual vectors in reverse order.
If an isometry is unitriangular for these blocks and its first `l` dual columns have size `c`,
its inverse has size `l * (c + 2)`. The middle form need not be invertible. -/
theorem inv_mem_matsOfSize_of_splitUnitriangular {A μ : Type*}
    [CommRing A] [StarRing A] [Fintype μ] [DecidableEq μ] {r l c : ℕ} {T : Matrix μ μ A}
    {S : GramSize (splitGram r T)} {M : Matrix (SplitIndex r μ) (SplitIndex r μ) A}
    (hiso : Mᴴ * splitGram r T * M = splitGram r T)
    (hM : M.BlockUnitriangular
      (Sum.elim (fun a : Fin r ↦ min (a : ℕ) l)
        (Sum.elim (fun _ : μ ↦ l) (fun a : Fin r ↦ 2 * l - min (a : ℕ) l))))
    (hcol : ∀ a : Fin r, (a : ℕ) < l → ∀ i, M i (.inr (.inr a)) ∈ S.ofSize c) :
    M⁻¹ ∈ S.matsOfSize (l * (c + 2)) := by
  let b : SplitIndex r μ → ℕ := Sum.elim (fun a ↦ min (a : ℕ) l)
    (Sum.elim (fun _ ↦ l) (fun a ↦ 2 * l - min (a : ℕ) l))
  have hb : M.BlockUnitriangular b := hM
  have hunit : IsUnit M.det := by simp [hb.det_eq_one]
  have hswap : Mᴴ * splitGram r T = splitGram r T * M⁻¹ := by
    rw [← Matrix.mul_nonsing_inv_cancel_right M (Mᴴ * splitGram r T) hunit, hiso]
  refine S.mem_matsOfSize.mpr fun i j ↦ ?_
  by_cases hi : b i < l
  · obtain ⟨a, ha, rfl⟩ : ∃ a : Fin r, (a : ℕ) < l ∧ i = .inl a := by
      cases i with
      | inl a => exact ⟨a, by simpa [b] using hi, rfl⟩
      | inr ij =>
        cases ij with
        | inl k => exact (lt_irrefl l hi).elim
        | inr k => simp [b] at hi; omega
    have hrow : (Mᴴ * splitGram r T) (.inr (.inr a)) j = M⁻¹ (.inl a) j := by
      rw [hswap, Matrix.mul_apply]
      simp [Fintype.sum_sum_type, Matrix.one_apply, ite_mul]
    rw [← hrow, Matrix.mul_apply]
    refine S.mem_of_le (S.sum_mem (i := c + 1) univ _ (by simp) (fun k _ ↦ ?_)) ?_
    · rw [Matrix.conjTranspose_apply]
      exact S.mul_mem (S.star_mem_iff.mpr (hcol a ha k)) (S.gram_mem k j)
    · exact Nat.le_mul_of_pos_left _ (by omega)
  · have hcol' (k : SplitIndex r μ) (hk : l < b k) (a : SplitIndex r μ) :
        M a k ∈ S.ofSize c := by
      rcases k with k | k | k
      · exact False.elim (Nat.not_lt_of_ge (min_le_right _ _) hk)
      · exact False.elim (Nat.lt_irrefl _ hk)
      · apply hcol k _ a
        simp [b] at hk
        omega
    refine S.mem_of_le (inv_apply_mem_ofSize_of_blockUnitriangular hb i j
      (fun a k hia hak _ ↦ hcol' k ((le_of_not_gt hi).trans_lt (hia.trans_lt hak)) a)) ?_
    have hj : b j ≤ 2 * l := by rcases j with j | j | j <;> simp [b] <;> omega
    exact Nat.mul_le_mul (by omega) (by omega)

end TauCeti.GramSize
