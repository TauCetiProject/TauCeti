/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Triangular matrices with a prescribed kernel of the reduction

Let `R` be a local ring with residue field `k` and `ϖ` a non-unit of `R`. Every subspace `U` of
`kⁿ` is the kernel of the reduction of a matrix `D uᵀ`, where `D` is diagonal with entries `ϖ` and
`1`, and `u` is upper unitriangular over `R`. The entries `ϖ` of `D` are at the *leading positions*
of `U`: the indices of the first nonzero coordinates of the nonzero vectors of `U`. These are the
images under `i ↦ n - 1 - i` of the pivots `Module.Basis.flagPivots` of `U` for the standard basis
in reverse order, since those pivots are the positions of last nonzero coordinates.

The matrix `u` is written down from the reduced echelon basis `(w_s)` of `U`: a vector `v` lies in
`U` exactly when `v_i = ∑ s, v_s (w_s)_i` for every `i` which is not a leading position, and these
equations are the rows of the reduction of `uᵀ` at those `i`.

## Main results

* `Matrix.exists_upperUnitriangularGroup_residueKer_diagonal_mul_transpose_eq`: the statement above.

## References

* W. Fulton, *Young tableaux*, London Mathematical Society Student Texts 35, Cambridge University
  Press (1997), §9.4.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., Oxford (1995),
  Chapter V, §2.
-/

public section

open Module IsLocalRing TauCeti

namespace Matrix

variable {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}

/-- **Triangular representatives of subspaces of the residue space.** Let `ϖ` be a non-unit of a
local ring `R` with residue field `k`. Every subspace `U` of `kⁿ` is the kernel of the reduction of
`D uᵀ` for an upper unitriangular matrix `u` over `R`, where `D` is the diagonal matrix with entry
`ϖ` at the positions of the first nonzero coordinates of vectors of `U`, and `1` elsewhere. -/
theorem exists_upperUnitriangularGroup_residueKer_diagonal_mul_transpose_eq {ϖ : R}
    (hϖ : ¬IsUnit ϖ) (U : Submodule (ResidueField R) (Fin n → ResidueField R)) :
    ∃ u : upperUnitriangularGroup (Fin n) R,
      (diagonal (fun i : Fin n ↦ if i.rev ∈ ((Pi.basisFun (ResidueField R) (Fin n)).reindex
          Fin.revPerm).flagPivots U then ϖ else 1) *
        ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ).residueKer = U := by
  set b := (Pi.basisFun (ResidueField R) (Fin n)).reindex Fin.revPerm
  set P := b.flagPivots U
  have hrepr (v : Fin n → ResidueField R) (i : Fin n) : b.repr v i.rev = v i := by simp [b]
  let lift : ResidueField R → R := Function.surjInv residue_surjective
  have hlift (a) : residue R (lift a) = a := Function.surjInv_eq residue_surjective a
  let u := upperUnitriangularOfEntries fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
    lift (-(b.flagEchelon U p.val.1.rev p.val.2))
  -- the reduction of `uᵀ` takes `v` to `v_i - ∑ p ∈ P, v_p (w_p)_i` at `i.rev ∉ P`
  have hu (v) {i : Fin n} (hi : i.rev ∉ P) :
      ∑ a, residue R (((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a i) * v a =
        v i - ∑ p ∈ P, b.repr v p * b.repr (b.flagEchelon U p) i.rev := by
    have hterm (a : Fin n) :
        residue R (((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a i) * v a =
          (if a = i then v a else 0) - b.repr v a.rev * b.flagEchelon U a.rev i := by
      rw [coe_upperUnitriangularOfEntries_apply, unitDiagonalMatrixOfEntries_apply, hrepr]
      rcases lt_trichotomy a i with h | rfl | h
      · rw [ite_eq_right h.ne, dite_eq_left h, ite_eq_right h.ne, hlift]
        ring
      · simp [Basis.flagEchelon_of_notMem hi]
      · have h0 : b.flagEchelon U a.rev i = 0 := by
          rw [← hrepr (b.flagEchelon U a.rev)]
          exact b.mem_flag_iff_repr_eq_zero.mp (b.flagEchelon_mem_flag U a.rev) _
            (Fin.succ_le_castSucc_iff.mpr (Fin.rev_lt_rev.mpr h))
        rw [ite_eq_right h.ne', dite_eq_right h.not_gt, ite_eq_right h.ne', h0]
        simp
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
    congr 1
    refine (Equiv.sum_comp Fin.revPerm fun p ↦ b.repr v p * b.flagEchelon U p i).trans ?_
    rw [← Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ by
      rw [Basis.flagEchelon_of_notMem hp, Pi.zero_apply, mul_zero]]
    simp only [hrepr]
  refine ⟨u, Submodule.ext fun v ↦ ?_⟩
  rw [mem_residueKer, funext_iff, Basis.mem_iff_forall_repr_eq_sum_flagEchelon (b := b),
    ← Fin.revPerm.forall_congr_right]
  refine forall_congr' fun i ↦ ?_
  simp only [mulVec, dotProduct, map_apply, diagonal_mul, transpose_apply, map_mul, mul_assoc,
    ← Finset.mul_sum, Pi.zero_apply, Fin.revPerm_apply]
  by_cases hi : i ∈ P
  · simp [show i ∈ b.flagPivots U from hi, hi, hϖ]
  · have hvi := hrepr v i.rev
    rw [Fin.rev_rev] at hvi
    simp [show i ∉ b.flagPivots U from hi, hu v (i := i.rev) (by rwa [Fin.rev_rev]), hvi,
      sub_eq_zero, P]

end Matrix
