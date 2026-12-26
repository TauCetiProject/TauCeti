/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors.Basic

/-!
# Pairs occurring in the frame and the Bessel subgroup

For a matrix `γ` on the Bessel coordinates, a pair with leading coefficients `c` and `d` occurs at
the index `b` in the columns of the frame `f_0, …, f_ϱ` and of their images under `γ`
(`PairOccursInColumnsAt`) when `c f_b` plus earlier frame vectors equals `d γ f_b` plus earlier
images. These pairs describe the Bessel subgroup `S = TauCeti.besselS ϱ T`: an isometry lies in
`S` exactly when a pair with coefficients `1` and `1` occurs at every index. In particular an
element of `S` has norm-one pairs from the index `0`.

## Main results

* `TauCeti.mem_besselS_iff_forall_pairOccursInColumnsAt`: `S` is the set of isometries with pairs
  with coefficients `1` and `1` at every index; `TauCeti.pairOccursInColumnsAt_of_mem_besselS` and
  `TauCeti.mem_besselS_of_forall_pairOccursInColumnsAt` are its two directions.
* `TauCeti.besselNormOnePairOccursFrom_zero_of_mem_besselS`: an element of `S` has norm-one pairs
  from the index `0`.

## References

Adapted from `New.mem_besselS_of_pairOccursAt` and
`New.Filling.normOnePairOccursFrom_zero_of_mem_besselS` in
`src/New/Spanning/Unfolding/SquareExpansion.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean. There the statements are about rational points of a filling
and the source's own pair predicate; here they are stated for any commutative ring and use main's
`PairOccursInColumnsAt` and `BesselNormOnePairOccursFrom`.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {g : unitaryGroupOf (splitGram ϱ T)}

/-- If at every index of the frame a pair with leading coefficients `1` and `1` occurs in the
columns of the frame and of its image under `g`, then `g` lies in the Bessel subgroup. -/
theorem mem_besselS_of_forall_pairOccursInColumnsAt
    (h : ∀ b : Fin (ϱ + 1), PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame)ᵀ
      (((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
        besselFrame)ᵀ b (1 : R) 1) :
    g ∈ besselS ϱ T := by
  refine (mem_partialUnitriangularSubgroup_iff_frame le_rfl).2 fun b _ ↦ ?_
  -- By induction on `b`, the column `g f_b` is `f_b` at the rows that are no earlier `f_c`: the
  -- coordinate form at such a row kills the earlier columns of the frame and of its image.
  induction b using WellFoundedLT.induction with | ind b ih
  intro i hi
  have h_one (a : Fin (ϱ + 1)) (ha : a < b) :
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame a) = 0 :=
    -- The identity is block triangular for the levels, and `f_a` has a lower level than `i`.
    blockTriangular_one (b := splitLevel) (by
      rw [splitLevel_besselFrame]
      exact (Fin.lt_def.1 ha).trans_le (le_splitLevel_of_forall_inl b.is_le hi))
  have h_g (a : Fin (ϱ + 1)) (ha : a < b) :
      ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (besselFrame a) = 0 := by
    rw [ih a ha (lt_trans (Fin.lt_def.1 ha) b.isLt) i fun c hc ↦
      (Fin.lt_def.1 ha).le.trans (hi c hc), h_one a ha]
  -- The coordinate form at `i` reads off the entries of row `i`.
  have h_entry (A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (a : Fin (ϱ + 1)) :
      (LinearMap.proj i : (BesselIndex ϱ κ → R) →ₗ[R] R) ((A.submatrix id besselFrame)ᵀ a) =
        A i (besselFrame a) := by
    rw [LinearMap.proj_apply, transpose_apply, submatrix_apply, id_eq]
  have h_row := (h b).mul_apply_eq (LinearMap.proj i)
    (fun a ha ↦ (h_entry _ a).trans (h_one a ha)) (fun a ha ↦ (h_entry _ a).trans (h_g a ha))
  rw [h_entry, h_entry, one_mul, one_mul] at h_row
  exact h_row.symm

/-- An element of the Bessel subgroup has a pair with leading coefficients `1` and `1` at every
index: `f_b` plus a combination of the earlier frame vectors equals `g f_b` plus a combination of
their images under `g`. -/
theorem pairOccursInColumnsAt_of_mem_besselS (hg : g ∈ besselS ϱ T) (b : Fin (ϱ + 1)) :
    PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame)ᵀ
      (((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
        besselFrame)ᵀ b (1 : R) 1 :=
  -- The pair of `g f_b` with itself, moved to the frame.
  (pairOccursInColumnsAt_iff.2 ⟨0, 0, rfl⟩).of_sub_mem_span fun a _ ↦ by
    simpa only [Matrix.one_mul] using transpose_submatrix_mul_sub_mem_span_of_mem_besselS hg 1 a

/-- An isometry lies in the Bessel subgroup exactly when a pair with leading coefficients `1` and
`1` occurs at every index in the columns of the frame and of its image. -/
theorem mem_besselS_iff_forall_pairOccursInColumnsAt :
    g ∈ besselS ϱ T ↔ ∀ b : Fin (ϱ + 1), PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame)ᵀ
      (((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
        besselFrame)ᵀ b (1 : R) 1 :=
  ⟨pairOccursInColumnsAt_of_mem_besselS, mem_besselS_of_forall_pairOccursInColumnsAt⟩

/-- An element of the Bessel subgroup has norm-one pairs from the index `0`: for some `c` with
`c * star c = 1`, a pair with leading coefficients `c` and `1` occurs at every index. The pairs
with `c = 1` are `TauCeti.pairOccursInColumnsAt_of_mem_besselS`. -/
theorem besselNormOnePairOccursFrom_zero_of_mem_besselS (hg : g ∈ besselS ϱ T) :
    BesselNormOnePairOccursFrom 0
      ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :=
  besselNormOnePairOccursFrom_iff.2 ⟨1, by simp, fun b _ ↦
    pairOccursInColumnsAt_of_mem_besselS hg b⟩

end TauCeti
