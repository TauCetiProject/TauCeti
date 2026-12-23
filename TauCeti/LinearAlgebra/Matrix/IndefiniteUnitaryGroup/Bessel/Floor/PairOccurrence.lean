/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors

/-!
# Pairs occurring in the frame and the Bessel subgroup

For a matrix `γ` on the Bessel coordinates, a pair with leading coefficients `c` and `d` occurs at
the index `b` in the columns of the frame `f_0, …, f_ϱ` and of their images under `γ`
(`PairOccursInColumnsAt`) when `c f_b` plus earlier frame vectors equals `d γ f_b` plus earlier
images. These pairs describe the Bessel subgroup `S = TauCeti.besselS ϱ T`: an element of `S` has
pairs with coefficients `1` and `1` at every index, and an isometry with such pairs lies in `S`.

## Main results

* `TauCeti.pairOccursInColumnsAt_besselFrame_iff`: the pair condition row by row.
* `TauCeti.apply_besselFrame_eq_mul_of_pairOccursInColumnsAt`: the leading coefficient is an entry
  of `γ`.
* `TauCeti.mem_besselS_of_forall_pairOccursInColumnsAt`,
  `TauCeti.besselNormOnePairOccursFrom_zero_of_mem_besselS`: `S` is the set of isometries with
  pairs with coefficients `1` and `1` at every index.
* `TauCeti.mul_mul_apply_besselFrame`: a matrix whose frame columns are unitriangular keeps them
  under multiplication by matrices fixing the frame.

## References

Adapted from `New.PairOccursAt.frameImage_mul_eq`, `New.mem_besselS_of_pairOccursAt`,
`New.PairOccursAt.apply_besselFrame_zero`, `New.Filling.normOnePairOccursFrom_zero_of_mem_besselS`,
the frame-column steps of `New.Filling.translateByClassReps_mem_besselS` in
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

variable {R : Type*} [CommRing R] {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

/-- A pair with leading coefficients `c` and `d` occurs at the index `b` in the columns of the
frame and of its image under `γ` exactly when, for some coefficients `x` and `y`, the two
combinations agree row by row. -/
theorem pairOccursInColumnsAt_besselFrame_iff
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} {b : Fin (ϱ + 1)} {c d : R} :
    PairOccursInColumnsAt ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
      besselFrame)ᵀ (γ.submatrix id besselFrame)ᵀ b c d ↔
      ∃ x y : Fin (ϱ + 1) → R, ∀ i,
        ∑ a ∈ Finset.Iio b, x a * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
            (besselFrame a) + c * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
            (besselFrame b) =
          ∑ a ∈ Finset.Iio b, y a * γ i (besselFrame a) + d * γ i (besselFrame b) := by
  refine pairOccursInColumnsAt_iff.trans <| exists₂_congr fun x y ↦
    funext_iff.trans (forall_congr' fun i ↦ ?_)
  simp [Finset.sum_apply, Matrix.one_apply, @eq_comm _ i]

/-- Let a pair with leading coefficients `c` and `1` occur at the index `b` in the columns of the
frame and of its image under `γ`. If row `i` of both vanishes at the earlier frame vectors, then the
entry of `γ` at row `i` and column `f_b` is `c` times that of the identity. -/
theorem apply_besselFrame_eq_mul_of_pairOccursInColumnsAt
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} {b : Fin (ϱ + 1)} {c : R}
    (h : PairOccursInColumnsAt ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
      besselFrame)ᵀ (γ.submatrix id besselFrame)ᵀ b c 1)
    {i : BesselIndex ϱ κ}
    (h_one : ∀ a < b, (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame a) = 0)
    (h_γ : ∀ a < b, γ i (besselFrame a) = 0) :
    γ i (besselFrame b) =
      c * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame b) := by
  obtain ⟨x, y, hxy⟩ := pairOccursInColumnsAt_besselFrame_iff.1 h
  have h_row := hxy i
  rw [one_mul, Finset.sum_eq_zero fun a ha ↦ by rw [h_one a (Finset.mem_Iio.1 ha), mul_zero],
    Finset.sum_eq_zero fun a ha ↦ by rw [h_γ a (Finset.mem_Iio.1 ha), mul_zero], zero_add,
    zero_add] at h_row
  exact h_row.symm

/-- A row `i` that is no frame vector `f_c` with `c < b` is a zero row of the frame below `b`. -/
theorem one_apply_besselFrame_eq_zero_of_lt {b : Fin (ϱ + 1)} {i : BesselIndex ϱ κ}
    (hi : ∀ c : Fin ϱ, i = .inl c → (b : ℕ) ≤ c) {a : Fin (ϱ + 1)} (ha : a < b) :
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame a) = 0 := by
  refine one_apply_ne fun h ↦ ?_
  have ha' : (a : ℕ) < ϱ := lt_of_lt_of_le ha (Nat.lt_succ_iff.1 b.isLt)
  rw [besselFrame_eq_inl ha'] at h
  exact (not_le.2 (Fin.lt_def.1 ha)) (hi _ h)

variable [StarRing R] [Fintype κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- If at every index of the frame a pair with leading coefficients `1` and `1` occurs in the
columns of the frame and of its image under `g`, then `g` lies in the Bessel subgroup. -/
theorem mem_besselS_of_forall_pairOccursInColumnsAt {g : unitaryGroupOf (splitGram ϱ T)}
    (h : ∀ b : Fin (ϱ + 1), PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame)ᵀ
      (((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
        besselFrame)ᵀ b (1 : R) 1) :
    g ∈ besselS ϱ T := by
  refine (mem_partialUnitriangularSubgroup_iff_frame le_rfl).2 fun b _ ↦ ?_
  -- By induction on `b`, the column `g f_b` is `f_b` at the rows that are no earlier `f_c`.
  induction b using WellFoundedLT.induction with | ind b ih
  intro i hi
  have h_one (a : Fin (ϱ + 1)) (ha : a < b) :
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame a) = 0 :=
    one_apply_besselFrame_eq_zero_of_lt hi ha
  rw [apply_besselFrame_eq_mul_of_pairOccursInColumnsAt
    (γ := ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) (h b)
    h_one fun a ha ↦ ?_, one_mul]
  rw [ih a ha (lt_trans (Fin.lt_def.1 ha) b.isLt) i fun c hc ↦
    (Fin.lt_def.1 ha).le.trans (hi c hc), h_one a ha]

/-- An element of the Bessel subgroup has norm-one pairs from the index `0`, with leading
coefficients `1` and `1`: its image of `f_b` is `f_b` plus a combination of the earlier frame
vectors. -/
theorem besselNormOnePairOccursFrom_zero_of_mem_besselS {g : unitaryGroupOf (splitGram ϱ T)}
    (hg : g ∈ besselS ϱ T) :
    BesselNormOnePairOccursFrom 0
      ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  -- The pair of `g f_b` with itself, moved to the frame: `g f_a - f_a` lies in the span of the
  -- earlier frame vectors.
  refine besselNormOnePairOccursFrom_iff.2 ⟨1, by simp, fun b _ ↦
    (pairOccursInColumnsAt_iff.2 ⟨0, 0, rfl⟩).of_sub_mem_span fun a _ ↦ ?_⟩
  simpa only [Matrix.one_mul] using transpose_submatrix_mul_sub_mem_span_of_mem_besselS hg 1 a

section FrameColumns

omit [StarRing R] [Fintype κ]

/-- Let `A` and `P` fix the frame vectors. If the columns `f_b` of `M` agree with those of the
identity off the earlier frame rows, then `A M P` has the same columns `f_b` as `M`. -/
theorem mul_mul_apply_besselFrame {A M P : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    [Fintype κ]
    (hA : ∀ c i, A i (besselFrame c) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
      (besselFrame c))
    (hP : ∀ c i, P i (besselFrame c) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
      (besselFrame c))
    (hM : ∀ (b : Fin (ϱ + 1)) (i : BesselIndex ϱ κ), (∀ c : Fin ϱ, i = .inl c → (b : ℕ) ≤ c) →
      M i (besselFrame b) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame b))
    (b : Fin (ϱ + 1)) (i : BesselIndex ϱ κ) :
    (A * M * P) i (besselFrame b) = M i (besselFrame b) := by
  -- The columns `f` of a product are computed through the frame block of its right factor.
  have hM' (k : BesselIndex ϱ κ) (c : Fin (ϱ + 1)) (hk : ∀ a, besselFrame a = k → c ≤ a) :
      M k (besselFrame c) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (besselFrame c) :=
    hM c k fun d hd ↦ Fin.le_def.1 (hk d.castSucc (by rw [besselFrame_castSucc, hd]))
  have hA' : A.submatrix id besselFrame =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame :=
    Matrix.ext fun j c ↦ hA c j
  have hP' : P.submatrix besselFrame besselFrame = 1 := by
    ext a c
    simp [hP, Matrix.one_apply, besselFrame_injective.eq_iff]
  have h : (A * M * P).submatrix id besselFrame = M.submatrix id besselFrame := by
    rw [submatrix_mul_of_apply_eq_one_apply _ _ _ besselFrame_injective fun k c _ ↦ hP c k, hP',
      Matrix.mul_one, submatrix_mul_of_apply_eq_one_apply _ _ _ besselFrame_injective hM', hA',
      ← submatrix_mul_of_apply_eq_one_apply _ _ _ besselFrame_injective hM', Matrix.one_mul]
  exact congrFun (congrFun h i) b

end FrameColumns

end TauCeti
