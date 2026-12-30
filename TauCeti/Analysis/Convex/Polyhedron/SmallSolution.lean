/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex
import TauCeti.Analysis.Convex.Polyhedron.LinearProgram
import TauCeti.Data.Fintype.Lattice
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Small positive integer solutions of strict linear inequalities

Let `A` be an integer matrix with `n` columns, whose entries are at most `K` in absolute value. If
the system `A x > 0`, `x > 0` has a solution over some linearly ordered field, then it has a
solution in integers between `1` and `n! · max(K, 1)ⁿ⁻¹` (`Matrix.exists_pos_mulVec_pos_le`). The
number of rows does not matter, and may be infinite, since only finitely many rows are different.

The proof is the vertex argument of linear programming, for finitely many rows. After scaling, the
solution satisfies `A x ≥ 1` and `x ≥ 1`. The polyhedron of these inequalities has a vertex `z`, at
which `n` inequalities with a nonsingular integer matrix `D` are equalities. By Cramer's rule
`|det D| • z` is an integer vector whose entries are, up to sign, the determinants of `D` with one
column replaced by `1`.

## Main results

* `Matrix.exists_pos_mulVec_pos_le`: small positive integer solutions of `A x > 0`.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §3.2 and Corollary 3.2b
  (vertices of polyhedra and the size of their coordinates).
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
  `POLY/Groebner/SmallWeight.lean`: the statement is adapted from
  `POLY.Int.exists_dotProduct_pos_abs_le`; the vertex is obtained here from the theory of
  polyhedra instead.
-/

public section

open scoped Nat

namespace Matrix

variable {ι σ 𝕜 : Type*} [Fintype σ] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- If `R x ≥ 1` has a solution, for an integer matrix `R` among whose rows are the unit vectors,
then it has a solution `z` with `n` equalities whose integer matrix `D` is nonsingular. -/
private theorem exists_one_le_mulVec_and_det_ne_zero [Finite ι] [DecidableEq σ] {A : Matrix ι σ ℤ}
    {x : σ → 𝕜} (hx : ∀ i, 1 ≤ ((fromRows A (1 : Matrix σ σ ℤ)).map (Int.cast : ℤ → 𝕜) *ᵥ x) i) :
    ∃ (z : σ → 𝕜) (ρ : σ → ι ⊕ σ),
      (∀ i, 1 ≤ ((fromRows A (1 : Matrix σ σ ℤ)).map (Int.cast : ℤ → 𝕜) *ᵥ z) i) ∧
      (∀ k, ((fromRows A (1 : Matrix σ σ ℤ)).map (Int.cast : ℤ → 𝕜) *ᵥ z) (ρ k) = 1) ∧
      ((fromRows A (1 : Matrix σ σ ℤ)).submatrix ρ id).det ≠ 0 := by
  set R : Matrix (ι ⊕ σ) σ 𝕜 := (fromRows A (1 : Matrix σ σ ℤ)).map (Int.cast : ℤ → 𝕜)
  have hunit (u : σ → 𝕜) (j : σ) : (R *ᵥ u) (.inr j) = u j := by
    simp [R, mulVec, dotProduct, Matrix.one_apply]
  -- The extra inequality `∑ j, u j ≤ ∑ j, x j + 1` makes the polyhedron bounded.
  let M : Matrix ((ι ⊕ σ) ⊕ Unit) σ 𝕜 := fromRows (-R) (of fun _ _ ↦ 1)
  let r : (ι ⊕ σ) ⊕ Unit → 𝕜 := Sum.elim (fun _ ↦ -1) fun _ ↦ ∑ j, x j + 1
  have hM (u : σ → 𝕜) (i) : (M *ᵥ u) (.inl i) = -(R *ᵥ u) i := by
    simp [M, fromRows_mulVec, neg_mulVec]
  have hM' (u : σ → 𝕜) (i) : (M *ᵥ u) (.inr i) = ∑ j, u j := by
    simp [M, mulVec, dotProduct]
  have hbdd (u : σ → 𝕜) (hu : M *ᵥ u ≤ 0) : u = 0 := by
    have h0 (j) : 0 ≤ u j := by simpa [hM, hunit] using hu (.inl (.inr j))
    have hs : ∑ j, u j ≤ 0 := by simpa [hM'] using hu (.inr ())
    exact funext fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h0 j).1
      (hs.antisymm (Finset.sum_nonneg fun j _ ↦ h0 j)) j (Finset.mem_univ j)
  have hxr : M *ᵥ x ≤ r := by
    rintro (i | i)
    · simpa [hM, r] using hx i
    · simp [hM', r]
  -- A vertex with at most the coordinate sum of `x`; there the extra inequality is strict.
  obtain ⟨z, hz, hzx⟩ := exists_mem_extremePoints_dotProduct_le hbdd (fun _ ↦ -1) hxr
  have hsum : ∑ j, z j ≤ ∑ j, x j := by simpa [dotProduct] using hzx
  obtain ⟨e, he, hdet⟩ := exists_det_submatrix_ne_zero_of_mem_extremePoints hz
  have hinl (k : σ) : ∃ i, e k = .inl i := by
    rcases hk : e k with i | i
    · exact ⟨i, rfl⟩
    · have := he k
      rw [hk, hM'] at this
      simp only [r, Sum.elim_inr] at this
      linarith
  choose ρ hρ using hinl
  refine ⟨z, ρ, fun i ↦ by simpa [hM, r] using hz.1 (.inl i), fun k ↦ ?_, ?_⟩
  · simpa [hρ, hM, r] using he k
  · have hneg : M.submatrix e id = -R.submatrix ρ id := by
      ext k j
      simp [M, hρ]
    rw [hneg, det_neg] at hdet
    exact det_submatrix_ne_zero_of_map (Int.castRingHom 𝕜) (right_ne_zero_of_mul hdet)

/-- The case of finitely many rows of `Matrix.exists_pos_mulVec_pos_le`. -/
private theorem exists_pos_mulVec_pos_le_of_finite [Finite ι] {A : Matrix ι σ ℤ} {K : ℤ}
    (hA : ∀ i j, |A i j| ≤ K) {x : σ → 𝕜} (hx : ∀ j, 0 < x j)
    (hAx : ∀ i, 0 < (A.map (Int.cast : ℤ → 𝕜) *ᵥ x) i) :
    ∃ y : σ → ℤ, (∀ j, 0 < y j) ∧ (∀ i, 0 < (A *ᵥ y) i) ∧
      ∀ j, y j ≤ (Fintype.card σ)! * max K 1 ^ (Fintype.card σ - 1) := by
  classical
  set R := fromRows A (1 : Matrix σ σ ℤ)
  -- Scale `x` so that all the inequalities hold with right-hand side `1`.
  obtain ⟨δ, hδ, hle⟩ := TauCeti.Finite.exists_pos_forall_le_of_pos
    (Sum.elim (A.map (Int.cast : ℤ → 𝕜) *ᵥ x) x)
  have hR (u : σ → 𝕜) :
      R.map (Int.cast : ℤ → 𝕜) *ᵥ u = Sum.elim (A.map (Int.cast : ℤ → 𝕜) *ᵥ u) u := by
    ext (i | j) <;> simp [R, mulVec, dotProduct, Matrix.one_apply]
  obtain ⟨z, ρ, hz, hρ, hdet⟩ := exists_one_le_mulVec_and_det_ne_zero (A := A) (x := δ⁻¹ • x) <| by
    intro i
    rw [mulVec_smul, hR, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, one_le_div hδ]
    refine hle i ?_
    rcases i with i | j
    exacts [hAx i, hx j]
  rw [hR] at hz hρ
  set D := R.submatrix ρ id
  -- By Cramer's rule `|det D| • z` is the integer vector of the absolute values of minors.
  have hDz : D.map (Int.castRingHom 𝕜) *ᵥ z = Int.castRingHom 𝕜 ∘ (1 : σ → ℤ) := by
    ext k
    simpa [D, ← hR, mulVec, dotProduct] using hρ k
  have hcramer (j : σ) : (cramer D 1 j : 𝕜) = D.det * z j := by
    rw [cramer_eq_adjugate_mulVec, ← Int.coe_castRingHom, RingHom.map_mulVec, ← hDz, mulVec_mulVec,
      ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, adjugate_mul,
      smul_mulVec, one_mulVec, ← RingHom.map_det, Pi.smul_apply, smul_eq_mul]
  have hzpos (j : σ) : 0 < z j := one_pos.trans_le (hz (.inr j))
  have hy (j : σ) : ((|cramer D 1 j| : ℤ) : 𝕜) = |(D.det : 𝕜)| * z j := by
    rw [Int.cast_abs, hcramer, abs_mul, abs_of_pos (hzpos j)]
  have hdet' : 0 < |(D.det : 𝕜)| := abs_pos.2 (Int.cast_ne_zero.2 hdet)
  refine ⟨fun j ↦ |cramer D 1 j|, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← Int.cast_pos (R := 𝕜), hy]
    exact mul_pos hdet' (hzpos j)
  · rw [← Int.cast_pos (R := 𝕜)]
    have hcast : ((A *ᵥ fun j ↦ |cramer D 1 j|) i : 𝕜) =
        |(D.det : 𝕜)| * (A.map (Int.cast : ℤ → 𝕜) *ᵥ z) i := by
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hy, map_apply, Finset.mul_sum,
        mul_left_comm]
    rw [hcast]
    exact mul_pos hdet' (one_pos.trans_le (hz (.inl i)))
  · have hD (k j) : |D k j| ≤ max K 1 := by
      rcases hk : ρ k with i | i
      · simpa [D, R, hk] using .inl (hA i j)
      · by_cases hij : i = j <;> simp [D, R, hk, hij]
    simpa using abv_cramer_apply_le (abv := AbsoluteValue.abs) (b := 1) (M' := 1) hD (by simp) j

/-- **Small positive integer solutions.** Let `A` be an integer matrix with `n` columns and entries
at most `K` in absolute value. If some vector `x` over a linearly ordered field satisfies `x > 0`
and `A x > 0` in every coordinate, then so does an integer vector with entries at most
`n! · max(K, 1)ⁿ⁻¹`. -/
theorem exists_pos_mulVec_pos_le {A : Matrix ι σ ℤ} {K : ℤ} (hA : ∀ i j, |A i j| ≤ K)
    {x : σ → 𝕜} (hx : ∀ j, 0 < x j) (hAx : ∀ i, 0 < (A.map (Int.cast : ℤ → 𝕜) *ᵥ x) i) :
    ∃ y : σ → ℤ, (∀ j, 0 < y j) ∧ (∀ i, 0 < (A *ᵥ y) i) ∧
      ∀ j, y j ≤ (Fintype.card σ)! * max K 1 ^ (Fintype.card σ - 1) := by
  -- Only finitely many rows are different, since their entries are bounded.
  have hfin : (Set.range A.row).Finite := by
    refine (Set.Finite.pi' fun _ : σ ↦ Set.finite_Icc (-K) K).subset ?_
    rintro _ ⟨i, rfl⟩
    exact fun j ↦ abs_le.1 (hA i j)
  have := hfin.to_subtype
  obtain ⟨y, hy, hAy, hyK⟩ := exists_pos_mulVec_pos_le_of_finite
    (A := of fun r : Set.range A.row ↦ r.val) (K := K) (x := x)
    (by rintro ⟨_, i, rfl⟩; exact hA i) hx (by rintro ⟨_, i, rfl⟩; exact hAx i)
  exact ⟨y, hy, fun i ↦ hAy ⟨_, i, rfl⟩, hyK⟩

end Matrix
