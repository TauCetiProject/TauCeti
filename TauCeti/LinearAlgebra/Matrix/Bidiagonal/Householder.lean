/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Bidiagonal
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Reflector

/-!
# Golub–Kahan bidiagonalization

`Matrix.exists_householder_isUpperBidiagonal` reduces a rectangular matrix `A` over `ℝ` or `ℂ`
to upper bidiagonal form `Pᴴ * A * Q` by products of Householder reflectors. For a matrix with
at least as many rows as columns, `Matrix.IsUpperBidiagonal.spec` then identifies a square
bidiagonal matrix with the singular values of `A`.

At step `k` the left reflector clears column `k` below the diagonal. The right reflector clears
row `k` beyond the superdiagonal by acting on column `k` of the adjoint. Both operations use
`Matrix.unitaryGroupOf.exists_reflection_mulVec_eq_add_single` on a tail of a column, as in
`Matrix.exists_householder_isUpperHessenberg`. The two tails start one coordinate apart, so the
right reflector fixes the column just reduced.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 31, p. 236.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §6.7, pp. 436–437.
-/

open scoped Matrix

namespace Matrix

open unitaryGroupOf

variable {m n k d e : ℕ}

/-- The first `k` columns are zero below the `d`-th subdiagonal. We use `d = 0` on the matrix
and `d = 1` on its adjoint. -/
private def ReducedColumns {R : Type*} [Zero R] (B : Matrix (Fin m) (Fin n) R) (k d : ℕ) : Prop :=
  ∀ i j, j.val < k → j.val + d < i.val → B i j = 0

section Products

variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]

/-- The accumulated factor on one side, with the support of each direction recorded. -/
private def ReflectorProduct (P : Matrix (Fin m) (Fin m) 𝕜) (k d : ℕ) : Prop :=
  P ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
    ∃ v : Fin k → Fin m → 𝕜, (∀ j i, i.val < j.val + d → v j i = 0) ∧
      P = (List.ofFn fun j ↦ ((reflection (isHermitian_one (α := 𝕜)) (v j) :
        GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)).prod

private theorem reflectorProduct_one :
    ReflectorProduct (1 : Matrix (Fin m) (Fin m) 𝕜) 0 d :=
  ⟨one_mem _, Fin.elim0, fun j ↦ j.elim0, by simp⟩

private theorem ReflectorProduct.snoc {P : Matrix (Fin m) (Fin m) 𝕜}
    (hP : ReflectorProduct P k d) {w : Fin m → 𝕜} (hw : ∀ i, i.val < k + d → w i = 0) :
    ReflectorProduct (P * ((reflection (isHermitian_one (α := 𝕜)) w :
      GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)) (k + 1) d := by
  obtain ⟨hU, v, hv, rfl⟩ := hP
  refine ⟨mul_mem hU (val_reflection_one_mem_unitary w), Fin.snoc v w, ?_, ?_⟩
  · intro j i hij
    induction j using Fin.lastCases with
    | last => simpa using hw i (by simpa using hij)
    | cast j => simpa using hv j i (by simpa using hij)
  · simp only [List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]

end Products

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A left step extends the reduced columns and preserves the zeros in the first `k + d`
rows. Applying this to the adjoint gives the right step with rows and columns exchanged. -/
private theorem exists_reflector_mul_reducedColumns {B : Matrix (Fin m) (Fin n) 𝕜}
    {P : Matrix (Fin m) (Fin m) 𝕜} (hP : ReflectorProduct P k d)
    (hc : ReducedColumns B k d) (hr : ReducedColumns Bᴴ (k + d) e) :
    ∃ H : Matrix (Fin m) (Fin m) 𝕜, ReflectorProduct (P * H) (k + 1) d ∧
      ReducedColumns (Hᴴ * B) (k + 1) d ∧ ReducedColumns (Hᴴ * B)ᴴ (k + d) e := by
  by_cases h : k < n ∧ k + d < m
  swap
  · -- Outside the rectangle we can append the identity reflector.
    refine ⟨1, ?_, ?_, by simpa using hr⟩
    · simpa using hP.snoc (w := 0) (fun _ _ ↦ rfl)
    · rw [conjTranspose_one, Matrix.one_mul]
      exact fun i j hj hij ↦ hc i j (by omega) hij
  obtain ⟨w, γ, hw, hcol, -⟩ := exists_reflection_mulVec_eq_add_single (B.col ⟨k, h.1⟩)
    (s := Finset.univ.filter fun i : Fin m ↦ k + d ≤ i.val) (i₀ := ⟨k + d, h.2⟩) (by simp)
  have hs (i : Fin m) (hi : i.val < k + d) : w i = 0 := hw i (by simpa using hi)
  refine ⟨_, hP.snoc hs, ?_, ?_⟩
  · intro i j hj hij
    rw [conjTranspose_val_reflection_one, ← col_apply (_ * B) j i, col_mul_eq_mulVec_col]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · -- Earlier columns have disjoint support from the new direction.
      rw [reflection_one_mulVec_eq_self fun l ↦ ?_, col_apply]
      · exact hc i j hj hij
      · by_cases hl : l.val < k + d
        · exact Or.inl (hs l hl)
        · exact Or.inr (hc l j hj (by omega))
    · have hi : k + d < i.val := by omega
      have hne : i ≠ ⟨k + d, h.2⟩ := fun heq ↦ hi.ne (congrArg Fin.val heq).symm
      rw [show j = ⟨k, h.1⟩ from Fin.ext hj, hcol]
      simp [hi.le, hne]
  · intro i j hj hij
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← col_apply (_ * _) j i, col_mul_eq_mulVec_col, ← mulVec_single_one,
      reflection_one_mulVec_single (hs j hj), mulVec_single_one, col_apply]
    exact hr i j hj hij

/-- After `k` steps, both the first `k` columns and the first `k` rows have the required
zeros. Only the first `n - 2` rows can require a right reflector. -/
private theorem exists_reflectorProduct_reducedColumns (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    ∃ (P : Matrix (Fin m) (Fin m) 𝕜) (Q : Matrix (Fin n) (Fin n) 𝕜),
      ReflectorProduct P k 0 ∧ ReflectorProduct Q (min k (n - 2)) 1 ∧
      ReducedColumns (Pᴴ * A * Q) k 0 ∧ ReducedColumns (Pᴴ * A * Q)ᴴ k 1 := by
  induction k with
  | zero =>
    exact ⟨1, 1, reflectorProduct_one, reflectorProduct_one, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨P, Q, hP, hQ, hc, hr⟩ := ih
    obtain ⟨H, hPH, hc', hr'⟩ := exists_reflector_mul_reducedColumns hP hc hr
    by_cases hk : k < n - 2
    · rw [min_eq_left hk.le] at hQ
      rw [min_eq_left hk]
      obtain ⟨G, hQG, hr'', hc''⟩ :=
        exists_reflector_mul_reducedColumns (e := 0) hQ hr'
          (by simpa only [conjTranspose_conjTranspose] using hc')
      refine ⟨P * H, Q * G, hPH, hQG, ?_, ?_⟩
      · simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hc''
      · simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hr''
    · -- No entry lies beyond the superdiagonal in row `k`.
      rw [min_eq_right (le_of_not_gt hk)] at hQ
      rw [min_eq_right (Nat.le_succ_of_le (le_of_not_gt hk))]
      refine ⟨P * H, Q, hPH, hQ, ?_, ?_⟩
      · simpa only [conjTranspose_mul, Matrix.mul_assoc] using hc'
      · intro i j hj hij
        have hz := hr' i j (by omega) hij
        simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hz

/-- **Golub–Kahan bidiagonalization.** Every `m × n` matrix over `ℝ` or `ℂ` has upper
bidiagonal form `Pᴴ * A * Q` for unitary products of `n` left and `n - 2` right Householder
reflectors. The left direction at step `k` vanishes before coordinate `k`, and the right
direction vanishes through coordinate `k`. A zero direction gives the identity, so the
statement also covers wide matrices and zero columns. -/
public theorem exists_householder_isUpperBidiagonal (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (u : Fin n → Fin m → 𝕜) (v : Fin (n - 2) → Fin n → 𝕜),
      (∀ k i, i.val < k.val → u k i = 0) ∧ (∀ k i, i.val ≤ k.val → v k i = 0) ∧
      let P := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (u k) :
        GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)).prod
      let Q := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) :
        GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).prod
      P ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧ Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
        (Pᴴ * A * Q).IsUpperBidiagonal := by
  obtain ⟨P, Q, hP, hQ, hc, hr⟩ := exists_reflectorProduct_reducedColumns A n
  rw [min_eq_right (Nat.sub_le n 2)] at hQ
  obtain ⟨hPu, u, hu, rfl⟩ := hP
  obtain ⟨hQu, v, hv, rfl⟩ := hQ
  refine ⟨u, v, hu, fun k i hi ↦ hv k i (Nat.lt_succ_of_le hi), hPu, hQu,
    isUpperBidiagonal_iff.2 ⟨fun i j hij ↦ hc i j j.isLt hij, fun i j hij ↦ ?_⟩⟩
  simpa only [conjTranspose_apply, star_eq_zero] using hr j i (by omega) hij

end Matrix
