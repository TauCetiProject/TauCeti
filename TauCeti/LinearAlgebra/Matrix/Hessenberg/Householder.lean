/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Reflector

/-!
# Householder reduction to Hessenberg form

Every square matrix `A` of order `n` over `ℝ` or `ℂ` is unitarily similar to an upper Hessenberg
matrix `Qᴴ A Q`, where `Q = H₀ H₁ ⋯ H_{n-3}` is a product of `n - 2` Householder reflectors (none
when `n ≤ 2`) and the `k`-th reflector `H_k` fixes the coordinates `0, …, k`. If `A` is Hermitian,
then so is `Qᴴ A Q`, which is then tridiagonal. This reduction is the first stage of the dense
eigenvalue algorithms: the QR algorithm is run on the Hessenberg (or, in the Hermitian case,
tridiagonal) matrix, whose shape every shifted QR step keeps.

The reflectors are chosen one column at a time. Let `B = H_{k-1} ⋯ H₀ A H₀ ⋯ H_{k-1}`, and
suppose that its columns `0, …, k - 1` vanish below the subdiagonal. The reflector `H_k` in a
vector `v` with `v 0 = ⋯ = v k = 0` maps the entries `k + 1, …, n - 1` of column `k` of `B` to a
multiple of the coordinate vector `e_{k+1}` and keeps the entries `0, …, k`
(`Matrix.unitaryGroupOf.exists_reflection_mulVec_eq_add_single`). Since `H_k` fixes `e_k`, column
`k` of `H_k B H_k` is `H_k` applied to column `k` of `B`, which now vanishes below the
subdiagonal. A column `j < k` of `B` is supported on the coordinates `0, …, j + 1`, which are
orthogonal to `v`, so `H_k` fixes it, and as `H_k` fixes `e_j` too, column `j` of `H_k B H_k` is
column `j` of `B`. The reflector is Hermitian, so `H_k B H_k` is the conjugate of `B` by the
unitary `H_k`.

Householder reflectors are the identity-Gram reflections `Matrix.unitaryGroupOf.reflection`.

## Main results

* `Matrix.exists_householder_isUpperHessenberg`: **Householder reduction to Hessenberg form.**
  `Qᴴ A Q` is upper Hessenberg for a product `Q = H₀ ⋯ H_{n-3}` of Householder reflectors, the
  `k`-th fixing the coordinates `0, …, k`, and Hermitian tridiagonal when `A` is Hermitian.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 26, Algorithm 26.1,
  p. 198.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Algorithm 4.6, p. 165.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §6.5.1,
  p. 388, and §6.5.4, p. 402.
-/

public section

open scoped Matrix

namespace Matrix

open unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The step of the reduction at column `m`: a Householder reflector in a vector `w` vanishing at
the coordinates `0, …, m` maps column `m` of `B` to a vector vanishing below the subdiagonal. -/
private theorem exists_reflection_mulVec_col_apply_eq_zero (B : Matrix (Fin n) (Fin n) 𝕜)
    (m : ℕ) :
    ∃ w : Fin n → 𝕜, (∀ i : Fin n, i.val ≤ m → w i = 0) ∧
      ∀ i j : Fin n, j.val = m → m + 1 < i.val →
        (((reflection (isHermitian_one (α := 𝕜)) w : GL (Fin n) 𝕜) :
          Matrix (Fin n) (Fin n) 𝕜) *ᵥ B.col j) i = 0 := by
  by_cases hm : m + 1 < n
  · obtain ⟨w, γ, hw, hHw, -⟩ := exists_reflection_mulVec_eq_add_single (B.col ⟨m, by omega⟩)
      (s := Finset.univ.filter fun i : Fin n ↦ m < i.val) (i₀ := ⟨m + 1, hm⟩) (by simp)
    refine ⟨w, fun i hi ↦ hw i (by simpa using hi), fun i j hj hi ↦ ?_⟩
    have hj' : j = ⟨m, by omega⟩ := Fin.ext hj
    have hii₀ : i ≠ ⟨m + 1, hm⟩ := fun h ↦ by simp [h] at hi
    rw [hj', hHw]
    simp [show m < i.val by omega, hii₀]
  · -- There is no row below the subdiagonal of column `m`.
    exact ⟨0, fun _ _ ↦ rfl, fun i _ _ hi ↦ absurd i.isLt (by omega)⟩

/-- The reduction after `m` reflectors: for every `m` there are reflectors `H₀, …, H_{m-1}`, the
`k`-th fixing the coordinates `0, …, k`, whose product `Q` makes the columns `j < m` of `Qᴴ A Q`
vanish below the subdiagonal. -/
private theorem exists_householder_apply_eq_zero (A : Matrix (Fin n) (Fin n) 𝕜) (m : ℕ) :
    ∃ v : Fin m → Fin n → 𝕜, (∀ (k : Fin m) (i : Fin n), i.val ≤ k.val → v k i = 0) ∧
      ∀ i j : Fin n, j.val < m → j.val + 1 < i.val →
        ((List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
          Matrix (Fin n) (Fin n) 𝕜)).prod ᴴ * A *
          (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜)).prod) i j = 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun k ↦ k.elim0, fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨v, hv, hB⟩ := ih
    set Q := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜)).prod
    set B := Qᴴ * A * Q
    -- The next reflector clears column `m` of `B` below the subdiagonal.
    obtain ⟨w, hw, hBw⟩ := exists_reflection_mulVec_col_apply_eq_zero B m
    refine ⟨Fin.snoc v w, fun k i hik ↦ ?_, fun i j hj hij ↦ ?_⟩
    · induction k using Fin.lastCases with
      | last => simpa using hw i (by simpa using hik)
      | cast k => simpa using hv k i (by simpa using hik)
    · have hQ : (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜))
          (Fin.snoc (α := fun _ ↦ Fin n → 𝕜) v w k) : GL (Fin n) 𝕜) :
          Matrix (Fin n) (Fin n) 𝕜)).prod =
          Q * ((reflection (isHermitian_one (α := 𝕜)) w : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜) := by
        simp only [Q, List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
      have hHBH : (Q * ((reflection (isHermitian_one (α := 𝕜)) w : GL (Fin n) 𝕜) :
          Matrix (Fin n) (Fin n) 𝕜))ᴴ * A * (Q * ((reflection (isHermitian_one (α := 𝕜)) w :
            GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)) =
          ((reflection (isHermitian_one (α := 𝕜)) w : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜) * B *
          ((reflection (isHermitian_one (α := 𝕜)) w : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜) := by
        simp only [B, conjTranspose_mul, conjTranspose_val_reflection_one, Matrix.mul_assoc]
      -- As the reflector fixes `e_j`, column `j` of the conjugate is the reflector applied to
      -- column `j` of `B`.
      rw [hQ, hHBH, ← col_apply (_ * B * _) j i, ← mulVec_single_one, ← mulVec_mulVec,
        reflection_one_mulVec_single (hw j (by omega)), ← mulVec_mulVec, mulVec_single_one]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · -- Column `j < m` of `B` vanishes below row `j + 1 ≤ m`, where `w` vanishes.
        rw [reflection_one_mulVec_eq_self fun l ↦ ?_]
        · exact hB i j hj hij
        · by_cases hl : l.val ≤ m
          · exact Or.inl (hw l hl)
          · exact Or.inr (hB l j hj (by omega))
      · exact hBw i j hj (by omega)

/-- **Householder reduction to Hessenberg form.** Every square matrix `A` of order `n` over `ℝ` or
`ℂ` is unitarily similar to an upper Hessenberg matrix `Qᴴ A Q` by the product
`Q = H₀ H₁ ⋯ H_{n-3}` of `n - 2` Householder reflectors (no factor when `n ≤ 2`), the `k`-th of
which is the reflector in a vector `v k` vanishing at the coordinates `0, …, k`. If `A` is
Hermitian, then `Qᴴ A Q` is Hermitian and tridiagonal. -/
theorem exists_householder_isUpperHessenberg (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ (v : Fin (n - 2) → Fin n → 𝕜) (Q : Matrix (Fin n) (Fin n) 𝕜),
      (∀ (k : Fin (n - 2)) (i : Fin n), i.val ≤ k.val → v k i = 0) ∧
      Q = (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜)).prod ∧
      Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧ (Qᴴ * A * Q).IsUpperHessenberg ∧
      (A.IsHermitian → (Qᴴ * A * Q).IsHermitian ∧ (Qᴴ * A * Q).IsTridiagonal) := by
  obtain ⟨v, hv, hB⟩ := exists_householder_apply_eq_zero A (n - 2)
  set Q := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜)).prod
  have hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) :=
    Submonoid.list_prod_mem _ fun _ h ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h
      exact val_reflection_one_mem_unitary (v k)
  -- The columns `j ≥ n - 2` have no entries below the subdiagonal.
  have hH : (Qᴴ * A * Q).IsUpperHessenberg :=
    isUpperHessenberg_fin_iff.2 fun i j hij ↦ hB i j (by omega) hij
  refine ⟨v, Q, hv, rfl, hQ, hH, fun hA ↦ ?_⟩
  have hA' := isHermitian_conjTranspose_mul_mul Q hA
  exact ⟨hA', hA'.isTridiagonal_of_isUpperHessenberg hH⟩

end Matrix
