/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Bidiagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Reflector
import Mathlib.Data.Fin.Tuple.Take

/-!
# Householder bidiagonalization

Every `m × n` matrix `A` over `ℝ` or `ℂ` has an upper bidiagonal form `Pᴴ A Q` with unitary `P`
and `Q` (Golub–Kahan bidiagonalization). Here `P = H₀ ⋯ H_{n-1}` is a product of `n` Householder
reflectors, the `k`-th in a vector `u k` vanishing at the coordinates `< k`, and
`Q = G₀ ⋯ G_{n-3}` is a product of `n - 2` Householder reflectors (none when `n ≤ 2`), the `k`-th
in a vector `v k` vanishing at the coordinates `≤ k`. This is the first stage of the computation of
the singular values of `A`. No relation between `m` and `n` is needed; for `n > m` the reflectors
`H_k` with `k ≥ m` can be taken to be the identity.

The reflectors are chosen alternately. Let `B = H_{k-1} ⋯ H₀ A G₀ ⋯ G_{k-1}` and suppose that its
columns `j < k` vanish below the diagonal and its rows `i < k` vanish beyond the first
superdiagonal. The reflector `H_k` clears column `k` of `B` below the diagonal
(`Matrix.unitaryGroupOf.exists_reflection_mul_apply_eq_zero`). It keeps the rows `i < k`, where
`u k` vanishes, and the columns `j < k`, which vanish where `u k` does not. The reflector `G_k`,
applied on the right, clears row `k` of `H_k B` beyond the superdiagonal: as `G_k` is Hermitian,
this is the same step applied to the conjugate transpose. It keeps the columns `j ≤ k`, where
`v k` vanishes, and the rows `i < k`, which vanish where `v k` does not. The reflectors `G_k` with
`k ≥ n - 2` have nothing to clear and are the identity, which is why `n - 2` of them suffice.

Householder reflectors are the identity-Gram reflections `Matrix.unitaryGroupOf.reflection`.

## Main results

* `Matrix.exists_householder_isUpperBidiagonal`: **Householder bidiagonalization.** `Pᴴ A Q` is
  upper bidiagonal for products `P` of `n` and `Q` of `n - 2` Householder reflectors.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 31, p. 236.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §6.7,
  pp. 436–437.
-/

public section

open scoped Matrix

namespace Matrix

open unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- One round of the reduction: if the columns `j < k` of `B` vanish below the diagonal and its
rows `i < k` vanish beyond the first superdiagonal, then a reflector `H` on the left, in a vector
vanishing at the coordinates `< k`, and a reflector `G` on the right, in a vector vanishing at the
coordinates `≤ k` and equal to `0` when `n ≤ k + 2`, extend both patterns to `k + 1` in `H B G`. -/
private theorem exists_reflection_mul_mul_reflection_apply_eq_zero
    (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ)
    (hB₁ : ∀ (i : Fin m) (j : Fin n), j.val < k → j.val < i.val → B i j = 0)
    (hB₂ : ∀ (i : Fin m) (j : Fin n), i.val < k → i.val + 1 < j.val → B i j = 0) :
    ∃ (x : Fin m → 𝕜) (y : Fin n → 𝕜), (∀ i : Fin m, i.val < k → x i = 0) ∧
      (∀ i : Fin n, i.val < k + 1 → y i = 0) ∧ (n ≤ k + 2 → y = 0) ∧
      (∀ (i : Fin m) (j : Fin n), j.val < k + 1 → j.val < i.val →
        (((reflection (isHermitian_one (α := 𝕜)) x : GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜) *
          B * ((reflection (isHermitian_one (α := 𝕜)) y : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜)) i j = 0) ∧
      ∀ (i : Fin m) (j : Fin n), i.val < k + 1 → i.val + 1 < j.val →
        (((reflection (isHermitian_one (α := 𝕜)) x : GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜) *
          B * ((reflection (isHermitian_one (α := 𝕜)) y : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜)) i j = 0 := by
  -- The left reflector clears column `k` of `B` below the diagonal.
  obtain ⟨x, hx, -, hBx⟩ := exists_reflection_mul_apply_eq_zero B k k
  set H := ((reflection (isHermitian_one (α := 𝕜)) x : GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)
  -- The right reflector clears row `k` of `H B` beyond the superdiagonal.
  obtain ⟨y, hy, hy0, hBy⟩ := exists_reflection_mul_apply_eq_zero (H * B)ᴴ (k + 1) k
  set G := ((reflection (isHermitian_one (α := 𝕜)) y : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)
  have hGB : H * B * G = (G * (H * B)ᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_val_reflection_one]
  -- `H` keeps the rows `i < k`.
  have hrow (i : Fin m) (j : Fin n) (hi : i.val < k) : (H * B) i j = B i j := by
    rw [← col_apply (H * B) j i, col_mul_eq_mulVec_col,
      reflection_one_mulVec_apply_of_eq_zero (hx i hi), col_apply]
  refine ⟨x, y, hx, hy, fun hn ↦ hy0 (Or.inl hn), fun i j hj hij ↦ ?_, fun i j hi hij ↦ ?_⟩
  · -- `G` keeps the column `j ≤ k`; for `j < k` it vanishes at the rows `≥ k`, where `x` may
    -- not vanish.
    rw [← col_apply (_ * G) j i, ← mulVec_single_one, ← mulVec_mulVec,
      reflection_one_mulVec_single (hy j hj), mulVec_single_one, col_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [← col_apply (H * B) j i, col_mul_eq_mulVec_col, reflection_one_mulVec_eq_self
        fun l ↦ ?_]
      · exact hB₁ i j hj hij
      · by_cases hl : l.val < k
        · exact Or.inl (hx l hl)
        · exact Or.inr (hB₁ l j hj (by omega))
    · exact hBx i j hj (by omega)
  · -- Row `i ≤ k`: for `i < k` it vanishes at the columns `> k`, where `y` may not vanish.
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [hGB, conjTranspose_apply, ← col_apply (G * _) i j, col_mul_eq_mulVec_col,
        reflection_one_mulVec_eq_self fun l ↦ ?_, col_apply, conjTranspose_apply, star_star,
        hrow i j hi]
      · exact hB₂ i j hi hij
      · by_cases hl : l.val < k + 1
        · exact Or.inl (hy l hl)
        · refine Or.inr ?_
          rw [col_apply, conjTranspose_apply, hrow i l hi, hB₂ i l hi (by omega), star_zero]
    · rw [hGB, conjTranspose_apply, hBy j i hi (by omega), star_zero]

/-- The reduction after `k` rounds: there are reflectors `H₀, …, H_{k-1}` on the left, the `l`-th
in a vector vanishing at the coordinates `< l`, and `G₀, …, G_{k-1}` on the right, the `l`-th in a
vector vanishing at the coordinates `≤ l` and equal to `0` when `n ≤ l + 2`, whose products `P`,
`Q` make the columns `j < k` of `Pᴴ A Q` vanish below the diagonal and its rows `i < k` vanish
beyond the first superdiagonal. -/
private theorem exists_householder_bidiagonal_apply_eq_zero (A : Matrix (Fin m) (Fin n) 𝕜)
    (k : ℕ) :
    ∃ (u : Fin k → Fin m → 𝕜) (v : Fin k → Fin n → 𝕜),
      (∀ (l : Fin k) (i : Fin m), i.val < l.val → u l i = 0) ∧
      (∀ (l : Fin k) (i : Fin n), i.val ≤ l.val → v l i = 0) ∧
      (∀ l : Fin k, n ≤ l.val + 2 → v l = 0) ∧
      (∀ (i : Fin m) (j : Fin n), j.val < k → j.val < i.val →
        ((List.ofFn fun l ↦ ((reflection (isHermitian_one (α := 𝕜)) (u l) : GL (Fin m) 𝕜) :
          Matrix (Fin m) (Fin m) 𝕜)).prod ᴴ * A *
          (List.ofFn fun l ↦ ((reflection (isHermitian_one (α := 𝕜)) (v l) : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜)).prod) i j = 0) ∧
      ∀ (i : Fin m) (j : Fin n), i.val < k → i.val + 1 < j.val →
        ((List.ofFn fun l ↦ ((reflection (isHermitian_one (α := 𝕜)) (u l) : GL (Fin m) 𝕜) :
          Matrix (Fin m) (Fin m) 𝕜)).prod ᴴ * A *
          (List.ofFn fun l ↦ ((reflection (isHermitian_one (α := 𝕜)) (v l) : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜)).prod) i j = 0 := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun l ↦ l.elim0, fun l ↦ l.elim0, fun l ↦ l.elim0,
      fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨u, v, hu, hv, hv0, hB₁, hB₂⟩ := ih
    set P := (List.ofFn fun l ↦ ((reflection (isHermitian_one (α := 𝕜)) (u l) : GL (Fin m) 𝕜) :
      Matrix (Fin m) (Fin m) 𝕜)).prod
    set Q := (List.ofFn fun l ↦ ((reflection (isHermitian_one (α := 𝕜)) (v l) : GL (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜)).prod
    obtain ⟨x, y, hx, hy, hy0, hB₁', hB₂'⟩ :=
      exists_reflection_mul_mul_reflection_apply_eq_zero (Pᴴ * A * Q) k hB₁ hB₂
    -- The new products are `P H` and `Q G`, and `(P H)ᴴ A (Q G) = H (Pᴴ A Q) G`.
    have hPQ : (P * ((reflection (isHermitian_one (α := 𝕜)) x : GL (Fin m) 𝕜) :
        Matrix (Fin m) (Fin m) 𝕜))ᴴ * A * (Q * ((reflection (isHermitian_one (α := 𝕜)) y :
          GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)) =
        ((reflection (isHermitian_one (α := 𝕜)) x : GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜) *
          (Pᴴ * A * Q) * ((reflection (isHermitian_one (α := 𝕜)) y : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜) := by
      simp only [conjTranspose_mul, conjTranspose_val_reflection_one, Matrix.mul_assoc]
    refine ⟨Fin.snoc u x, Fin.snoc v y, fun l i hil ↦ ?_, fun l i hil ↦ ?_, fun l hl ↦ ?_,
      fun i j hj hij ↦ ?_, fun i j hi hij ↦ ?_⟩
    · induction l using Fin.lastCases with
      | last => simpa using hx i (by simpa using hil)
      | cast l => simpa using hu l i (by simpa using hil)
    · induction l using Fin.lastCases with
      | last => simpa using hy i (by simpa [Nat.lt_succ_iff] using hil)
      | cast l => simpa using hv l i (by simpa using hil)
    · induction l using Fin.lastCases with
      | last => simpa using hy0 (by simpa using hl)
      | cast l => simpa using hv0 l (by simpa using hl)
    all_goals
      rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hPQ]
    · exact hB₁' i j hj hij
    · exact hB₂' i j hi hij

/-- **Householder bidiagonalization.** Every `m × n` matrix `A` over `ℝ` or `ℂ` has an upper
bidiagonal form `Pᴴ A Q`, where `P` is the product of `n` Householder reflectors, the `k`-th in a
vector `u k` vanishing at the coordinates `< k`, and `Q` is the product of `n - 2` Householder
reflectors (no factor when `n ≤ 2`), the `k`-th in a vector `v k` vanishing at the coordinates
`≤ k`. Both products are unitary. -/
theorem exists_householder_isUpperBidiagonal (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (u : Fin n → Fin m → 𝕜) (v : Fin (n - 2) → Fin n → 𝕜),
      (∀ (k : Fin n) (i : Fin m), i.val < k.val → u k i = 0) ∧
      (∀ (k : Fin (n - 2)) (i : Fin n), i.val ≤ k.val → v k i = 0) ∧
      let P := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (u k) :
        GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)).prod
      let Q := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) :
        GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).prod
      P ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧ Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
        (Pᴴ * A * Q).IsUpperBidiagonal := by
  obtain ⟨u, v, hu, hv, hv0, hB₁, hB₂⟩ := exists_householder_bidiagonal_apply_eq_zero A n
  have hn : n - 2 ≤ n := Nat.sub_le n 2
  -- The right reflectors `G_k` with `k ≥ n - 2` are the identity.
  have hQ : (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜)).prod =
      (List.ofFn fun k : Fin (n - 2) ↦ ((reflection (isHermitian_one (α := 𝕜))
        (v (Fin.castLE hn k)) : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).prod := by
    rw [← List.prod_take_mul_prod_drop _ (n - 2), ← Fin.ofFn_take_eq_take_ofFn hn,
      List.prod_eq_one (l := List.drop _ _), Matrix.mul_one]
    · exact congrArg (List.prod ∘ List.ofFn) (funext (Fin.take_apply _ hn _))
    intro M hM
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hM
    simp only [List.getElem_drop, List.getElem_ofFn]
    rw [hv0 _ (by simp at hi ⊢; omega)]
    simp
  refine ⟨u, fun k ↦ v (Fin.castLE hn k), hu, fun k i hik ↦ hv _ i hik, ?_⟩
  intro P Q
  refine ⟨Submonoid.list_prod_mem _ fun _ h ↦ ?_, Submonoid.list_prod_mem _ fun _ h ↦ ?_,
    isUpperBidiagonal_iff.2 ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h
    exact val_reflection_one_mem_unitary (u k)
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h
    exact val_reflection_one_mem_unitary _
  · simp only [P, Q, ← hQ]
    exact hB₁ i j j.isLt hij
  · simp only [P, Q, ← hQ]
    exact hB₂ i j (by omega) hij

end Matrix
