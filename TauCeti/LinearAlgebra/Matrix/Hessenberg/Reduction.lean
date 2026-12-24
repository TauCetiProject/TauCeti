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

Every square matrix `A` of order `n` is unitarily similar to an upper Hessenberg matrix through
`Q = H₀ H₁ ⋯ H_{n-3}`, a product of `n - 2` Householder reflectors (none for `n ≤ 2`). The
reflector `H_k` is the reflector `I - 2 v vᴴ / (vᴴ v)` of `Matrix.unitaryGroupOf.reflection` in a
direction `v k` that vanishes on the coordinates `0, …, k`, so `H_k` fixes the first `k + 1`
coordinate vectors. It maps the entries `k + 1, …, n - 1` of column `k` of
`(H₀ ⋯ H_{k-1})ᴴ A (H₀ ⋯ H_{k-1})` to a multiple of `e_{k+1}`, and it does not disturb the
columns `0, …, k - 1`, which are already in Hessenberg form. If `A` is Hermitian, so is
`Qᴴ A Q`, which is then tridiagonal.

The existence of a unitary `Q` with `Qᴴ A Q` upper Hessenberg, by induction on `n` with block
diagonal Householder steps, is `exists_unitary_conjTranspose_mul_upperHessenberg` in
B. Braams, `lean-NASC`, <https://github.com/bjbraams/lean-NASC>,
`NASC/EigenvalueMethods/Hessenberg.lean`; here `Q` is the explicit product of the reflectors,
built column by column.

## Main results

* `TauCeti.exists_householder_isUpperHessenberg`: Householder reduction to upper Hessenberg form,
  and to Hermitian tridiagonal form for Hermitian `A`.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Algorithm 26.1, p. 198.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Algorithm 4.6, p. 165.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §6.5.1, p. 388, and §6.5.4, p. 402.
-/

public section

namespace TauCeti

open Matrix Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **One Householder step.** Let the columns `j < m` of `M` be in Hessenberg form, and let the
reflector `H` in a direction `v` that vanishes on the coordinates `0, …, m` map the entries
`m + 1, …, n - 1` of column `m` of `M` to a multiple of `e_{m+1}`. Then the columns `j ≤ m` of
`Hᴴ M H` are in Hessenberg form. -/
private theorem conjTranspose_reflection_mul_mul_apply {M : Matrix (Fin n) (Fin n) 𝕜} {m : ℕ}
    (hm : m + 1 < n) (hM : ∀ i j : Fin n, (j : ℕ) < m → (j : ℕ) + 1 < i → M i j = 0)
    {v : Fin n → 𝕜} (hv : ∀ i : Fin n, (i : ℕ) ≤ m → v i = 0) {γ : 𝕜}
    (hγ : ((reflection (isHermitian_one (α := 𝕜)) v : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *ᵥ
      (fun i ↦ if m < (i : ℕ) then M i ⟨m, by omega⟩ else 0) = Pi.single ⟨m + 1, hm⟩ γ)
    (i j : Fin n) (hj : (j : ℕ) < m + 1) (hij : (j : ℕ) + 1 < i) :
    (((reflection (isHermitian_one (α := 𝕜)) v : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
      M * ((reflection (isHermitian_one (α := 𝕜)) v : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜))
        i j = 0 := by
  set H := ((reflection (isHermitian_one (α := 𝕜)) v : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)
  have hHt : Hᴴ = H := conjTranspose_val_reflection_one v
  have he : H *ᵥ Pi.single j 1 = Pi.single j 1 := reflection_one_mulVec_of_forall_eq_zero_or fun r ↦
    (eq_or_ne r j).imp (fun h ↦ hv r (by rw [h]; omega)) fun h ↦ Pi.single_eq_of_ne h 1
  have hcol : (Hᴴ * M * H) i j = (H *ᵥ M.col j) i := by
    rw [← col_apply (Hᴴ * M * H), ← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec, he,
      mulVec_single_one, hHt]
  -- The part of column `j` in the rows `0, …, m` is fixed by `H`.
  set y : Fin n → 𝕜 := fun r ↦ if m < (r : ℕ) then 0 else M r j
  have hy : H *ᵥ y = y :=
    reflection_one_mulVec_of_forall_eq_zero_or fun r ↦ by
      by_cases hr : m < (r : ℕ)
      · exact .inr (by simp [y, hr])
      · exact .inl (hv r (by omega))
  rw [hcol]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · have : M.col j = y := funext fun r ↦ by
      by_cases hr : m < (r : ℕ)
      · simpa [y, hr] using hM r j hj (by omega)
      · simp [y, hr]
    rw [this, hy, ← this]
    exact hM i j hj hij
  · have hj' : j = ⟨m, by omega⟩ := Fin.ext hj
    have : M.col j = y + fun r : Fin n ↦ if m < (r : ℕ) then M r ⟨m, by omega⟩ else 0 :=
      funext fun r ↦ by by_cases hr : m < (r : ℕ) <;> simp [y, hr, hj']
    rw [this, mulVec_add, hy, hγ, Pi.add_apply,
      Pi.single_eq_of_ne (show i ≠ ⟨m + 1, hm⟩ from fun h ↦ by rw [h] at hij; simp at hij; omega)]
    simp [y, show m < (i : ℕ) by omega]

/-- The first `m ≤ n - 2` steps of the Householder reduction: the product of `m` Householder
reflectors, the `k`th fixing the coordinates `0, …, k`, brings the columns `j < m` to
Hessenberg form. -/
private theorem exists_householder_cols (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∀ m : ℕ, m ≤ n - 2 → ∃ v : Fin m → Fin n → 𝕜,
      (∀ (k : Fin m) (i : Fin n), (i : ℕ) ≤ k → v k i = 0) ∧
      ∀ i j : Fin n, (j : ℕ) < m → (j : ℕ) + 1 < i →
        (((List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
          Matrix (Fin n) (Fin n) 𝕜)).prod)ᴴ * A *
          (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
            Matrix (Fin n) (Fin n) 𝕜)).prod) i j = 0
  | 0, _ => ⟨Fin.elim0, fun k ↦ k.elim0, fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    obtain ⟨v, hv, hM⟩ := exists_householder_cols A m (by omega)
    set P := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜)).prod
    obtain ⟨w, γ, hγ, -, hw⟩ := exists_reflection_mulVec_eq_single
      (fun i : Fin n ↦ if m < (i : ℕ) then (Pᴴ * A * P) i ⟨m, by omega⟩ else 0)
      ⟨m + 1, by omega⟩
    have hw0 : ∀ i : Fin n, (i : ℕ) ≤ m → w i = 0 := fun i hi ↦ by
      rw [hw i fun h ↦ by rw [h] at hi; simp at hi, ite_eq_right (by omega)]
    refine ⟨Fin.snoc (α := fun _ ↦ Fin n → 𝕜) v w, fun k i hi ↦ ?_, fun i j hj hij ↦ ?_⟩
    · induction k using Fin.lastCases with
      | last => simpa using hw0 i (by simpa using hi)
      | cast k => simpa using hv k i (by simpa using hi)
    · rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have key := conjTranspose_reflection_mul_mul_apply (by omega) hM hw0 hγ i j hj hij
      simp only [P, conjTranspose_mul, Matrix.mul_assoc] at key ⊢
      exact key

/-- **Householder reduction to Hessenberg form.** Every square matrix `A` of order `n` is unitarily
similar to an upper Hessenberg matrix through the product `Q = H₀ H₁ ⋯ H_{n-3}` of `n - 2`
Householder reflectors (no factor for `n ≤ 2`), where `H_k` is the reflector in a direction
`v k` that vanishes on the coordinates `0, …, k`. If `A` is Hermitian, `Qᴴ A Q` is Hermitian
tridiagonal. -/
theorem exists_householder_isUpperHessenberg (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ v : Fin (n - 2) → Fin n → 𝕜, (∀ (k : Fin (n - 2)) (i : Fin n), i.val ≤ k.val → v k i = 0) ∧
      let Q := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) : GL (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜)).prod
      Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧ (Qᴴ * A * Q).IsUpperHessenberg ∧
        (A.IsHermitian → (Qᴴ * A * Q).IsHermitian ∧ (Qᴴ * A * Q).IsTridiagonal) := by
  obtain ⟨v, hv, hM⟩ := exists_householder_cols A (n - 2) le_rfl
  refine ⟨v, hv, ?_⟩
  intro Q
  have hH : (Qᴴ * A * Q).IsUpperHessenberg :=
    isUpperHessenberg_fin_iff.2 fun i j hij ↦ hM i j (by omega) hij
  refine ⟨list_prod_mem fun H hHQ ↦ ?_, hH, fun hA ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hHQ
    exact (mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_one
      (reflection (isHermitian_one (α := 𝕜)) (v k)).property).2 (Commute.one_right _)
  · have hA' : (Qᴴ * A * Q).IsHermitian := isHermitian_conjTranspose_mul_mul Q hA
    exact ⟨hA', hA'.isTridiagonal_of_isUpperHessenberg hH⟩

end TauCeti
