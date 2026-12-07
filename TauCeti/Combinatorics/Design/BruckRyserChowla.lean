/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.Combinatorics.Design.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# The rational congruence of a symmetric design

Let `N` be the incidence matrix of a symmetric `2`-`(v, k, ℓ)` design and `m = k - ℓ`. The Gram
identity `N Nᵀ = m I + ℓ J` says that `N` carries the sum of squares `⟨1, …, 1⟩` of rank `v` to the
form `m |x|² + ℓ (∑ᵢ xᵢ)²` over `ℚ`. Splitting off the all-ones vector, on which this form takes the
value `v (m + v ℓ) = v k²`, and adjoining one more coordinate turns this into the congruence
`⟨1, …, 1, m v⟩ ≅ ⟨m, …, m, v⟩` of diagonal forms of rank `v + 1`
(`TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`). This is the starting point of
the odd case of the Bruck–Ryser–Chowla theorem: Witt cancellation of the blocks
`⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩` reduces it to a congruence of binary forms, and hence to the
solvability of `x² = m y² + (-1) ^ ((v - 1) / 2) ℓ z²`.

The congruence is proved for every square matrix `N` over a field with `N Nᵀ = m I + ℓ J`, where
`m ≠ 0`, `n ≠ 0` and `m + n ℓ` is a nonzero square `k²`
(`TauCeti.Design.equivalent_weightedSumSquares_of_mul_transpose_eq`). Writing a vector of
`K^(n+1)` as `(x, t)` with `x ∈ Kⁿ` and `σ = ∑ᵢ xᵢ`, both forms pull back to
`m |x|² + ℓ σ² + m n t²`: the first along `(x, t) ↦ (Nᵀ x, t)`, the second along
`(x, t) ↦ (x - (σ / n) 𝟙 + t 𝟙, k σ / n)`. Both maps are injective, hence invertible.

## Main results

* `TauCeti.Design.equivalent_weightedSumSquares_of_mul_transpose_eq`: if `N Nᵀ = m I + ℓ J` and
  `m + n ℓ = k²`, then `⟨1, …, 1, m n⟩ ≅ ⟨m, …, m, n⟩`.
* `TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`: for a symmetric
  `2`-`(v, k, ℓ)` design, `⟨1, …, 1, (k - ℓ) v⟩ ≅ ⟨k - ℓ, …, k - ℓ, v⟩` over `ℚ`.

## References

* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, §8.3.1 and Theorem 8.3.1, p. 201.
-/

public section

open Matrix QuadraticMap

namespace TauCeti.Design

variable {K : Type*} [Field K] {n : ℕ}

/-- The map `(x, t) ↦ (Nᵀ x, t)` on `Kⁿ × K = K^(n+1)`. -/
private def gramMap (N : Matrix (Fin n) (Fin n) K) : (Fin (n + 1) → K) →ₗ[K] Fin (n + 1) → K where
  toFun z := Fin.snoc (α := fun _ ↦ K) (Nᵀ *ᵥ Fin.init z) (z (Fin.last n))
  map_add' z w := by
    ext i
    induction i using Fin.lastCases <;>
      simp [Fin.init, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    induction i using Fin.lastCases <;>
      simp [Fin.init, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- The map `(x, t) ↦ (x - (σ / n) 𝟙 + t 𝟙, k σ / n)` on `Kⁿ × K = K^(n+1)`, where `σ` is the sum
of the entries of `x`. -/
private def shiftMap (k : K) : (Fin (n + 1) → K) →ₗ[K] Fin (n + 1) → K where
  toFun z := Fin.snoc (α := fun _ ↦ K)
    (fun j ↦ Fin.init z j - (∑ i, Fin.init z i) / n + z (Fin.last n))
    (k * (∑ i, Fin.init z i) / n)
  map_add' z w := by
    ext i
    induction i using Fin.lastCases <;> simp [Fin.init, Finset.sum_add_distrib] <;> ring
  map_smul' c z := by
    ext i
    induction i using Fin.lastCases <;> simp [Fin.init, ← Finset.mul_sum] <;> ring

/-- A diagonal form on `K^(n+1)` with weight `a` on the first `n` coordinates and `b` on the last
one. -/
private theorem weightedSumSquares_ite_apply (a b : K) (z : Fin (n + 1) → K) :
    weightedSumSquares K (fun i : Fin (n + 1) ↦ if (i : ℕ) < n then a else b) z =
      a * (∑ j, Fin.init z j ^ 2) + b * z (Fin.last n) ^ 2 := by
  simp [weightedSumSquares_apply, Fin.sum_univ_castSucc, Finset.mul_sum, Fin.init, pow_two]

/-- The value of `⟨1, …, 1, m n⟩` at `(Nᵀ x, t)`. -/
private theorem weightedSumSquares_gramMap {N : Matrix (Fin n) (Fin n) K} {m ℓ : K}
    (hN : N * Nᵀ = m • 1 + ℓ • Matrix.of fun _ _ ↦ 1) (z : Fin (n + 1) → K) :
    weightedSumSquares K (fun i : Fin (n + 1) ↦ if (i : ℕ) < n then 1 else m * n) (gramMap N z) =
      m * (∑ j, Fin.init z j ^ 2) + ℓ * (∑ j, Fin.init z j) ^ 2 + m * n * z (Fin.last n) ^ 2 := by
  have hgram : ∑ j, (Nᵀ *ᵥ Fin.init z) j ^ 2 =
      m * (∑ j, Fin.init z j ^ 2) + ℓ * (∑ j, Fin.init z j) ^ 2 := by
    have : ∑ j, (Nᵀ *ᵥ Fin.init z) j ^ 2 = Fin.init z ⬝ᵥ ((N * Nᵀ) *ᵥ Fin.init z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      simp [dotProduct, pow_two]
    have hJ : (Matrix.of fun (_ _ : Fin n) ↦ (1 : K)) *ᵥ Fin.init z =
        fun _ ↦ ∑ j, Fin.init z j := by
      ext; simp [mulVec, dotProduct]
    rw [this, hN, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hJ, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp [dotProduct, pow_two, Finset.sum_mul]
  simp only [weightedSumSquares_ite_apply, gramMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.init_snoc,
    Fin.snoc_last, hgram, one_mul]

/-- The value of `⟨m, …, m, n⟩` at `(x - (σ / n) 𝟙 + t 𝟙, k σ / n)`, when `m + n ℓ = k²`. -/
private theorem weightedSumSquares_shiftMap {m ℓ k : K} (hn : (n : K) ≠ 0)
    (hrel : m + n * ℓ = k ^ 2) (z : Fin (n + 1) → K) :
    weightedSumSquares K (fun i : Fin (n + 1) ↦ if (i : ℕ) < n then m else (n : K))
        (shiftMap k z) =
      m * (∑ j, Fin.init z j ^ 2) + ℓ * (∑ j, Fin.init z j) ^ 2 + m * n * z (Fin.last n) ^ 2 := by
  simp only [weightedSumSquares_ite_apply, shiftMap, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.init_snoc, Fin.snoc_last]
  set σ := ∑ j, Fin.init z j
  set t := z (Fin.last n)
  have hsum : ∑ j, (Fin.init z j - σ / n + t) ^ 2 =
      (∑ j, Fin.init z j ^ 2) + 2 * (t - σ / n) * σ + n * (t - σ / n) ^ 2 := by
    have hj (j : Fin n) : (Fin.init z j - σ / n + t) ^ 2 =
        Fin.init z j ^ 2 + 2 * (t - σ / n) * Fin.init z j + (t - σ / n) ^ 2 := by
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp
  linear_combination (-σ ^ 2) * hrel

/-- A square matrix with `N Nᵀ = m I + ℓ J`, `m ≠ 0` and `m + n ℓ = k² ≠ 0` is invertible, since
`det (N Nᵀ) = m ^ (n - 1) (m + n ℓ)`. -/
private theorem isUnit_det_of_mul_transpose_eq {N : Matrix (Fin n) (Fin n) K} {m ℓ k : K}
    (hN : N * Nᵀ = m • 1 + ℓ • Matrix.of fun _ _ ↦ 1) (hm : m ≠ 0) (hk : k ≠ 0)
    (hn : (n : K) ≠ 0) (hrel : m + n * ℓ = k ^ 2) : IsUnit N.det := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hn)
  have hJ : ℓ • (Matrix.of fun (_ _ : Fin (w + 1)) ↦ (1 : K)) =
      vecMulVec (fun _ ↦ ℓ) fun _ ↦ 1 := by
    ext; simp [vecMulVec_apply]
  have hsq : N.det ^ 2 = m ^ w * k ^ 2 := by
    rw [pow_two]
    nth_rewrite 2 [← det_transpose]
    rw [← det_mul, hN, hJ, det_smul_one_add_vecMulVec, Fintype.card_fin, add_tsub_cancel_right]
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linear_combination m ^ w * hrel
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  rw [h0, pow_two, zero_mul] at hsq
  exact mul_ne_zero (pow_ne_zero w hm) (pow_ne_zero 2 hk) hsq.symm

/-- `(x, t) ↦ (Nᵀ x, t)` is injective when `N` is invertible. -/
private theorem gramMap_injective {N : Matrix (Fin n) (Fin n) K} (hN : IsUnit N.det) :
    Function.Injective (gramMap N) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have hT : Function.Injective (Nᵀ).mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (by rwa [det_transpose]))
  have hinit : Fin.init z = 0 := hT <| by
    ext j
    simpa [gramMap] using congrFun hz j.castSucc
  ext i
  induction i using Fin.lastCases with
  | last => simpa [gramMap] using congrFun hz (Fin.last n)
  | cast j => exact congrFun hinit j

/-- `(x, t) ↦ (x - (σ / n) 𝟙 + t 𝟙, k σ / n)` is injective when `k ≠ 0` and `n ≠ 0`. -/
private theorem shiftMap_injective {k : K} (hk : k ≠ 0) (hn : (n : K) ≠ 0) :
    Function.Injective (shiftMap (n := n) k) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have hσ : ∑ i, Fin.init z i = 0 := by
    simpa [shiftMap, hk, hn] using congrFun hz (Fin.last n)
  have hj (j : Fin n) : Fin.init z j = -z (Fin.last n) := by
    have := congrFun hz j.castSucc
    simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, hσ, zero_div,
      sub_zero, Pi.zero_apply] at this
    linear_combination this
  have ht : z (Fin.last n) = 0 := by
    have : (n : K) * z (Fin.last n) = 0 := by
      simpa [hj] using hσ
    simpa [hn] using this
  ext i
  induction i using Fin.lastCases with
  | last => exact ht
  | cast j => simpa [Fin.init, ht] using hj j

/-- **A rational congruence from a Gram identity.** Let `N` be an `n × n` matrix over a field with
`N Nᵀ = m I + ℓ J`, where `m ≠ 0`, `n ≠ 0` and `m + n ℓ = k²` for some `k ≠ 0`. Then the diagonal
forms `⟨1, …, 1, m n⟩` and `⟨m, …, m, n⟩` of rank `n + 1` are equivalent. -/
theorem equivalent_weightedSumSquares_of_mul_transpose_eq {N : Matrix (Fin n) (Fin n) K}
    {m ℓ k : K} (hN : N * Nᵀ = m • 1 + ℓ • Matrix.of fun _ _ ↦ 1) (hm : m ≠ 0) (hk : k ≠ 0)
    (hn : (n : K) ≠ 0) (hrel : m + n * ℓ = k ^ 2) :
    (weightedSumSquares K fun i : Fin (n + 1) ↦ if (i : ℕ) < n then 1 else m * n).Equivalent
      (weightedSumSquares K fun i : Fin (n + 1) ↦ if (i : ℕ) < n then m else (n : K)) := by
  -- Both forms pull back to the same form along the two injective endomorphisms.
  let E₁ := LinearEquiv.ofInjectiveEndo _
    (gramMap_injective (isUnit_det_of_mul_transpose_eq hN hm hk hn hrel))
  let E₂ := LinearEquiv.ofInjectiveEndo _ (shiftMap_injective (n := n) hk hn)
  have h₁ : ⇑E₁ = gramMap N := LinearEquiv.coe_ofInjectiveEndo _ _
  have h₂ : ⇑E₂ = shiftMap k := LinearEquiv.coe_ofInjectiveEndo _ _
  refine ⟨{ E₁.symm.trans E₂ with map_app' := fun y ↦ ?_ }⟩
  obtain ⟨z, rfl⟩ := E₁.surjective y
  simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [h₁, h₂, weightedSumSquares_shiftMap hn hrel, weightedSumSquares_gramMap hN]

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-- **The rational congruence of a symmetric design.** For a symmetric `2`-`(v, k, ℓ)` design, with
`m = k - ℓ`, the diagonal forms `⟨1, …, 1, m v⟩` and `⟨m, …, m, v⟩` of rank `v + 1` are equivalent
over `ℚ`. -/
theorem IsSymmetricDesign.equivalent_weightedSumSquares (h : IsSymmetricDesign inc v k ℓ) :
    (weightedSumSquares ℚ fun i : Fin (v + 1) ↦
        if (i : ℕ) < v then (1 : ℚ) else ((k : ℚ) - ℓ) * v).Equivalent
      (weightedSumSquares ℚ fun i : Fin (v + 1) ↦
        if (i : ℕ) < v then (k : ℚ) - ℓ else (v : ℚ)) := by
  have := h.finite_points
  have := h.finite_blocks
  let := Fintype.ofFinite P
  let := Fintype.ofFinite L
  classical
  have hP : Fintype.card P = v := by rw [← Nat.card_eq_fintype_card, h.card_points]
  have hL : Fintype.card L = v := by rw [← Nat.card_eq_fintype_card, h.card_blocks_eq]
  -- Order the points and the blocks by `Fin v`, making `N` a square matrix.
  let eP : Fin v ≃ P := (Fintype.equivFinOfCardEq hP).symm
  let eL : Fin v ≃ L := (Fintype.equivFinOfCardEq hL).symm
  have hℓk : ℓ < k := h.lt
  have hv : 1 ≤ v := by have := h.lt_card; omega
  refine equivalent_weightedSumSquares_of_mul_transpose_eq
    (N := (incMatrix ℚ inc).submatrix eP eL) (ℓ := ℓ) (k := k) ?_ ?_ ?_ ?_ ?_
  · rw [transpose_submatrix, submatrix_mul_equiv _ _ eP eL eP,
      h.toIsTwoDesign.incMatrix_mul_transpose, h.replication_eq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · exact sub_ne_zero.2 (by exact_mod_cast hℓk.ne')
  · exact Nat.cast_ne_zero.2 (by have := h.two_le; omega)
  · exact Nat.cast_ne_zero.2 (by omega)
  · have hsq : ((k + ℓ * (v - 1) : ℕ) : ℚ) = ((k ^ 2 : ℕ) : ℚ) := by
      rw [h.add_mul_sub_one_eq_sq]
    push_cast [Nat.cast_sub hv] at hsq
    linear_combination hsq

end TauCeti.Design
