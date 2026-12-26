/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.LinearAlgebra.BilinearMap.Sum

/-!
# Permutation-invariant trilinear forms on the coordinate-sum-zero subspace

Suppose the number of coordinates is zero or is a unit in the commutative ring of scalars. Then a
trilinear form on `ι → K` that is invariant under the coordinate permutations is, on the vectors
of coordinate sum `0`, a multiple of `∑ i, u i * v i * w i`. No symmetry of the form is assumed.
This is the trilinear analogue of `LinearMap.BilinForm.exists_eq_mul_sum_mul_of_forall_comp_perm`.

## Main results

* `Finset.sum_sum_sum_mul_mul_mul_eq_sum_mul`: pairing `u i * v j * w k` against a kernel that
  depends only on the equality pattern of `i`, `j`, `k`, for `u`, `v`, `w` of sum `0`.
* `LinearMap.eq_zero_of_forall_comp_perm_of_card_le_two`: on at most two coordinates such a
  form vanishes on the vectors of coordinate sum `0`.
* `LinearMap.exists_eq_mul_sum_mul_mul_of_forall_comp_perm`: a permutation-invariant trilinear
  form is a multiple of `∑ i, u i * v i * w i` on the vectors of coordinate sum `0`.

## References

* N. N. Čencov (Chentsov), *Statistical Decision Rules and Optimal Inference*, Translations of
  Mathematical Monographs 53, American Mathematical Society, 1982, p. 165.
-/

public section

noncomputable section

open Finset TauCeti

namespace Finset

variable {ι R : Type*} [NonUnitalNonAssocRing R] (s : Finset ι)

/-- If `u`, `v`, `w` sum to `0` over `s`, pairing `u i * v j * w k` against a kernel `g` that
takes the value `A` on the diagonal, `B₁`, `B₂`, `B₃` where exactly the first two, the first and
third, or the last two indices agree, and `C` where all three differ gives
`(∑ i ∈ s, u i * v i * w i) * (A - B₁ - B₂ - B₃ + 2 • C)`. -/
theorem sum_sum_sum_mul_mul_mul_eq_sum_mul {u v w : ι → R} (hu : ∑ i ∈ s, u i = 0)
    (hv : ∑ i ∈ s, v i = 0) (hw : ∑ i ∈ s, w i = 0) {g : ι → ι → ι → R} {A B₁ B₂ B₃ C : R}
    (hA : ∀ i ∈ s, g i i i = A) (hB₁ : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → g i i k = B₁)
    (hB₂ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j i = B₂)
    (hB₃ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j j = B₃)
    (hC : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → g i j k = C) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, u i * v j * w k * g i j k =
      (∑ i ∈ s, u i * v i * w i) * (A - B₁ - B₂ - B₃ + 2 • C) := by
  classical
  have hg (i) (hi : i ∈ s) (j) (hj : j ∈ s) (k) (hk : k ∈ s) : g i j k =
      C + (if i = j then B₁ - C else 0) + (if i = k then B₂ - C else 0) +
        (if j = k then B₃ - C else 0) +
          (if i = j ∧ j = k then A - B₁ - B₂ - B₃ + 2 • C else 0) := by
    rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne i k with rfl | hik
    · simp only [hA i hi, and_self, ↓reduceIte]; abel
    · simp only [hB₁ i hi k hk hik, hik, ↓reduceIte, and_false]; abel
    · simp only [hB₂ i hi j hj hij, hij, hij.symm, ↓reduceIte, false_and]; abel
    · rcases eq_or_ne j k with rfl | hjk
      · simp only [hB₃ i hi j hj hij, hij, ↓reduceIte, false_and]; abel
      · simp only [hC i hi j hj k hk hij hik hjk, hij, hik, hjk, ↓reduceIte, false_and]; abel
  -- Without associativity, `u i` is factored out of the sum over `j` after swapping the sums.
  have hu' : ∑ i ∈ s, ∑ j ∈ s, u i * v j * w j = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, hu, zero_mul, sum_const_zero]
  calc ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, u i * v j * w k * g i j k
      = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, u i * v j * w k * (C + (if i = j then B₁ - C else 0) +
          (if i = k then B₂ - C else 0) + (if j = k then B₃ - C else 0) +
          (if i = j ∧ j = k then A - B₁ - B₂ - B₃ + 2 • C else 0)) :=
        sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ by
          rw [hg i hi j hj k hk]
    _ = _ := by
      simp only [ite_and, mul_add, mul_ite, mul_zero, sum_add_distrib, ← mul_sum, ← sum_mul,
        hu', hv, hw, zero_mul, sum_ite_irrel, sum_const_zero, ite_self, add_zero, sum_ite_eq,
        zero_add, sum_ite_mem, inter_self]

end Finset

namespace LinearMap

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- **Permutation-invariant trilinear forms on at most two coordinates.** Suppose `ι` has at most
two elements and, if `ι` is nonempty, its cardinality is a unit in the commutative ring `K`. A
trilinear form `T` on `ι → K` with `T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w` for every permutation
`σ` of `ι` and all `u`, `v`, `w` of coordinate sum `0` vanishes on these vectors. -/
theorem eq_zero_of_forall_comp_perm_of_card_le_two
    (T : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) →ₗ[K] K)
    (hcard : Nonempty ι → IsUnit (Fintype.card ι : K)) (hle : Fintype.card ι ≤ 2)
    (hT : ∀ σ : Equiv.Perm ι, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      ∀ w ∈ singleParityCheckCode K ι, T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w)
    {u v w : ι → K} (hu : u ∈ singleParityCheckCode K ι) (hv : v ∈ singleParityCheckCode K ι)
    (hw : w ∈ singleParityCheckCode K ι) : T u v w = 0 := by
  classical
  rcases le_or_gt (Fintype.card ι) 1 with h1 | h1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1
    simp [eq_zero_of_mem_singleParityCheckCode hu]
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
  have hcard2 : Fintype.card ι = 2 := by omega
  have h2 : IsUnit (2 : K) := by exact_mod_cast hcard2 ▸ hcard ⟨a⟩
  have hy (y : ι) : y = a ∨ y = b := by
    by_contra! hy
    exact (Fintype.two_lt_card_iff.2 ⟨a, b, y, hab, hy.1.symm, hy.2.symm⟩).ne' hcard2
  -- On two coordinates the transposition maps every vector of coordinate sum `0` to its negative.
  have hneg (x : ι → K) (hx : x ∈ singleParityCheckCode K ι) : x ∘ Equiv.swap a b = -x := by
    have hsum : x a + x b = 0 := by
      rw [← (mem_singleParityCheckCode K ι).1 hx,
        Fintype.sum_eq_add a b hab fun y h ↦ ((hy y).elim h.1 h.2).elim]
    funext y
    rcases hy y with rfl | rfl
    · simp [eq_neg_of_add_eq_zero_right hsum]
    · simp [eq_neg_of_add_eq_zero_left hsum]
  have h := hT (Equiv.swap a b) u hu v hv w hw
  simp only [hneg u hu, hneg v hv, hneg w hw, map_neg, LinearMap.neg_apply, neg_neg] at h
  rw [neg_eq_iff_add_eq_zero, ← two_mul] at h
  exact h2.mul_right_eq_zero.1 h

/-- **Permutation-invariant trilinear forms on the vectors of coordinate sum zero.** Suppose `ι`
is empty or its cardinality is a unit in the commutative ring `K`. A trilinear form `T` on
`ι → K` with `T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w` for every permutation `σ` of `ι` and all `u`,
`v`, `w` of coordinate sum `0` is, on these vectors, a multiple of `∑ i, u i * v i * w i`. No
symmetry of `T` is assumed. -/
theorem exists_eq_mul_sum_mul_mul_of_forall_comp_perm
    (T : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) →ₗ[K] K)
    (hcard : Nonempty ι → IsUnit (Fintype.card ι : K))
    (hT : ∀ σ : Equiv.Perm ι, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      ∀ w ∈ singleParityCheckCode K ι, T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w) :
    ∃ a : K, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      ∀ w ∈ singleParityCheckCode K ι, T u v w = a * ∑ i, u i * v i * w i := by
  classical
  rcases le_or_gt (Fintype.card ι) 2 with hle | hlt
  · exact ⟨0, fun u hu v hv w hw ↦ by
      rw [zero_mul, T.eq_zero_of_forall_comp_perm_of_card_le_two hcard hle hT hu hv hw]⟩
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hlt
  -- The coordinate vectors, projected to coordinate sum `0`, are permuted by the permutations.
  let f : ι → ι → K := fun i ↦ Pi.single i 1 - fun _ ↦ Ring.inverse (Fintype.card ι : K)
  have hf (i : ι) : f i ∈ singleParityCheckCode K ι := by
    simp [f, mem_singleParityCheckCode, sum_sub_distrib, Ring.mul_inverse_cancel _ (hcard ⟨i⟩)]
  have hfσ (σ : Equiv.Perm ι) (i : ι) : f (σ i) ∘ σ = f i := by
    ext j
    simp [f, Pi.single_apply]
  have hu (u : ι → K) (hu : u ∈ singleParityCheckCode K ι) : u = ∑ i, u i • f i := by
    ext j
    rw [mem_singleParityCheckCode] at hu
    simp [f, Pi.single_apply, mul_sub, sum_sub_distrib, ← sum_mul, hu]
  -- The values of `T` on the vectors `f i` depend only on the equality pattern of the indices.
  have ht {n : ℕ} (x y : Fin n → ι) (hx : x.Injective) (hy : y.Injective) (p q r : Fin n) :
      T (f (y p)) (f (y q)) (f (y r)) = T (f (x p)) (f (x q)) (f (x r)) := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair x y hx hy
    rw [← hσ, ← hσ, ← hσ, ← hT σ _ (hf _) _ (hf _) _ (hf _), hfσ, hfσ, hfσ]
  have h1 (i : ι) : Function.Injective ![i] := Function.injective_of_subsingleton _
  have h2 {i j : ι} (h : i ≠ j) : Function.Injective ![i, j] := by
    rw [Matrix.vecCons, Fin.cons_injective_iff]
    simp [h, h1]
  have h3 {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      Function.Injective ![i, j, k] := by
    rw [Matrix.vecCons, Fin.cons_injective_iff]
    simp [hij, hik, h2 hjk]
  refine ⟨T (f a) (f a) (f a) - T (f a) (f a) (f b) - T (f a) (f b) (f a) -
    T (f b) (f a) (f a) + 2 • T (f a) (f b) (f c), fun u hu' v hv' w hw' ↦ ?_⟩
  have hexp : T u v w = ∑ i, ∑ j, ∑ k, u i * v j * w k * T (f i) (f j) (f k) := by
    conv_lhs => rw [hu u hu', hu v hv', apply_sum_smul_sum_smul]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    conv_lhs => rw [hu w hw']
    simp only [map_sum, map_smul, smul_eq_mul, mul_sum, mul_assoc]
  rw [hexp, sum_sum_sum_mul_mul_mul_eq_sum_mul univ ((mem_singleParityCheckCode K ι).1 hu')
    ((mem_singleParityCheckCode K ι).1 hv') ((mem_singleParityCheckCode K ι).1 hw')
    (fun i _ ↦ by simpa using ht ![a] ![i] (h1 a) (h1 i) 0 0 0)
    (fun i _ k _ h ↦ by simpa using ht ![a, b] ![i, k] (h2 hab) (h2 h) 0 0 1)
    (fun i _ j _ h ↦ by simpa using ht ![a, b] ![i, j] (h2 hab) (h2 h) 0 1 0)
    (fun i _ j _ h ↦ by simpa using ht ![b, a] ![i, j] (h2 hab.symm) (h2 h) 0 1 1)
    (fun i _ j _ k _ hij hik hjk ↦ by
      simpa using ht ![a, b, c] ![i, j, k] (h3 hab hac hbc) (h3 hij hik hjk) 0 1 2), mul_comm]

end LinearMap
