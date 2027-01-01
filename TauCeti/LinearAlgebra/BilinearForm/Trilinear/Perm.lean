/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Permutation-invariant trilinear forms on the coordinate-sum-zero subspace

Suppose the number of coordinates is zero or is regular in the commutative ring of scalars. Then a
trilinear form on `ι → K` that is invariant under the coordinate permutations is, on the vectors
of coordinate sum `0`, a multiple of `∑ i, u i * v i * w i`. No symmetry of the form is assumed.
This is the trilinear analogue of `LinearMap.BilinForm.exists_eq_mul_sum_mul_of_forall_comp_perm`.

## Main results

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

namespace LinearMap

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- **Permutation-invariant trilinear forms on at most two coordinates.** Suppose `ι` has at most
two elements and, if `ι` is nonempty, its cardinality is regular in the commutative ring `K`. A
trilinear form `T` on `ι → K` with `T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w` for every permutation
`σ` of `ι` and all `u`, `v`, `w` of coordinate sum `0` vanishes on these vectors. -/
theorem eq_zero_of_forall_comp_perm_of_card_le_two
    (T : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) →ₗ[K] K)
    (hcard : Nonempty ι → IsLeftRegular (Fintype.card ι : K)) (hle : Fintype.card ι ≤ 2)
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
  have h2 : IsLeftRegular (2 : K) := by exact_mod_cast hcard2 ▸ hcard ⟨a⟩
  have hn : Nat.card ι ≤ 2 := by simpa using hle
  -- On two coordinates the transposition maps every vector of coordinate sum `0` to its negative.
  have hneg (x : ι → K) (hx : x ∈ singleParityCheckCode K ι) : x ∘ Equiv.swap a b = -x := by
    have hsum : x a + x b = 0 := by
      rw [← (mem_singleParityCheckCode K ι).1 hx,
        Fintype.sum_eq_add_of_natCard_le_two hn hab x]
    funext y
    rcases Finite.eq_or_eq_of_card_le_two hn hab y with rfl | rfl
    · simp [eq_neg_of_add_eq_zero_right hsum]
    · simp [eq_neg_of_add_eq_zero_left hsum]
  have h := hT (Equiv.swap a b) u hu v hv w hw
  simp only [hneg u hu, hneg v hv, hneg w hw, map_neg, LinearMap.neg_apply, neg_neg] at h
  exact h2.isSMulRegular.eq_zero_of_eq_neg h.symm

/-- On more than two coordinates, if `T` is permutation invariant on zero-sum vectors,
then `(#ι)^3 * T u v w` is a fixed multiple of `∑ i, u i * v i * w i` on these vectors,
without any regularity assumption on `#ι`. -/
private theorem exists_card_pow_mul_eq_mul_sum_of_forall_comp_perm
    (T : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) →ₗ[K] K)
    (hlt : 2 < Fintype.card ι)
    (hT : ∀ σ : Equiv.Perm ι, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      ∀ w ∈ singleParityCheckCode K ι, T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w) :
    ∃ a : K, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      ∀ w ∈ singleParityCheckCode K ι,
        (Fintype.card ι : K) ^ 3 * T u v w = a * ∑ i, u i * v i * w i := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hlt
  obtain ⟨f, hf, hfσ, hu⟩ := exists_smul_eq_sum_smul_singleParityCheckCode
    K ι (Fintype.card ι) 1 (fun _ ↦ mul_one _)
  -- The values of `T` on the vectors `f i` depend only on the equality pattern of the indices.
  have ht {n : ℕ} (x y : Fin n → ι) (hx : x.Injective) (hy : y.Injective) (p q r : Fin n) :
      T (f (y p)) (f (y q)) (f (y r)) = T (f (x p)) (f (x q)) (f (x r)) := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair x y hx hy
    rw [← hσ, ← hσ, ← hσ, ← hT σ _ (hf _) _ (hf _) _ (hf _), hfσ, hfσ, hfσ]
  have h1 (i : ι) : Function.Injective ![i] := Function.injective_of_subsingleton _
  have h2 {i j : ι} (h : i ≠ j) : Function.Injective ![i, j] :=
    Matrix.injective_pair_iff_ne.2 h
  have h3 {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      Function.Injective ![i, j, k] := by
    rw [Matrix.vecCons, Fin.cons_injective_iff]
    simp [hij, hik, h2 hjk]
  refine ⟨T (f a) (f a) (f a) - T (f a) (f a) (f b) - T (f a) (f b) (f a) -
    T (f b) (f a) (f a) + 2 • T (f a) (f b) (f c), fun u hu' v hv' w hw' ↦ ?_⟩
  have hexp : (Fintype.card ι : K) ^ 3 * T u v w =
      ∑ i, ∑ j, ∑ k, u i * v j * w k * T (f i) (f j) (f k) := by
    let n : K := Fintype.card ι
    have hscale : n ^ 3 * T u v w = T (n • u) (n • v) (n • w) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_succ, pow_zero, one_mul,
        mul_assoc]
    rw [hscale]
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

/-- **Permutation-invariant trilinear forms on the vectors of coordinate sum zero.** Suppose `ι`
is empty or its cardinality is regular in the commutative ring `K`. A trilinear form `T` on
`ι → K` with `T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w` for every permutation `σ` of `ι` and all `u`,
`v`, `w` of coordinate sum `0` is, on these vectors, a multiple of `∑ i, u i * v i * w i`. No
symmetry of `T` is assumed. -/
theorem exists_eq_mul_sum_mul_mul_of_forall_comp_perm
    (T : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) →ₗ[K] K)
    (hcard : Nonempty ι → IsLeftRegular (Fintype.card ι : K))
    (hT : ∀ σ : Equiv.Perm ι, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      ∀ w ∈ singleParityCheckCode K ι, T (u ∘ σ) (v ∘ σ) (w ∘ σ) = T u v w) :
    ∃ a : K, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      ∀ w ∈ singleParityCheckCode K ι, T u v w = a * ∑ i, u i * v i * w i := by
  classical
  rcases le_or_gt (Fintype.card ι) 2 with hle | hlt
  · exact ⟨0, fun u hu v hv w hw ↦ by
      rw [zero_mul, T.eq_zero_of_forall_comp_perm_of_card_le_two hcard hle hT hu hv hw]⟩
  obtain ⟨a, ha⟩ := T.exists_card_pow_mul_eq_mul_sum_of_forall_comp_perm hlt hT
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ :=
    exists_mem_singleParityCheckCode_mul_mul_eq_single K ι hlt i
  have he := ha x hx y hy z hz
  have hsum : ∑ j, x j * y j * z j = 1 := by simp [hxyz]
  rw [hsum, mul_one] at he
  refine ⟨T x y z, fun u hu v hv w hw ↦ ?_⟩
  apply (hcard ⟨i⟩).pow 3
  dsimp only
  rw [ha u hu v hv w hw, ← mul_assoc, he]

end LinearMap
