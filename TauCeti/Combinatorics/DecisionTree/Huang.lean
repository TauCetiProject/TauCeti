/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Combinatorics.DecisionTree.Sensitivity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Huang's theorem on induced subgraphs of the cube

The inputs `x : Fin n → Bool` are the vertices of the cube `{0, 1}ⁿ`, and the neighbours of `x`
are the inputs `flipBlock x {i}` that differ from `x` in exactly one variable `i`. This file
proves that a set `H` of more than half of the vertices, that is `2 ^ n < 2 * #H`, contains a
vertex with at least `√n` neighbours in `H`. For `n = 0` the statement says `0 ≤ 0`.

The proof uses the signed adjacency operator `A` of the cube on the real functions on the
inputs, `(A v) x = ∑ i, (-1) ^ #{j < i | x j} * v (flipBlock x {i})`. It satisfies `A² = n`:
the two paths of length two between inputs that differ in the variables `i < k` carry opposite
signs. Hence `(A - √n) (A + √n) = 0`, and by rank-nullity the kernels of `A - √n` and of
`A + √n` have dimensions that add up to at least `2 ^ n`. One of them, `E`, has dimension at
least `2 ^ (n - 1)`, so `E` contains a nonzero function `v` that vanishes outside `H`. At an input
`x` where `|v x|` is largest, `x ∈ H` and
`√n * |v x| = |(A v) x| ≤ #{i | flipBlock x {i} ∈ H} * |v x|`.

## Main statements

* `TauCeti.exists_sqrt_le_card_flipBlock_mem`: a set of more than half of the inputs contains an
  input with at least `√n` neighbours in the set.

## References

* Hao Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Annals of Mathematics 190 (2019), 949–955; arXiv:1907.00847, version 1, Theorem 1.1 (p. 1)
  and Lemma 2.2 (p. 3), whose recursive matrices are the operator here up to the order of the
  coordinates.
-/

public section

open Finset Module

namespace TauCeti

variable {n : ℕ}

/-- The sign `(-1) ^ #{j < i | x j}` of the edge between `x` and its neighbour in direction `i`
in the signed adjacency operator of the cube. -/
private noncomputable def cubeSign (i : Fin n) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ Iio i, if x j then -1 else 1

/-- The square of a cube sign is `1`. -/
private theorem cubeSign_mul_self (i : Fin n) (x : Fin n → Bool) :
    cubeSign i x * cubeSign i x = 1 := by
  rw [cubeSign, ← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ by cases x j <;> norm_num

/-- A cube sign has absolute value `1`. -/
private theorem abs_cubeSign (i : Fin n) (x : Fin n → Bool) : |cubeSign i x| = 1 := by
  rw [cubeSign, abs_prod]
  exact prod_eq_one fun j _ ↦ by cases x j <;> norm_num

/-- Flipping a variable `i ≥ k` does not change the sign in direction `k`. -/
private theorem cubeSign_bitFlip_of_le {i k : Fin n} (h : k ≤ i) (x : Fin n → Bool) :
    cubeSign k (bitFlip i x) = cubeSign k x :=
  prod_congr rfl fun j hj ↦ by
    rw [bitFlip_apply_of_ne ((mem_Iio.1 hj).trans_le h).ne]

/-- Flipping a variable `i < k` changes the sign in direction `k`. -/
private theorem cubeSign_bitFlip_of_lt {i k : Fin n} (h : i < k) (x : Fin n → Bool) :
    cubeSign k (bitFlip i x) = -cubeSign k x := by
  have hi : i ∈ Iio k := mem_Iio.2 h
  rw [cubeSign, cubeSign, ← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hi, bitFlip_apply_self,
    prod_congr rfl fun j hj ↦ by rw [bitFlip_apply_of_ne (ne_of_mem_erase hj)]]
  cases x i <;> simp

/-- The signed adjacency operator of the cube:
`(A v) x = ∑ i, cubeSign i x * v (bitFlip i x)`. -/
private noncomputable def signedAdj (n : ℕ) : Module.End ℝ ((Fin n → Bool) → ℝ) where
  toFun v x := ∑ i, cubeSign i x * v (bitFlip i x)
  map_add' v w := by
    ext x
    simp [mul_add, sum_add_distrib]
  map_smul' c v := by
    ext x
    simp [mul_sum, mul_left_comm]

/-- The value of the signed adjacency operator at an input. -/
private theorem signedAdj_apply (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    signedAdj n v x = ∑ i, cubeSign i x * v (bitFlip i x) :=
  rfl

/-- The two paths of length two from `x` that flip two different variables carry opposite
signs. -/
private theorem cubeSign_mul_cubeSign_bitFlip_comm {i k : Fin n} (h : i ≠ k)
    (x : Fin n → Bool) :
    cubeSign k x * cubeSign i (bitFlip k x) = -(cubeSign i x * cubeSign k (bitFlip i x)) := by
  rcases h.lt_or_gt with h | h
  · rw [cubeSign_bitFlip_of_le h.le, cubeSign_bitFlip_of_lt h]
    ring
  · rw [cubeSign_bitFlip_of_lt h, cubeSign_bitFlip_of_le h.le]
    ring

/-- A square array of reals with all diagonal entries `a` and with `t k i = -t i k` off the
diagonal has sum `n * a`. -/
private theorem sum_sum_eq_of_antisymm {t : Fin n → Fin n → ℝ} {a : ℝ}
    (hdiag : ∀ i, t i i = a) (hanti : ∀ i k, i ≠ k → t k i = -t i k) :
    ∑ i, ∑ k, t i k = n * a := by
  have hsplit : ∀ i k, t i k = (if i = k then a else 0) + (if i = k then 0 else t i k) := by
    intro i k
    by_cases h : i = k
    · subst h
      simp [hdiag]
    · simp [h]
  have hoff : ∀ i k, (if i = k then 0 else t i k) = -(if k = i then 0 else t k i) := by
    intro i k
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, hanti i k h]
  have hzero : ∑ i, ∑ k, (if i = k then 0 else t i k) = 0 := by
    have h : ∑ i, ∑ k, (if i = k then 0 else t i k) =
        -∑ i, ∑ k, (if i = k then 0 else t i k) := by
      rw [← sum_neg_distrib]
      conv_lhs => rw [sum_comm]
      exact sum_congr rfl fun k _ ↦ by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i _ ↦ hoff i k
    linarith
  rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ hsplit i k]
  simp [sum_add_distrib, hzero]

/-- The signed adjacency operator squares to `n`. -/
private theorem signedAdj_signedAdj (v : (Fin n → Bool) → ℝ) :
    signedAdj n (signedAdj n v) = (n : ℝ) • v := by
  ext x
  simp only [signedAdj_apply, mul_sum, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
  refine sum_sum_eq_of_antisymm (fun i ↦ ?_) fun i k h ↦ ?_
  · rw [cubeSign_bitFlip_of_le le_rfl, cubeSign_mul_self, one_mul, bitFlip_bitFlip]
  · rw [cubeSign_mul_cubeSign_bitFlip_comm h, ← Equiv.Perm.mul_apply,
      (commute_bitFlip i k).eq, Equiv.Perm.mul_apply]
    ring

/-- One of the kernels of `A - √n` and of `A + √n` has dimension at least `2 ^ (n - 1)`. -/
private theorem exists_two_pow_le_two_mul_finrank_ker :
    ∃ c : ℝ, |c| = √(n : ℝ) ∧
      2 ^ n ≤ 2 * finrank ℝ (LinearMap.ker (signedAdj n - c • LinearMap.id)) := by
  set A := signedAdj n
  set c := √(n : ℝ)
  have hcomp : (A - c • LinearMap.id) ∘ₗ (A + c • LinearMap.id) = 0 := by
    have hc : c * c = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, signedAdj_signedAdj,
      LinearMap.zero_apply, A, ← hc]
    module
  have hrank := (A + c • LinearMap.id).finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono (LinearMap.range_le_ker_iff.2 hcomp)
  rw [finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    at hrank
  by_cases h : 2 ^ n ≤ 2 * finrank ℝ (LinearMap.ker (A - c • LinearMap.id))
  · exact ⟨c, abs_of_nonneg (Real.sqrt_nonneg _), h⟩
  · refine ⟨-c, by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)], ?_⟩
    have hneg : A - (-c) • LinearMap.id = A + c • LinearMap.id := by
      ext v x
      simp
    rw [hneg]
    omega

/-- **Huang's theorem.** A set `H` of more than half of the inputs on `n` variables contains an
input `x` with at least `√n` neighbours `flipBlock x {i}` in `H`. -/
theorem exists_sqrt_le_card_flipBlock_mem (H : Finset (Fin n → Bool)) (hH : 2 ^ n < 2 * #H) :
    ∃ x ∈ H, √(n : ℝ) ≤ (#{i | flipBlock x {i} ∈ H} : ℝ) := by
  obtain ⟨c, hc, hE⟩ := exists_two_pow_le_two_mul_finrank_ker (n := n)
  set E := LinearMap.ker (signedAdj n - c • LinearMap.id)
  -- The restriction of the functions of `E` to the inputs outside `H`.
  set R := (LinearMap.funLeft ℝ ℝ (Subtype.val : {y // y ∉ H} → Fin n → Bool)) ∘ₗ E.subtype
  have hcard : Fintype.card {y // y ∉ H} + #H = 2 ^ n := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.sub_add_cancel (by simpa using H.card_le_univ)]
  have hlt : finrank ℝ ({y // y ∉ H} → ℝ) < finrank ℝ E := by
    rw [finrank_fintype_fun_eq_card]
    omega
  obtain ⟨⟨v, hvE⟩, hvR, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := R) hlt)
  have hv0 : v ≠ 0 := fun h ↦ hv0 (by simp [h])
  have hvH : ∀ y ∉ H, v y = 0 := fun y hy ↦ by
    simpa [R] using congr_fun (LinearMap.mem_ker.1 hvR) ⟨y, hy⟩
  have hAv : signedAdj n v = c • v := sub_eq_zero.1 (LinearMap.mem_ker.1 hvE)
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun y ↦ |v y|) univ_nonempty
  have hxpos : 0 < |v x| := by
    by_contra! h
    exact hv0 (funext fun y ↦ abs_nonpos_iff.1 ((hx y (mem_univ y)).trans h))
  have hxH : x ∈ H := by
    by_contra h
    simp [hvH x h] at hxpos
  refine ⟨x, hxH, le_of_mul_le_mul_right ?_ hxpos⟩
  calc √(n : ℝ) * |v x| = |signedAdj n v x| := by
        rw [hAv, Pi.smul_apply, smul_eq_mul, abs_mul, hc]
    _ ≤ ∑ i, |v (bitFlip i x)| := by
        rw [signedAdj_apply]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
        rw [abs_mul, abs_cubeSign, one_mul]
    _ = ∑ i with flipBlock x {i} ∈ H, |v (bitFlip i x)| := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [flipBlock_singleton] at h
          simp [hvH _ h]
    _ ≤ ∑ i with flipBlock x {i} ∈ H, |v x| := sum_le_sum fun i _ ↦ hx _ (mem_univ _)
    _ = (#{i | flipBlock x {i} ∈ H} : ℝ) * |v x| := by
        rw [sum_const, nsmul_eq_mul]

end TauCeti
