/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
public import TauCeti.Analysis.Polynomial.HasseDerivBound
public import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde

/-!
# Hadamard bounds for confluent Vandermonde minors

For a Hasse jet of order `k` at a node `a i`, the Euclidean row norm depends only on
`‖a i‖` and the selected monomial degrees. Keeping the separate binomial weights in
`Matrix.norm_det_submatrix_confluentVandermonde_le` lets degrees below `k` contribute zero.
For the full matrix this bounds the product of pairwise distances with multiplicities.
For `n` simple nodes in the closed unit ball, the product of the pairwise distances is at most
`√n ^ n` (`Matrix.prod_prod_norm_sub_le_sqrt_pow`); for nodes in a closed ball of radius `R` it is
at most `R ^ N * √n ^ n`, with `N` the number of pairs
(`Matrix.prod_prod_norm_sub_le_pow_mul_sqrt_pow`).

See M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, pp. 100–101,
for confluent Vandermonde matrices and Hadamard's inequality.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} {ι : Type*} [Fintype ι]
  {a : Fin r → 𝕜} {m : Fin r → ℕ} {N : Fin r → ℝ}

/-- Euclidean norm of a Hasse jet row on a finite family of monomial columns.
Repeated degrees contribute once for each occurrence. -/
theorem norm_toLp_confluentVandermonde_row (a : Fin r → 𝕜) (m : Fin r → ℕ)
    (x : Σ i, Fin (m i)) (c : ι → Fin (∑ i, m i)) :
    ‖WithLp.toLp 2 (fun j => confluentVandermonde a m (finSigmaFinEquiv x) (c j))‖ =
      √(∑ j, (((c j : ℕ).choose x.2 : ℝ) * ‖a x.1‖ ^ ((c j : ℕ) - x.2)) ^ 2) := by
  simp [PiLp.norm_eq_of_L2, confluentVandermonde_finSigmaFinEquiv, norm_mul, norm_pow]

/-- A radius bound at the selected node bounds the Euclidean norm of its jet row. -/
theorem norm_toLp_confluentVandermonde_row_le {R : Type*} [SeminormedRing R] [NormOneClass R]
    {a : Fin r → R} (x : Σ i, Fin (m i)) (c : ι → Fin (∑ i, m i)) {B : ℝ}
    (hB : ‖a x.1‖ ≤ B) :
    ‖WithLp.toLp 2 (fun j => confluentVandermonde a m (finSigmaFinEquiv x) (c j))‖ ≤
      √(∑ j, (((c j : ℕ).choose x.2 : ℝ) * B ^ ((c j : ℕ) - x.2)) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [PiLp.toLp_apply, confluentVandermonde_apply, Equiv.symm_apply_apply]
  exact (Polynomial.norm_eval_hasseDeriv_X_pow_le x.2 (c j) (a x.1)).trans (by gcongr)

/-- Hadamard's inequality for any square selection of jets and monomials, with a
separate radius for each row. Neither selection needs to be injective. -/
theorem norm_det_submatrix_confluentVandermonde_le [DecidableEq ι]
    (x : ι → Σ i, Fin (m i)) (c : ι → Fin (∑ i, m i)) {B : ι → ℝ}
    (hB : ∀ t, ‖a (x t).1‖ ≤ B t) :
    ‖((confluentVandermonde a m).submatrix (finSigmaFinEquiv ∘ x) c).det‖ ≤
      ∏ t, √(∑ j, (((c j : ℕ).choose (x t).2 : ℝ) *
        B t ^ ((c j : ℕ) - (x t).2)) ^ 2) := by
  refine (norm_det_le_prod_norm_toLp _).trans ?_
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ =>
    norm_toLp_confluentVandermonde_row_le (x t) c (hB t)

/-- The product of node distances weighted by pairs of multiplicities is bounded
by the product of the binomial row bounds, including when some nodes coincide. -/
theorem confluentVandermonde.prod_norm_sub_pow_le_prod_sqrt_of_norm_le
    (hN : ∀ i, ‖a i‖ ≤ N i) (m : Fin r → ℕ) :
    (∏ i, ∏ j, if i < j then ‖a j - a i‖ ^ (m i * m j) else 1) ≤
      ∏ i, ∏ k : Fin (m i), √(∑ j : Fin (∑ i, m i),
        (((j : ℕ).choose k : ℝ) * N i ^ ((j : ℕ) - k)) ^ 2) := by
  have h := norm_det_submatrix_confluentVandermonde_le (m := m) (a := a)
    finSigmaFinEquiv.symm id (fun t => hN (finSigmaFinEquiv.symm t).1)
  simp only [id_eq] at h
  rw [Equiv.self_comp_symm, submatrix_id_id, det_confluentVandermonde,
    finSigmaFinEquiv.symm.prod_comp (fun x => √(∑ j : Fin (∑ i, m i),
      (((j : ℕ).choose x.2 : ℝ) * N x.1 ^ ((j : ℕ) - x.2)) ^ 2))] at h
  simpa [Fintype.prod_sigma, norm_prod, apply_ite norm, norm_pow] using h

/-- **Hadamard's bound for the ordinary Vandermonde determinant.** For `n` nodes in the closed
unit ball, the product of the pairwise distances `∏_{i < j} ‖a j - a i‖` is at most `√n ^ n`. -/
theorem prod_prod_norm_sub_le_sqrt_pow {n : ℕ} (a : Fin n → 𝕜) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖a j - a i‖ ≤ √n ^ n := by
  have hrow (i : Fin n) : ‖WithLp.toLp 2 (vandermonde a i)‖ ≤ √n := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt
      ((Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans_eq (by simp))
    rw [PiLp.toLp_apply, vandermonde_apply, norm_pow, ← pow_mul]
    exact pow_le_one₀ (norm_nonneg _) (ha i)
  calc ∏ i, ∏ j ∈ Finset.Ioi i, ‖a j - a i‖ = ‖(vandermonde a).det‖ := by
        simp only [det_vandermonde, norm_prod]
    _ ≤ ∏ i, ‖WithLp.toLp 2 (vandermonde a i)‖ := norm_det_le_prod_norm_toLp _
    _ ≤ ∏ _i : Fin n, √n := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hrow i
    _ = √n ^ n := by simp

open Finset in
/-- **Hadamard's bound for nodes in a closed ball.** For `n` nodes with `‖a i - c‖ ≤ R`, the
product of the pairwise distances `∏_{i < j} ‖a j - a i‖` is at most `R ^ N * √n ^ n`, where
`N = ∑ i, #(Ioi i)` is the number of pairs. -/
theorem prod_prod_norm_sub_le_pow_mul_sqrt_pow {n : ℕ} (a : Fin n → 𝕜) {c : 𝕜} {R : ℝ}
    (ha : ∀ i, ‖a i - c‖ ≤ R) :
    ∏ i, ∏ j ∈ Ioi i, ‖a j - a i‖ ≤ R ^ (∑ i : Fin n, #(Ioi i)) * √n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hR : 0 ≤ R := (norm_nonneg _).trans (ha ⟨0, hn⟩)
  rcases hR.eq_or_lt with rfl | hR
  · -- All nodes equal `c`, so every factor vanishes.
    have hac (i : Fin n) : a i = c := sub_eq_zero.mp (norm_le_zero_iff.mp (ha i))
    calc ∏ i, ∏ j ∈ Ioi i, ‖a j - a i‖ = 0 ^ (∑ i : Fin n, #(Ioi i)) * 1 := by
          simp [hac, prod_pow_eq_pow_sum]
      _ ≤ _ := by
          gcongr
          exact one_le_pow₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn))
  set u : Fin n → 𝕜 := fun i => (R : 𝕜)⁻¹ * (a i - c)
  have hR' : (R : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hR.ne'
  have hu (i : Fin n) : ‖u i‖ ≤ 1 := by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hR]
    exact inv_mul_le_one_of_le₀ (ha i) hR.le
  have hau (i j : Fin n) : ‖a j - a i‖ = R * ‖u j - u i‖ := by
    rw [← abs_of_pos hR, ← RCLike.norm_ofReal (K := 𝕜), ← norm_mul]
    congr 1
    simp only [u]
    field_simp
    ring
  simp_rw [hau, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
  gcongr
  exact prod_prod_norm_sub_le_sqrt_pow u hu

end Matrix
