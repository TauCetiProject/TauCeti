/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.LinearAlgebra.Matrix.Krylov
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Conjugate gradient iterates

Let `A` be a positive definite matrix, `b` a vector and `x₀` a starting vector, with initial
residual `r₀ = b − A x₀`. The `k`-th iterate of the conjugate gradient method of Hestenes and
Stiefel is the point `x` of the affine Krylov space `x₀ + K_k(A, r₀)` whose error `x − A⁻¹ b` has
the least energy norm `‖·‖_A`. This file takes that minimisation property as the definition,
`Matrix.IsCGIterate A b x₀ k x`, rather than the recurrence that computes the iterates, and
develops the properties of the iterates that follow from it.

* The `k`-th iterate exists and is unique (`Matrix.existsUnique_isCGIterate`), and it is
  characterised by the Galerkin condition: its residual `b − A x` is orthogonal to `K_k(A, r₀)`
  (`Matrix.isCGIterate_iff`).
* The residuals of the iterates are mutually orthogonal, and their steps `x (k + 1) − x k` are
  mutually conjugate with respect to `A` (`Matrix.star_residual_dotProduct_residual_eq_zero`,
  `Matrix.star_step_dotProduct_mulVec_step_eq_zero`).
* The error of the `k`-th iterate is `p(A) e₀`, `e₀ = x₀ − A⁻¹ b`, for a polynomial `p` of
  degree at most `k` with `p(0) = 1`, and its energy norm is at most that of `p(A) e₀` for every
  such `p` (`Matrix.IsCGIterate.exists_sub_inv_mulVec_eq_aeval_mulVec`,
  `Matrix.IsCGIterate.energyNorm_le_energyNorm_aeval_mulVec`). Bounding `p` on the spectrum of
  `A` turns this into convergence bounds.
* The method terminates: once `k` reaches the grade of `r₀`, the dimension of the largest Krylov
  space of `r₀`, the `k`-th iterate is the solution `A⁻¹ b` (`Matrix.IsCGIterate.eq_of_finrank_le`);
  in particular this holds for `k` at least the size of `A`.

## Main definitions

* `Matrix.IsCGIterate A b x₀ k x`: `x` is a `k`-th conjugate gradient iterate for `A x = b` from
  `x₀`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003: Proposition 5.2
  (the Galerkin characterisation of the energy-norm minimiser), Proposition 6.20 (orthogonality of
  the residuals and conjugacy of the search directions) and Lemma 6.28 (polynomial optimality).
* J. R. Shewchuk, *An Introduction to the Conjugate Gradient Method Without the Agonizing Pain*,
  Edition 1¼, Carnegie Mellon University, 1994, §8 (orthogonality of the residuals) and §9.1
  (finite termination).
-/

public section

open Module Polynomial RCLike
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- `x` is a `k`-th conjugate gradient iterate for `A x = b` from `x₀`: it lies in the affine
Krylov space `x₀ + K_k(A, b − A x₀)` and the energy norm of its error `x − A⁻¹ b` is least among
the points of that space. -/
def IsCGIterate (A : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) (x : ι → 𝕜) : Prop :=
  x - x₀ ∈ krylov A (b - A *ᵥ x₀) k ∧
    ∀ y, y - x₀ ∈ krylov A (b - A *ᵥ x₀) k →
      energyNorm A (x - A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b)

variable {A : Matrix ι ι 𝕜} {b x₀ x y : ι → 𝕜} {k : ℕ}

/-- Unfolding lemma for `Matrix.IsCGIterate`. -/
theorem isCGIterate_def : IsCGIterate A b x₀ k x ↔ x - x₀ ∈ krylov A (b - A *ᵥ x₀) k ∧
    ∀ y, y - x₀ ∈ krylov A (b - A *ᵥ x₀) k →
      energyNorm A (x - A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b) :=
  Iff.rfl

/-- A conjugate gradient iterate lies in the affine Krylov space `x₀ + K_k(A, b − A x₀)`. -/
theorem IsCGIterate.sub_mem_krylov (hx : IsCGIterate A b x₀ k x) :
    x - x₀ ∈ krylov A (b - A *ᵥ x₀) k :=
  hx.1

/-- The error of a conjugate gradient iterate has the least energy norm on the affine Krylov
space `x₀ + K_k(A, b − A x₀)`. -/
theorem IsCGIterate.energyNorm_le (hx : IsCGIterate A b x₀ k x)
    (hy : y - x₀ ∈ krylov A (b - A *ᵥ x₀) k) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b) :=
  hx.2 y hy

/-- The only `0`-th conjugate gradient iterate is the starting vector. -/
@[simp]
theorem isCGIterate_zero_iff : IsCGIterate A b x₀ 0 x ↔ x = x₀ := by
  simp only [IsCGIterate, krylov_zero, Submodule.mem_bot, sub_eq_zero]
  exact ⟨And.left, fun h ↦ ⟨h, fun y hy ↦ by rw [h, hy]⟩⟩

/-- The residual `b − A x` of a conjugate gradient iterate lies in `K_(k+1)(A, b − A x₀)`. -/
theorem IsCGIterate.residual_mem_krylov (hx : IsCGIterate A b x₀ k x) :
    b - A *ᵥ x ∈ krylov A (b - A *ᵥ x₀) (k + 1) := by
  have h : b - A *ᵥ x = (b - A *ᵥ x₀) - A *ᵥ (x - x₀) := by rw [mulVec_sub]; abel
  rw [h]
  exact sub_mem (self_mem_krylov k.succ_pos) (mulVec_mem_krylov_succ hx.1)

/-- For invertible `A`, multiplying the error `z − A⁻¹ b` by `A` gives minus the residual
`b − A z`. -/
private theorem mulVec_sub_inv_mulVec (hA : IsUnit A) (z : ι → 𝕜) :
    A *ᵥ (z - A⁻¹ *ᵥ b) = -(b - A *ᵥ z) := by
  rw [mulVec_sub, mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).1 hA), neg_sub]

/-- If `x'` satisfies the Galerkin condition on a subspace `K`, then for every `y ∈ x' + K` the
squared energy norm of the error splits as `‖y − A⁻¹ b‖_A² = ‖x' − A⁻¹ b‖_A² + ‖y − x'‖_A²`. -/
private theorem energyNorm_sub_inv_mulVec_sq (hA : A.PosDef) {K : Submodule 𝕜 (ι → 𝕜)}
    {x' : ι → 𝕜} (hx' : ∀ v ∈ K, star v ⬝ᵥ (b - A *ᵥ x') = 0) (hy : y - x' ∈ K) :
    energyNorm A (y - A⁻¹ *ᵥ b) ^ 2 =
      energyNorm A (x' - A⁻¹ *ᵥ b) ^ 2 + energyNorm A (y - x') ^ 2 := by
  have hcross : star (x' - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (y - x')) = 0 := by
    rw [← hA.isHermitian.star_dotProduct_mulVec_comm (y - x'), mulVec_sub_inv_mulVec hA.isUnit,
      dotProduct_neg, hx' _ hy, neg_zero, star_zero]
  have h := hA.posSemidef.energyNorm_add_sq (x' - A⁻¹ *ᵥ b) (y - x')
  rwa [sub_add_sub_cancel', hcross, map_zero, mul_zero, add_zero] at h

/-- A point of `x₀ + K_k(A, b − A x₀)` whose residual is orthogonal to `K_k(A, b − A x₀)` is a
conjugate gradient iterate. -/
private theorem isCGIterate_of_forall_star_dotProduct_eq_zero (hA : A.PosDef)
    (hx : x - x₀ ∈ krylov A (b - A *ᵥ x₀) k)
    (horth : ∀ v ∈ krylov A (b - A *ᵥ x₀) k, star v ⬝ᵥ (b - A *ᵥ x) = 0) :
    IsCGIterate A b x₀ k x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  have h := energyNorm_sub_inv_mulVec_sq hA horth (y := y) (by
    simpa using sub_mem hy hx)
  exact pow_le_pow_iff_left₀ (energyNorm_nonneg _ _) (energyNorm_nonneg _ _) two_ne_zero |>.1 <|
    h ▸ le_add_of_nonneg_right (sq_nonneg _)

/-- For positive definite `A` there is a point of `x₀ + K_k(A, b − A x₀)` whose residual is
orthogonal to `K_k(A, b − A x₀)`. -/
private theorem exists_forall_star_dotProduct_eq_zero (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    ∃ x, x - x₀ ∈ krylov A (b - A *ᵥ x₀) k ∧
      ∀ v ∈ krylov A (b - A *ᵥ x₀) k, star v ⬝ᵥ (b - A *ᵥ x) = 0 := by
  obtain ⟨p, hp, hpo⟩ :=
    hA.exists_mem_forall_star_dotProduct_mulVec_sub_eq_zero (krylov A (b - A *ᵥ x₀) k)
      (x₀ - A⁻¹ *ᵥ b)
  refine ⟨x₀ - p, by simpa using hp, fun v hv ↦ ?_⟩
  have h := hpo v hv
  rwa [sub_right_comm, mulVec_sub_inv_mulVec hA.isUnit, dotProduct_neg, neg_eq_zero] at h

/-- A conjugate gradient iterate equals every point of `x₀ + K_k(A, b − A x₀)` whose residual
is orthogonal to `K_k(A, b − A x₀)`. -/
private theorem IsCGIterate.eq_of_forall_star_dotProduct_eq_zero (hA : A.PosDef)
    (hx : IsCGIterate A b x₀ k x) {x' : ι → 𝕜} (hx' : x' - x₀ ∈ krylov A (b - A *ᵥ x₀) k)
    (horth : ∀ v ∈ krylov A (b - A *ᵥ x₀) k, star v ⬝ᵥ (b - A *ᵥ x') = 0) : x = x' := by
  have h := energyNorm_sub_inv_mulVec_sq hA horth (y := x) (by
    simpa using sub_mem hx.1 hx')
  have hle := pow_le_pow_left₀ (energyNorm_nonneg _ _) (hx.energyNorm_le hx') 2
  have hzero : energyNorm A (x - x') = 0 := by nlinarith [energyNorm_nonneg A (x - x')]
  exact sub_eq_zero.1 (hA.energyNorm_eq_zero_iff.1 hzero)

/-- **The Galerkin characterisation.** For positive definite `A`, a point `x` is the `k`-th
conjugate gradient iterate if and only if it lies in `x₀ + K_k(A, b − A x₀)` and its residual
`b − A x` is orthogonal to `K_k(A, b − A x₀)`. -/
theorem isCGIterate_iff (hA : A.PosDef) :
    IsCGIterate A b x₀ k x ↔ x - x₀ ∈ krylov A (b - A *ᵥ x₀) k ∧
      ∀ v ∈ krylov A (b - A *ᵥ x₀) k, star v ⬝ᵥ (b - A *ᵥ x) = 0 := by
  refine ⟨fun hx ↦ ⟨hx.1, ?_⟩, fun h ↦ isCGIterate_of_forall_star_dotProduct_eq_zero hA h.1 h.2⟩
  obtain ⟨x', hx', horth⟩ := exists_forall_star_dotProduct_eq_zero hA b x₀ k
  exact hx.eq_of_forall_star_dotProduct_eq_zero hA hx' horth ▸ horth

/-- For positive definite `A`, the residual `b − A x` of the `k`-th conjugate gradient iterate is
orthogonal to `K_k(A, b − A x₀)`. -/
theorem IsCGIterate.star_dotProduct_residual_eq_zero (hA : A.PosDef)
    (hx : IsCGIterate A b x₀ k x) {v : ι → 𝕜} (hv : v ∈ krylov A (b - A *ᵥ x₀) k) :
    star v ⬝ᵥ (b - A *ᵥ x) = 0 :=
  ((isCGIterate_iff hA).1 hx).2 v hv

/-- For positive definite `A`, the `k`-th conjugate gradient iterate exists and is unique. -/
theorem existsUnique_isCGIterate (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    ∃! x, IsCGIterate A b x₀ k x := by
  obtain ⟨x', hx', horth⟩ := exists_forall_star_dotProduct_eq_zero hA b x₀ k
  exact ⟨x', isCGIterate_of_forall_star_dotProduct_eq_zero hA hx' horth,
    fun _ hx ↦ hx.eq_of_forall_star_dotProduct_eq_zero hA hx' horth⟩

/-- For positive definite `A`, two `k`-th conjugate gradient iterates are equal. -/
theorem IsCGIterate.unique (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x)
    (hy : IsCGIterate A b x₀ k y) : x = y :=
  (existsUnique_isCGIterate hA b x₀ k).unique hx hy

/-- The step `x (i + 1) − x i` between consecutive conjugate gradient iterates lies in
`K_(i+1)(A, b − A x₀)`. -/
private theorem step_mem_krylov {x : ℕ → ι → 𝕜} (hx : ∀ k, IsCGIterate A b x₀ k (x k)) (i : ℕ) :
    x (i + 1) - x i ∈ krylov A (b - A *ᵥ x₀) (i + 1) := by
  have h : x (i + 1) - x i = (x (i + 1) - x₀) - (x i - x₀) := by abel
  rw [h]
  exact sub_mem (hx (i + 1)).1 (krylov_mono _ _ i.le_succ (hx i).1)

/-- **Orthogonality of the residuals.** For positive definite `A`, the residuals `b − A x i` and
`b − A x j` of distinct conjugate gradient iterates are orthogonal. -/
theorem star_residual_dotProduct_residual_eq_zero (hA : A.PosDef) {x : ℕ → ι → 𝕜}
    (hx : ∀ k, IsCGIterate A b x₀ k (x k)) {i j : ℕ} (hij : i ≠ j) :
    star (b - A *ᵥ x i) ⬝ᵥ (b - A *ᵥ x j) = 0 := by
  have key {i j : ℕ} (hij : i < j) : star (b - A *ᵥ x i) ⬝ᵥ (b - A *ᵥ x j) = 0 :=
    (hx j).star_dotProduct_residual_eq_zero hA (krylov_mono _ _ hij (hx i).residual_mem_krylov)
  rcases hij.lt_or_gt with h | h
  · exact key h
  · rw [star_dotProduct, key h, star_zero]

/-- **Conjugacy of the steps.** For positive definite `A`, the steps `x (i + 1) − x i` and
`x (j + 1) − x j` of the conjugate gradient iterates are `A`-conjugate for `i ≠ j`. -/
theorem star_step_dotProduct_mulVec_step_eq_zero (hA : A.PosDef) {x : ℕ → ι → 𝕜}
    (hx : ∀ k, IsCGIterate A b x₀ k (x k)) {i j : ℕ} (hij : i ≠ j) :
    star (x (i + 1) - x i) ⬝ᵥ (A *ᵥ (x (j + 1) - x j)) = 0 := by
  have key {i j : ℕ} (hij : i < j) :
      star (x (i + 1) - x i) ⬝ᵥ (A *ᵥ (x (j + 1) - x j)) = 0 := by
    have hi := krylov_mono _ _ hij (step_mem_krylov hx i)
    have h : A *ᵥ (x (j + 1) - x j) = (b - A *ᵥ x j) - (b - A *ᵥ x (j + 1)) := by
      rw [mulVec_sub]; abel
    rw [h, dotProduct_sub, (hx j).star_dotProduct_residual_eq_zero hA hi,
      (hx (j + 1)).star_dotProduct_residual_eq_zero hA (krylov_mono _ _ j.le_succ hi), sub_zero]
  rcases hij.lt_or_gt with h | h
  · exact key h
  · rw [← hA.isHermitian.star_dotProduct_mulVec_comm, key h, star_zero]

/-- **Polynomial form of the error.** For invertible `A`, the error of a `k`-th conjugate gradient
iterate is `p(A) e₀`, where `e₀ = x₀ − A⁻¹ b`, for a polynomial `p` of degree at most `k` with
`p(0) = 1`. -/
theorem IsCGIterate.exists_sub_inv_mulVec_eq_aeval_mulVec (hA : IsUnit A)
    (hx : IsCGIterate A b x₀ k x) :
    ∃ p : 𝕜[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      x - A⁻¹ *ᵥ b = aeval A p *ᵥ (x₀ - A⁻¹ *ᵥ b) := by
  obtain ⟨q, hq, hqx⟩ := mem_krylov_iff.1 hx.1
  refine ⟨1 - q * X, ?_, by simp, ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [natDegree_mul_X hq0]
      exact (natDegree_lt_iff_degree_lt hq0).2 hq
  · -- `A e₀ = −r₀`, so `(1 − q(A) A) e₀ = e₀ + q(A) r₀ = e₀ + (x − x₀)`.
    have hqx' : aeval A q *ᵥ (A *ᵥ x₀ - b) = x₀ - x := by
      rw [← neg_sub, mulVec_neg, hqx, neg_sub]
    simp [sub_mulVec, ← mulVec_mulVec, mulVec_sub_inv_mulVec hA, hqx']

/-- **Polynomial optimality.** For invertible `A`, the error of a `k`-th conjugate gradient iterate
has energy norm at most that of `p(A) e₀`, where `e₀ = x₀ − A⁻¹ b`, for every polynomial `p` of
degree at most `k` with `p(0) = 1`. -/
theorem IsCGIterate.energyNorm_le_energyNorm_aeval_mulVec (hA : IsUnit A)
    (hx : IsCGIterate A b x₀ k x) {p : 𝕜[X]} (hp : p.natDegree ≤ k) (hp0 : p.eval 0 = 1) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤ energyNorm A (aeval A p *ᵥ (x₀ - A⁻¹ *ᵥ b)) := by
  have hpne : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have hsplit : p = divX p * X + 1 := by
    conv_lhs => rw [← divX_mul_X_add p]
    rw [coeff_zero_eq_eval_zero, hp0, map_one]
  have hmem : aeval A (-divX p) *ᵥ (b - A *ᵥ x₀) ∈ krylov A (b - A *ᵥ x₀) k :=
    aeval_mulVec_mem_krylov <| by
      rw [degree_neg]
      exact (degree_divX_lt hpne).trans_le (degree_le_of_natDegree_le hp)
  convert hx.energyNorm_le (y := A⁻¹ *ᵥ b + aeval A p *ᵥ (x₀ - A⁻¹ *ᵥ b)) _ using 2
  · abel
  · convert hmem using 1
    conv_lhs => rw [hsplit]
    simp only [map_add, map_mul, aeval_X, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec,
      mulVec_sub_inv_mulVec hA, mulVec_neg, map_neg, neg_mulVec]
    abel

/-- **Finite termination.** For positive definite `A`, once `k` reaches the grade of the initial
residual `r₀ = b − A x₀`, the dimension of `K_n(A, r₀)` for `n` the size of `A`, the `k`-th
conjugate gradient iterate is the solution `A⁻¹ b`. -/
theorem IsCGIterate.eq_of_finrank_le (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x)
    (hk : finrank 𝕜 (krylov A (b - A *ᵥ x₀) (Fintype.card ι)) ≤ k) : x = A⁻¹ *ᵥ b := by
  have hmem : A⁻¹ *ᵥ b - x₀ ∈ krylov A (b - A *ᵥ x₀) k := by
    convert inv_mulVec_mem_krylov hA.isUnit hk using 1
    rw [mulVec_sub, nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det A).1 hA.isUnit)]
  have h := hx.energyNorm_le hmem
  rw [sub_self, energyNorm_zero] at h
  exact sub_eq_zero.1 (hA.energyNorm_eq_zero_iff.1 (h.antisymm (energyNorm_nonneg _ _)))

/-- **Finite termination.** For positive definite `A` of size `n`, the `k`-th conjugate gradient
iterate is the solution `A⁻¹ b` for every `k ≥ n`. -/
theorem IsCGIterate.eq_of_card_le (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x)
    (hk : Fintype.card ι ≤ k) : x = A⁻¹ *ᵥ b :=
  hx.eq_of_finrank_le hA ((finrank_krylov_le A _ _).trans hk)

end Matrix
