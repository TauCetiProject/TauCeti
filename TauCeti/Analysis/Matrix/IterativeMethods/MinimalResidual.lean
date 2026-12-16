/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Analysis.Matrix.Normal
public import TauCeti.LinearAlgebra.Matrix.Krylov
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Minimal residual iterates

Let `A` be a square matrix over `ℝ` or `ℂ`, `b` a right-hand side, `x₀` a starting vector and
`r₀ = b - A x₀` its residual. The `k`-th *minimal residual* iterate is a point `x` of the affine
Krylov space `x₀ + K_k(A, r₀)` whose residual `b - A x` has the least Euclidean norm among the
points of that space. These are the iterates of GMRES, due to Saad and Schultz; they are defined
here by this minimisation property, not by the Arnoldi recurrence that computes them.

The residuals of the points of `x₀ + K_k(A, r₀)` form the affine space `r₀ - A K_k(A, r₀)`, so a
minimal residual iterate is a least-squares solution for the map `w ↦ A w` on `K_k(A, r₀)` and
the vector `r₀` (`LinearMap.IsLeastSquares`). Hence iterates exist for every square `A`,
singular or not, they are characterized by the orthogonality of `b - A x` to `A K_k(A, r₀)`, and
any two of them have the same residual, though for singular `A` they need not be equal.

Since `K_k(A, r₀)` consists of the vectors `q(A) r₀` with `deg q < k`, the residual of a `k`-th
iterate is `p(A) r₀` for a polynomial `p` of degree at most `k` with `p(0) = 1`, and its norm is
the least of the norms `‖p(A) r₀‖` over all such `p`. For a normal complex matrix, bounding
`|p|` on the spectrum therefore bounds the residual. For invertible `A`, the iterates solve
`A x = b` as soon as `k` reaches the grade of `r₀`.

The Euclidean norm of a vector `v : ι → 𝕜` is written `‖WithLp.toLp 2 v‖`.

## Main definitions

* `Matrix.IsGMRESIterate A b x₀ k x`: `x` is a `k`-th minimal residual iterate for `A x = b`
  from `x₀`.

## Main results

* `Matrix.isGMRESIterate_iff`: a point `x` of `x₀ + K_k(A, r₀)` is a `k`-th iterate if and only
  if `(A v)* (b - A x) = 0` for every `v ∈ K_k(A, r₀)`.
* `Matrix.exists_isGMRESIterate`: a `k`-th iterate exists, for every square `A`.
* `Matrix.IsGMRESIterate.mulVec_eq`: any two `k`-th iterates have the same residual.
* `Matrix.IsGMRESIterate.exists_sub_mulVec_eq_aeval_mulVec`,
  `Matrix.IsGMRESIterate.norm_sub_mulVec_le_norm_aeval_mulVec`: the residual of a `k`-th
  iterate is `p(A) r₀` for some `p` with `deg p ≤ k` and `p(0) = 1`, and its norm is at most
  `‖p(A) r₀‖` for every such `p`.
* `Matrix.IsGMRESIterate.norm_sub_mulVec_le_mul_norm_sub_mulVec`: for a normal complex matrix,
  if such a `p` satisfies `|p| ≤ M` on the spectrum, the residual has norm at most `M ‖r₀‖`.
* `Matrix.IsGMRESIterate.mulVec_eq_of_finrank_le`: for invertible `A`, a `k`-th iterate solves
  `A x = b` once `k` is at least the grade of `r₀`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003: Proposition 5.3
  (minimal residual iterates as orthogonality), Lemma 6.31 (polynomial optimality),
  Proposition 6.32 (the bound for normal matrices) and Proposition 6.10 (termination).
* Y. Saad, M. H. Schultz, *GMRES: a generalized minimal residual algorithm for solving
  nonsymmetric linear systems*, SIAM J. Sci. Statist. Comput. 7 (1986), 856–869.
-/

public section

open Module Polynomial

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- `x` is a `k`-th *minimal residual* (GMRES) iterate for `A x = b` from `x₀`: it lies in the
affine Krylov space `x₀ + K_k(A, r₀)`, `r₀ = b - A x₀`, and its residual `b - A x` has the least
Euclidean norm among the points of that space. -/
def IsGMRESIterate (A : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) (x : ι → 𝕜) : Prop :=
  x - x₀ ∈ krylov A (b - A *ᵥ x₀) k ∧
    ∀ y, y - x₀ ∈ krylov A (b - A *ᵥ x₀) k →
      ‖WithLp.toLp 2 (b - A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (b - A *ᵥ y)‖

/-- Unfolding lemma for `Matrix.IsGMRESIterate`. -/
theorem isGMRESIterate_def {A : Matrix ι ι 𝕜} {b x₀ : ι → 𝕜} {k : ℕ} {x : ι → 𝕜} :
    IsGMRESIterate A b x₀ k x ↔ x - x₀ ∈ krylov A (b - A *ᵥ x₀) k ∧
      ∀ y, y - x₀ ∈ krylov A (b - A *ᵥ x₀) k →
        ‖WithLp.toLp 2 (b - A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (b - A *ᵥ y)‖ :=
  Iff.rfl

variable {A : Matrix ι ι 𝕜} {b x₀ : ι → 𝕜} {k : ℕ} {x : ι → 𝕜}

/-- The map `w ↦ A w` on the Krylov space `K_k(A, r₀)`, with values in Euclidean space: its
least-squares solutions for `r₀` are the steps `x - x₀` of the minimal residual iterates. -/
private noncomputable def krylovMap (A : Matrix ι ι 𝕜) (r : ι → 𝕜) (k : ℕ) :
    krylov A r k →ₗ[𝕜] EuclideanSpace 𝕜 ι :=
  (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ (krylov A r k).subtype

private theorem krylovMap_apply (r : ι → 𝕜) (w : krylov A r k) :
    krylovMap A r k w = WithLp.toLp 2 (A *ᵥ (w : ι → 𝕜)) :=
  (rfl)

omit [DecidableEq ι] in
/-- The residual of `x₀ + w` is `r₀ - A w`. -/
private theorem sub_mulVec_add (w : ι → 𝕜) :
    b - A *ᵥ (x₀ + w) = (b - A *ᵥ x₀) - A *ᵥ w := by
  rw [mulVec_add, sub_add_eq_sub_sub]

omit [DecidableEq ι] in
/-- The residual of `y` is `r₀ - A (y - x₀)`. -/
private theorem sub_mulVec_eq_sub_sub_mulVec_sub (y : ι → 𝕜) :
    b - A *ᵥ y = (b - A *ᵥ x₀) - A *ᵥ (y - x₀) := by
  rw [← sub_mulVec_add, add_sub_cancel]

/-- A point of `x₀ + K_k(A, r₀)` is a `k`-th minimal residual iterate exactly when its step is a
least-squares solution for the map `w ↦ A w` on `K_k(A, r₀)` and the vector `r₀`. -/
private theorem isGMRESIterate_iff_isLeastSquares (hx : x - x₀ ∈ krylov A (b - A *ᵥ x₀) k) :
    IsGMRESIterate A b x₀ k x ↔
      (krylovMap A (b - A *ᵥ x₀) k).IsLeastSquares (WithLp.toLp 2 (b - A *ᵥ x₀)) ⟨_, hx⟩ := by
  have key := sub_mulVec_eq_sub_sub_mulVec_sub (A := A) (b := b) (x₀ := x₀)
  simp only [isGMRESIterate_def, LinearMap.isLeastSquares_def, krylovMap_apply,
    ← WithLp.toLp_sub, Subtype.forall, hx, true_and]
  refine ⟨fun h w hw ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [key x, key (x₀ + w)] using h (x₀ + w) (by simpa using hw)
  · simpa [key x, key y] using h (y - x₀) hy

/-- **Orthogonality characterization.** A point `x` of the affine Krylov space `x₀ + K_k(A, r₀)`
is a `k`-th minimal residual iterate if and only if its residual `b - A x` is orthogonal to
`A v` for every `v ∈ K_k(A, r₀)`. -/
theorem isGMRESIterate_iff (hx : x - x₀ ∈ krylov A (b - A *ᵥ x₀) k) :
    IsGMRESIterate A b x₀ k x ↔
      ∀ v ∈ krylov A (b - A *ᵥ x₀) k, star (A *ᵥ v) ⬝ᵥ (b - A *ᵥ x) = 0 := by
  rw [isGMRESIterate_iff_isLeastSquares hx, LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range,
    Submodule.mem_orthogonal]
  simp only [LinearMap.mem_range, forall_exists_index, Subtype.forall, krylovMap_apply,
    ← WithLp.toLp_sub, ← sub_mulVec_eq_sub_sub_mulVec_sub (x₀ := x₀) x]
  refine ⟨fun h v hv ↦ ?_, fun h _ v hv hu ↦ ?_⟩
  · rw [← dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
    exact h _ v hv rfl
  · rw [← hu, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    exact h v hv

variable (A b x₀ k) in
/-- A `k`-th minimal residual iterate exists, for every square matrix `A`, singular or not. -/
theorem exists_isGMRESIterate : ∃ x, IsGMRESIterate A b x₀ k x := by
  obtain ⟨⟨w, hw⟩, h⟩ :=
    (krylovMap A (b - A *ᵥ x₀) k).exists_isLeastSquares (WithLp.toLp 2 (b - A *ᵥ x₀))
  have hx : (x₀ + w) - x₀ ∈ krylov A (b - A *ᵥ x₀) k := by simpa using hw
  refine ⟨x₀ + w, (isGMRESIterate_iff_isLeastSquares hx).2 ?_⟩
  simpa using h

/-- Any two `k`-th minimal residual iterates have the same image under `A`, hence the same
residual. -/
theorem IsGMRESIterate.mulVec_eq {y : ι → 𝕜} (hx : IsGMRESIterate A b x₀ k x)
    (hy : IsGMRESIterate A b x₀ k y) : A *ᵥ x = A *ᵥ y := by
  have h := ((isGMRESIterate_iff_isLeastSquares hx.1).1 hx).apply_eq
    ((isGMRESIterate_iff_isLeastSquares hy.1).1 hy)
  simp only [krylovMap_apply, (WithLp.toLp_injective 2).eq_iff, mulVec_sub] at h
  simpa using h

/-- `r - A q(A) r = (1 - X q)(A) r`: the residual of a step `q(A) r₀` from `x₀` is
`(1 - X q)(A) r₀`. -/
private theorem sub_mulVec_aeval_mulVec (r : ι → 𝕜) (q : 𝕜[X]) :
    r - A *ᵥ (aeval A q *ᵥ r) = aeval A (1 - X * q) *ᵥ r := by
  simp [mulVec_mulVec, sub_mulVec]

/-- **Polynomial form of the residual.** The residual of a `k`-th minimal residual iterate is
`p(A) r₀` for a polynomial `p` of degree at most `k` with `p(0) = 1`. -/
theorem IsGMRESIterate.exists_sub_mulVec_eq_aeval_mulVec (hx : IsGMRESIterate A b x₀ k x) :
    ∃ p : 𝕜[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      b - A *ᵥ x = aeval A p *ᵥ (b - A *ᵥ x₀) := by
  obtain ⟨q, hq, hqx⟩ := mem_krylov_iff.1 hx.1
  refine ⟨1 - X * q, ?_, by simp, ?_⟩
  · have hXq : (X * q).natDegree ≤ k := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      rw [natDegree_X_mul hq0]
      exact (natDegree_lt_iff_degree_lt hq0).2 hq
    exact (natDegree_sub_le _ _).trans (max_le (by simp) hXq)
  · rw [sub_mulVec_eq_sub_sub_mulVec_sub (x₀ := x₀) x, ← hqx, sub_mulVec_aeval_mulVec]

/-- **Polynomial optimality.** The residual of a `k`-th minimal residual iterate has Euclidean norm
at most `‖p(A) r₀‖` for every polynomial `p` of degree at most `k` with `p(0) = 1`. -/
theorem IsGMRESIterate.norm_sub_mulVec_le_norm_aeval_mulVec (hx : IsGMRESIterate A b x₀ k x)
    {p : 𝕜[X]} (hpk : p.natDegree ≤ k) (hp0 : p.eval 0 = 1) :
    ‖WithLp.toLp 2 (b - A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (aeval A p *ᵥ (b - A *ᵥ x₀))‖ := by
  -- Write `p = 1 - X q` with `q = -p.divX` of degree less than `k`.
  have hp : 1 - X * -p.divX = p := by
    conv_rhs => rw [← X_mul_divX_add p]
    simp [coeff_zero_eq_eval_zero, hp0, add_comm]
  have hq : (-p.divX).degree < k := by
    rw [degree_neg, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hy := hx.2 (x₀ + aeval A (-p.divX) *ᵥ (b - A *ᵥ x₀))
    (by simpa using aeval_mulVec_mem_krylov (A := A) (r := b - A *ᵥ x₀) hq)
  rwa [sub_mulVec_add, sub_mulVec_aeval_mulVec, hp] at hy

/-- **The bound for normal matrices.** Let `A` be a normal complex matrix and `x` a `k`-th
minimal residual iterate. If a polynomial `p` of degree at most `k` with `p(0) = 1` satisfies
`|p(z)| ≤ M` at every eigenvalue `z` of `A`, then `‖b - A x‖ ≤ M ‖b - A x₀‖`. -/
theorem IsGMRESIterate.norm_sub_mulVec_le_mul_norm_sub_mulVec {A : Matrix ι ι ℂ} [IsStarNormal A]
    {b x₀ x : ι → ℂ} (hx : IsGMRESIterate A b x₀ k x) {p : ℂ[X]} (hpk : p.natDegree ≤ k)
    (hp0 : p.eval 0 = 1) {M : ℝ} (hM : ∀ z ∈ spectrum ℂ A, ‖p.eval z‖ ≤ M) :
    ‖WithLp.toLp 2 (b - A *ᵥ x)‖ ≤ M * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ :=
  (hx.norm_sub_mulVec_le_norm_aeval_mulVec hpk hp0).trans
    (norm_aeval_mulVec_le_of_isStarNormal A _ hM)

/-- **Finite termination.** For invertible `A`, a `k`-th minimal residual iterate solves
`A x = b` as soon as `k` is at least the grade of `r₀ = b - A x₀`, the dimension of
`K_n(A, r₀)` where `n` is the size of `A`. -/
theorem IsGMRESIterate.mulVec_eq_of_finrank_le (hA : IsUnit A) (hx : IsGMRESIterate A b x₀ k x)
    (hk : finrank 𝕜 (krylov A (b - A *ᵥ x₀) (Fintype.card ι)) ≤ k) : A *ᵥ x = b := by
  -- The point `x₀ + A⁻¹ r₀ = A⁻¹ b` of `x₀ + K_k(A, r₀)` has residual `0`.
  have hy := hx.2 (x₀ + A⁻¹ *ᵥ (b - A *ᵥ x₀)) (by simpa using inv_mulVec_mem_krylov hA hk)
  rw [sub_mulVec_add, mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).1 hA)] at hy
  simp only [sub_self, WithLp.toLp_zero, norm_zero, norm_le_zero_iff, WithLp.toLp_eq_zero,
    sub_eq_zero] at hy
  exact hy.symm

end Matrix
