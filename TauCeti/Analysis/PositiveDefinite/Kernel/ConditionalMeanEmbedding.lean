/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.Analysis.InnerProductSpace.PenalizedLeastSquares
import Mathlib.Algebra.Order.Star.Real

/-!
# Weights of the regularized conditional mean embedding

Let `k` be a real positive-semidefinite kernel on `X` with feature map `Φ = hk.kolmogorovFeature`
into its Kolmogorov space `H`, let `xs : Fin n → X` be sample points with Gram matrix
`K = (k (xs i) (xs j))ᵢⱼ` and let `λ > 0`. The regularized conditional mean embedding of a sample
`(xᵢ, yᵢ)` is `Û_{Y|x} = ∑ᵢ βᵢ(x) l(yᵢ, ·)` with the weights

`cmeWeights k xs λ x = (K + n λ I)⁻¹ (k(x, xᵢ))ᵢ`.

For values `v ∈ ℝⁿ` (for instance `vᵢ = g(yᵢ)`), the element `f = ∑ᵢ ((K + n λ I)⁻¹ v)ᵢ Φ(xᵢ)`
of `H` evaluates to `⟪f, Φ x⟫ = cmeWeights k xs λ x ⬝ v` at every `x`, and it minimizes the
kernel ridge regression objective `f' ↦ n⁻¹ ∑ᵢ (vᵢ - ⟪f', Φ xᵢ⟫)² + λ ‖f'‖²` over the whole space.
So the estimate `⟪g, Û_{Y|x}⟫ = ∑ᵢ βᵢ(x) g(yᵢ)` is the kernel ridge regression of `g(Y)` on `X`:
`f` satisfies the normal equation `λ f = n⁻¹ ∑ᵢ (vᵢ - ⟪f, Φ xᵢ⟫) Φ xᵢ` of that objective.

## Main definitions

* `TauCeti.cmeWeights k xs λ x`: the weights `(K + n λ I)⁻¹ (k(x, xᵢ))ᵢ`.

## Main results

* `Matrix.PosSemidef.eq_cmeWeights_iff`: for `λ > 0`, the weights are the unique solution of
  the regularized Gram system.
* `Matrix.PosSemidef.inner_sum_smul_kolmogorovFeature_eq_cmeWeights_dotProduct`: the evaluation
  formula, for every `λ`.
* `Matrix.PosSemidef.inner_eq_cmeWeights_dotProduct_and_isMinOn`: for `λ > 0`, the evaluation
  formula and the minimization of the kernel ridge regression objective.

## References

* L. Song, J. Huang, A. Smola, K. Fukumizu, *Hilbert space embeddings of conditional
  distributions with applications to dynamical systems*, ICML 2009.
* S. Grünewälder, G. Lever, L. Baldassarre, S. Patterson, A. Gretton, M. Pontil, *Conditional
  mean embeddings as regressors*, ICML 2012.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace TauCeti

variable {X : Type*}

/-- The weights `β(x) = (K + n λ I)⁻¹ (k(x, xᵢ))ᵢ` of the regularized conditional mean embedding
`Û_{Y|x} = ∑ᵢ βᵢ(x) l(yᵢ, ·)`, where `K = (k (xs i) (xs j))ᵢⱼ` is the Gram matrix of the sample
points `xs`. -/
noncomputable def cmeWeights (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (lam : ℝ) (x : X) :
    Fin n → ℝ :=
  (Matrix.of (fun i j ↦ k (xs i) (xs j)) + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
    fun i ↦ k x (xs i)

/-- The defining formula of the conditional mean embedding weights. -/
theorem cmeWeights_def (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (lam : ℝ) (x : X) :
    cmeWeights k xs lam x =
      (Matrix.of (fun i j ↦ k (xs i) (xs j)) +
        ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ fun i ↦ k x (xs i) := (rfl)

end TauCeti

namespace Matrix.PosSemidef

open TauCeti

variable {X : Type*} {k : X → X → ℝ}

/-- For positive regularization, the conditional mean embedding weights are the unique solution
of the regularized Gram system `(K + n λ I) β = (k(x, xᵢ))ᵢ`. This includes the empty sample. -/
theorem eq_cmeWeights_iff (hk : Matrix.PosSemidef k) {n : ℕ} (xs : Fin n → X)
    {lam : ℝ} (hlam : 0 < lam) (x : X) (β : Fin n → ℝ) :
    β = cmeWeights k xs lam x ↔
      (Matrix.of (fun i j ↦ k (xs i) (xs j)) +
        ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ β = fun i ↦ k x (xs i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  set A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j ↦ k (xs i) (xs j)) + ((n : ℝ) * lam) • 1 with hA
  have hpd : A.PosDef :=
    PosDef.posSemidef_add (hk.submatrix xs) (PosDef.one.smul (by positivity))
  have hweights : A *ᵥ cmeWeights k xs lam x = fun i ↦ k x (xs i) := by
    rw [cmeWeights_def, ← hA, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hpd.isUnit), one_mulVec]
  exact ⟨fun hβ ↦ hβ ▸ hweights, fun hβ ↦ hpd.mulVec_injective (hβ.trans hweights.symm)⟩

/-- **Evaluation of the regularized estimate.** For a real positive-semidefinite kernel and any
`λ`, the element `∑ᵢ ((K + n λ I)⁻¹ v)ᵢ Φ(xᵢ)` of the Kolmogorov space evaluates at `x` to the
weighted sum `cmeWeights k xs λ x ⬝ v` of the values `v`. -/
theorem inner_sum_smul_kolmogorovFeature_eq_cmeWeights_dotProduct (hk : Matrix.PosSemidef k)
    {n : ℕ} (xs : Fin n → X) (lam : ℝ) (v : Fin n → ℝ) (x : X) :
    ⟪∑ i, ((Matrix.of (fun i j ↦ k (xs i) (xs j)) +
        ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ v) i • hk.kolmogorovFeature (xs i),
      hk.kolmogorovFeature x⟫_ℝ = cmeWeights k xs lam x ⬝ᵥ v := by
  set A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j ↦ k (xs i) (xs j)) + ((n : ℝ) * lam) • 1 with hA
  -- The regularized Gram matrix and its inverse are symmetric.
  have hAT : A⁻¹ᵀ = A⁻¹ :=
    ((hk.submatrix xs).isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all _))).inv.isSymm
  rw [cmeWeights_def, ← hA, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hAT]
  simp only [sum_inner, real_inner_smul_left, PosSemidef.inner_kolmogorovFeature, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hk.isHermitian.isSymm.apply]

/-- **The regularized conditional mean embedding is kernel ridge regression.** For a real
positive-semidefinite kernel, sample points `xs`, `λ > 0` and values `v`, the element
`f = ∑ᵢ ((K + n λ I)⁻¹ v)ᵢ Φ(xᵢ)` of the Kolmogorov space evaluates at every `x` to
`cmeWeights k xs λ x ⬝ v`, and minimizes `f' ↦ n⁻¹ ∑ᵢ (vᵢ - ⟪f', Φ(xᵢ)⟫)² + λ ‖f'‖²` over the
whole space. -/
theorem inner_eq_cmeWeights_dotProduct_and_isMinOn (hk : Matrix.PosSemidef k) {n : ℕ}
    (xs : Fin n → X) {lam : ℝ} (hlam : 0 < lam) (v : Fin n → ℝ) (f : hk.KolmogorovSpace)
    (hf : f = ∑ i, ((Matrix.of (fun i j ↦ k (xs i) (xs j)) +
      ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ v) i • hk.kolmogorovFeature (xs i)) :
    (∀ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ = cmeWeights k xs lam x ⬝ᵥ v) ∧
    IsMinOn (fun f' : hk.KolmogorovSpace ↦
        (n : ℝ)⁻¹ * ∑ i, (v i - ⟪f', hk.kolmogorovFeature (xs i)⟫_ℝ) ^ 2 + lam * ‖f'‖ ^ 2)
      Set.univ f := by
  refine ⟨fun x ↦ hf ▸ hk.inner_sum_smul_kolmogorovFeature_eq_cmeWeights_dotProduct xs lam v x,
    Finset.univ.isMinOn_mul_sum_sub_inner_sq_add_mul_norm_sq _ v (by positivity) hlam.le ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hf]
  set K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ k (xs i) (xs j) with hK
  set α := (K + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ v with hα
  -- For `n > 0` the regularized Gram matrix is positive definite, so `(K + n λ I) α = v`.
  have hpd : (K + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    PosDef.posSemidef_add (hk.submatrix xs) (PosDef.one.smul (by positivity))
  have hKα : K *ᵥ α + ((n : ℝ) * lam) • α = v := by
    have hAα : (K + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ α = v := by
      rw [hα, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hpd.isUnit),
        one_mulVec]
    rwa [add_mulVec, smul_mulVec, one_mulVec] at hAα
  -- The residuals are `n λ αᵢ`.
  have hres (i : Fin n) : v i - ⟪f, hk.kolmogorovFeature (xs i)⟫_ℝ = (n : ℝ) * lam * α i := by
    have hi := congrFun hKα i
    have hinner : ⟪f, hk.kolmogorovFeature (xs i)⟫_ℝ = (K *ᵥ α) i := by
      simp only [hf, sum_inner, real_inner_smul_left, PosSemidef.inner_kolmogorovFeature, mulVec,
        dotProduct, hK, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hk.isHermitian.isSymm.apply, mul_comm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith
  simp only [hres]
  rw [hf]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  field_simp

end Matrix.PosSemidef
