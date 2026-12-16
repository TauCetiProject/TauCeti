/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.KyFanMinimum
import TauCeti.Combinatorics.WeightedGraph.SpectralGap

/-!
# Laplacian eigenmaps

Laplacian eigenmaps embed the vertices of a weighted graph in `ℝᵏ` by `k` coordinate functions
`Y₀, …, Yₖ₋₁` that are orthonormal for the degree-weighted inner product `∑ᵢ dᵢ uᵢ vᵢ` and
minimize the energy `∑ₐ Yₐᵀ L Yₐ` of the combinatorial Laplacian `L = D - W`. When every degree is
positive, the least energy is the sum of the `k` smallest eigenvalues of the normalized Laplacian
`𝓛 = D^{-1/2} L D^{-1/2}`, and it is attained by `Yₐ = D^{-1/2} uₐ` for orthonormal eigenvectors
`uₐ` of these eigenvalues.

The substitution `uₐ = D^{1/2} Yₐ` turns the constraint into orthonormality and the energy into
`∑ₐ uₐᵀ 𝓛 uₐ`, so the minimum is given by Ky Fan's principle
(`Matrix.IsHermitian.isLeast_sum_re_star_dotProduct_mulVec`). Nonnegativity of the weights is not
needed, only that of the degrees. The first coordinate may be taken constant, since `L` annihilates
constant vectors.

## Main results

* `TauCeti.WeightedGraph.isLeast_laplacianEigenmap`: the least energy of `k` degree-orthonormal
  functions is the sum of the `k` smallest eigenvalues of `𝓛`.
* `TauCeti.WeightedGraph.sum_degree_mul_inv_sqrt_degree_mul_eq_ite` and
  `TauCeti.WeightedGraph.sum_dotProduct_laplacian_mulVec_inv_sqrt_degree_mul`: for orthonormal
  eigenvectors `uₐ` of `𝓛`, the functions `D^{-1/2} uₐ` are degree-orthonormal and their energy is
  the sum of the eigenvalues.
* `TauCeti.WeightedGraph.dotProduct_sqrt_degree_mul` and
  `TauCeti.WeightedGraph.dotProduct_laplacian_mulVec_inv_sqrt_degree_mul`: the substitution in the
  inner product and in the energy.

## References

* M. Belkin, P. Niyogi, *Laplacian eigenmaps for dimensionality reduction and data
  representation*, Neural Computation 15 (2003), 1373–1396.
* J. Wang, *Geometric Structure of High-Dimensional Data and Dimensionality Reduction*,
  Springer, 2012, Chapter 12, p. 235.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] {W : Matrix V V ℝ}

/-- For nonnegative degrees, the substitution `u = D^{1/2} f`, `v = D^{1/2} g` carries the
degree-weighted inner product of `f` and `g` to the dot product of `u` and `v`. -/
theorem dotProduct_sqrt_degree_mul (hdeg : ∀ i, 0 ≤ degree W i) (f g : V → ℝ) :
    (fun i ↦ √(degree W i) * f i) ⬝ᵥ (fun i ↦ √(degree W i) * g i) =
      ∑ i, degree W i * f i * g i :=
  sum_congr rfl fun i _ ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hdeg i), mul_assoc]

/-- For positive degrees, `D^{1/2} D^{-1/2} u = u`. -/
private theorem sqrt_degree_mul_inv_sqrt_degree_mul (hdeg : ∀ i, 0 < degree W i) (u : V → ℝ) :
    (fun i ↦ √(degree W i) * ((√(degree W i))⁻¹ * u i)) = u :=
  funext fun i ↦ mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg i)).ne' _

/-- For positive degrees, if the vectors `uₐ` are orthonormal, then the functions `D^{-1/2} uₐ` are
orthonormal for the degree-weighted inner product. -/
theorem sum_degree_mul_inv_sqrt_degree_mul_eq_ite (hdeg : ∀ i, 0 < degree W i) {ι : Type*}
    [DecidableEq ι] {u : ι → V → ℝ} (hu : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0) (a b : ι) :
    ∑ i, degree W i * ((√(degree W i))⁻¹ * u a i) * ((√(degree W i))⁻¹ * u b i) =
      if a = b then 1 else 0 := by
  rw [← dotProduct_sqrt_degree_mul fun i ↦ (hdeg i).le, sqrt_degree_mul_inv_sqrt_degree_mul hdeg,
    sqrt_degree_mul_inv_sqrt_degree_mul hdeg, hu]

variable [DecidableEq V]

/-- The substitution `f = D^{-1/2} u` carries the quadratic form of the normalized Laplacian to
that of the combinatorial Laplacian: `fᵀ L f = uᵀ 𝓛 u`. This holds for every weight matrix, with
the convention `(√dᵢ)⁻¹ = 0` where `dᵢ ≤ 0`. -/
theorem dotProduct_laplacian_mulVec_inv_sqrt_degree_mul (W : Matrix V V ℝ) (u : V → ℝ) :
    (fun i ↦ (√(degree W i))⁻¹ * u i) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ (√(degree W i))⁻¹ * u i) = u ⬝ᵥ (normalizedLaplacian W *ᵥ u) := by
  have hD : diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ u = fun i ↦ (√(degree W i))⁻¹ * u i :=
    funext fun i ↦ mulVec_diagonal _ _ i
  rw [normalizedLaplacian_def, ← mulVec_mulVec, ← mulVec_mulVec, hD, dotProduct_mulVec u,
    ← mulVec_transpose, diagonal_transpose, hD]

/-- If the `uₐ` are unit eigenvectors of the normalized Laplacian with eigenvalues `μₐ`, then the
energy of the functions `D^{-1/2} uₐ` is `∑ₐ μₐ`. For positive degrees, orthonormal `uₐ` and the
smallest eigenvalues this is the least energy in `isLeast_laplacianEigenmap`. -/
theorem sum_dotProduct_laplacian_mulVec_inv_sqrt_degree_mul
    {ι : Type*} [Fintype ι] {u : ι → V → ℝ} {μ : ι → ℝ} (hu : ∀ a, u a ⬝ᵥ u a = 1)
    (hμ : ∀ a, normalizedLaplacian W *ᵥ u a = μ a • u a) :
    ∑ a, (fun i ↦ (√(degree W i))⁻¹ * u a i) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ (√(degree W i))⁻¹ * u a i) = ∑ a, μ a :=
  sum_congr rfl fun a _ ↦ by
    rw [dotProduct_laplacian_mulVec_inv_sqrt_degree_mul, hμ, dotProduct_smul, hu,
      smul_eq_mul, mul_one]

/-- **Laplacian eigenmaps.** For symmetric weights with positive degrees and `k ≤ n`, the least
value of the energy `∑ₐ Yₐᵀ L Yₐ` over families of `k` functions that are orthonormal for the
degree-weighted inner product is the sum of the `k` smallest eigenvalues of the normalized
Laplacian, which have the indices `n - 1, …, n - k` in the decreasing enumeration. -/
theorem isLeast_laplacianEigenmap (hW : W.IsSymm) (hdeg : ∀ i, 0 < degree W i) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    IsLeast {t | ∃ Y : Fin k → V → ℝ,
        (∀ a b, ∑ i, degree W i * Y a i * Y b i = if a = b then 1 else 0) ∧
        t = ∑ a, Y a ⬝ᵥ (laplacian W *ᵥ Y a)}
      (∑ j : Fin k, (isHermitian_normalizedLaplacian hW).eigenvalues₀
        (Fin.rev (Fin.castLE hk j))) := by
  convert (isHermitian_normalizedLaplacian hW).isLeast_sum_re_star_dotProduct_mulVec hk using 1
  ext t
  simp only [star_trivial, RCLike.re_to_real, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨fun a i ↦ √(degree W i) * Y a i, fun a b ↦ ?_, ?_⟩
    · rw [dotProduct_sqrt_degree_mul fun i ↦ (hdeg i).le, hY]
    · simp only [dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun a i ↦ (√(degree W i))⁻¹ * u a i, sum_degree_mul_inv_sqrt_degree_mul_eq_ite hdeg hu,
      by simp only [dotProduct_laplacian_mulVec_inv_sqrt_degree_mul]⟩

end TauCeti.WeightedGraph
