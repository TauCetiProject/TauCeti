/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Variational
import TauCeti.Combinatorics.WeightedGraph.SpectralGap

/-!
# Laplacian eigenmaps of a weighted graph

Let `W` be a symmetric weight matrix, for instance a weighted graph, with positive degrees
`dᵢ`, Laplacian `L = D - W` and normalized Laplacian `𝓛 = D^{-1/2} L D^{-1/2}`. A Laplacian
eigenmap in dimension `k` places the vertex `i` at the point `(Y₀ i, …, Yₖ₋₁ i)` of `ℝᵏ`, for a
family `Y₀, …, Yₖ₋₁` of functions on the vertices that is orthonormal for the degree-weighted
inner product `∑ᵢ dᵢ uᵢ vᵢ` and minimizes the energy
`∑ₐ Yₐᵀ L Yₐ = ½ ∑ₐ ∑ᵢ ∑ⱼ Wᵢⱼ (Yₐ i - Yₐ j)²`, so that heavily weighted edges join nearby points.

The substitution `Y = D^{-1/2} u` turns the degree-weighted orthonormality of `Y` into the
orthonormality of `u` and the energy into `∑ₐ uₐᵀ 𝓛 uₐ`. By Ky Fan's minimum principle
(`Matrix.IsHermitian.isLeast_sum_re_star_dotProduct_mulVec`), the least energy is the sum of the
`k` smallest eigenvalues of `𝓛`, attained by `Yₐ = D^{-1/2} uₐ` for orthonormal eigenvectors `uₐ`
of `𝓛` for these eigenvalues. For a weighted graph, whose weights are nonnegative, `√d` is an
eigenvector of `𝓛` for its smallest eigenvalue `0`, so one of the coordinates of an optimal
eigenmap can be taken constant.

## Main results

* `TauCeti.WeightedGraph.isLeast_laplacianEigenmap`: the least energy of a degree-orthonormal
  family of `k ≤ card V` functions is the sum of the `k` smallest eigenvalues of `𝓛`.
* `TauCeti.WeightedGraph.dotProduct_laplacian_mulVec_inv_sqrt_mul_eq`: for an eigenvector `u` of
  `𝓛` with eigenvalue `μ`, the function `D^{-1/2} u` has energy `μ (u ⬝ u)`, which is `μ` for a
  unit eigenvector.
* `TauCeti.WeightedGraph.sum_degree_mul_inv_sqrt_degree_mul_eq_ite` and
  `TauCeti.WeightedGraph.sum_dotProduct_laplacian_mulVec_inv_sqrt_degree_mul` give the constraint
  and total energy of the family obtained from orthonormal eigenvectors.

The substitution `u = D^{1/2} Y` carries the degree-weighted inner product to the dot product
(`TauCeti.WeightedGraph.sqrt_mul_dotProduct_sqrt_mul`).

## References

* M. Belkin and P. Niyogi, *Laplacian eigenmaps for dimensionality reduction and data
  representation*, Neural Computation **15** (2003), 1373–1396.
* J. Wang, *Geometric Structure of High-Dimensional Data and Dimensionality Reduction*,
  Springer, 2012, Chapter 12, p. 235.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] {W : Matrix V V ℝ}

/-- For positive degrees, if the vectors `uₐ` are orthonormal, then the functions `D^{-1/2} uₐ` are
orthonormal for the degree-weighted inner product. -/
theorem sum_degree_mul_inv_sqrt_degree_mul_eq_ite (hdeg : ∀ i, 0 < degree W i) {ι : Type*}
    [DecidableEq ι] {u : ι → V → ℝ} (hu : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0) (a b : ι) :
    ∑ i, degree W i * ((√(degree W i))⁻¹ * u a i) * ((√(degree W i))⁻¹ * u b i) =
      if a = b then 1 else 0 := by
  rw [← sqrt_mul_dotProduct_sqrt_mul fun i ↦ (hdeg i).le]
  simpa only [mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg _)).ne'] using hu a b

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

/-- **Laplacian eigenmaps.** For a symmetric weight matrix with positive degrees and
`k ≤ card V`, the least value of the energy `∑ₐ Yₐᵀ L Yₐ` over families `Y₀, …, Yₖ₋₁` of functions
on the vertices that are orthonormal for the degree-weighted inner product `∑ᵢ dᵢ uᵢ vᵢ` is the
sum `λₙ₋₁ + ⋯ + λₙ₋ₖ` of the `k` smallest eigenvalues of the normalized Laplacian. -/
theorem isLeast_laplacianEigenmap (hW : W.IsSymm) (hdeg : ∀ i, 0 < degree W i)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    IsLeast {t | ∃ Y : Fin k → V → ℝ,
        (∀ a b, ∑ i, degree W i * Y a i * Y b i = if a = b then 1 else 0) ∧
        t = ∑ a, Y a ⬝ᵥ (laplacian W *ᵥ Y a)}
      (∑ j : Fin k, (isHermitian_normalizedLaplacian hW).eigenvalues₀
        (Fin.rev (Fin.castLE hk j))) := by
  convert (isHermitian_normalizedLaplacian hW).isLeast_sum_re_star_dotProduct_mulVec hk using 1
  -- The substitution `u = D^{1/2} Y` is a bijection, with inverse `Y = D^{-1/2} u`.
  have hd (i : V) : 0 ≤ degree W i := (hdeg i).le
  ext t
  simp only [Set.mem_ofPred_eq, star_trivial, RCLike.re_to_real]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨fun a i ↦ √(degree W i) * Y a i, fun a b ↦ ?_, ?_⟩
    · rw [sqrt_mul_dotProduct_sqrt_mul hd]
      exact hY a b
    · simp only [dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun a i ↦ (√(degree W i))⁻¹ * u a i, sum_degree_mul_inv_sqrt_degree_mul_eq_ite hdeg hu,
      by simp only [dotProduct_laplacian_mulVec_inv_sqrt_degree_mul]⟩

/-- **The energy of an eigenvector coordinate.** If `u` is an
eigenvector of the normalized Laplacian with eigenvalue `μ`, then `Y = D^{-1/2} u` has energy
`Yᵀ L Y = μ (u ⬝ u)`, which is `μ` for a unit eigenvector. -/
theorem dotProduct_laplacian_mulVec_inv_sqrt_mul_eq
    {u : V → ℝ} {μ : ℝ} (hμ : normalizedLaplacian W *ᵥ u = μ • u) :
    (fun i ↦ (√(degree W i))⁻¹ * u i) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ (√(degree W i))⁻¹ * u i) = μ * (u ⬝ᵥ u) := by
  rw [dotProduct_laplacian_mulVec_inv_sqrt_degree_mul, hμ, dotProduct_smul, smul_eq_mul]

/-- If the `uₐ` are unit eigenvectors of the normalized Laplacian with eigenvalues `μₐ`, then the
energy of the functions `D^{-1/2} uₐ` is `∑ₐ μₐ`. For positive degrees, orthonormal `uₐ` and the
smallest eigenvalues this is the least energy in `isLeast_laplacianEigenmap`. -/
theorem sum_dotProduct_laplacian_mulVec_inv_sqrt_degree_mul
    {ι : Type*} [Fintype ι] {u : ι → V → ℝ} {μ : ι → ℝ} (hu : ∀ a, u a ⬝ᵥ u a = 1)
    (hμ : ∀ a, normalizedLaplacian W *ᵥ u a = μ a • u a) :
    ∑ a, (fun i ↦ (√(degree W i))⁻¹ * u a i) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ (√(degree W i))⁻¹ * u a i) = ∑ a, μ a :=
  sum_congr rfl fun a _ ↦ by
    rw [dotProduct_laplacian_mulVec_inv_sqrt_mul_eq (hμ a), hu, mul_one]

end TauCeti.WeightedGraph
