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
* `TauCeti.WeightedGraph.dotProduct_laplacian_mulVec_inv_sqrt_mul_eq`: for a unit eigenvector `u`
  of `𝓛` with eigenvalue `μ`, the function `D^{-1/2} u` has energy `μ`.
* `TauCeti.WeightedGraph.sqrt_mul_dotProduct_sqrt_mul`: the substitution `u = D^{1/2} Y` carries
  the degree-weighted inner product to the dot product.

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

/-- With nonnegative degrees, the substitution `u = D^{1/2} Y` carries the degree-weighted inner
product `∑ᵢ dᵢ Yᵢ Zᵢ` to the dot product: `(D^{1/2} Y) ⬝ᵥ (D^{1/2} Z) = ∑ᵢ dᵢ Yᵢ Zᵢ`. -/
theorem sqrt_mul_dotProduct_sqrt_mul (hdeg : ∀ i, 0 ≤ degree W i) (Y Z : V → ℝ) :
    (fun i ↦ √(degree W i) * Y i) ⬝ᵥ (fun i ↦ √(degree W i) * Z i) =
      ∑ i, degree W i * Y i * Z i :=
  sum_congr rfl fun i _ ↦ by
    linear_combination (Y i * Z i) * Real.mul_self_sqrt (hdeg i)

variable [DecidableEq V]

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
  have hu (i : V) (y : ℝ) : √(degree W i) * ((√(degree W i))⁻¹ * y) = y :=
    mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg i)).ne' y
  have hd (i : V) : 0 ≤ degree W i := (hdeg i).le
  ext t
  simp only [Set.mem_ofPred_eq, star_trivial, RCLike.re_to_real]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨fun a i ↦ √(degree W i) * Y a i, fun a b ↦ ?_, ?_⟩
    · rw [sqrt_mul_dotProduct_sqrt_mul hd]
      exact hY a b
    · simp only [dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg]
  · rintro ⟨u, hu', rfl⟩
    refine ⟨fun a i ↦ (√(degree W i))⁻¹ * u a i, fun a b ↦ ?_, ?_⟩
    · rw [← sqrt_mul_dotProduct_sqrt_mul hd]
      simpa only [hu] using hu' a b
    · simp only [← dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg, hu]

/-- **The energy of an eigenvector coordinate.** With positive degrees, if `u` is a unit
eigenvector of the normalized Laplacian with eigenvalue `μ`, then `Y = D^{-1/2} u` has energy
`Yᵀ L Y = μ`. Since `D^{1/2} Y = u`, `sqrt_mul_dotProduct_sqrt_mul` turns orthonormality of
eigenvectors `u₀, …, uₖ₋₁` into degree-weighted orthonormality of the `Yₐ`; for eigenvectors of the
`k` smallest eigenvalues the family `(Yₐ)` therefore attains the least energy of
`isLeast_laplacianEigenmap`. -/
theorem dotProduct_laplacian_mulVec_inv_sqrt_mul_eq (hdeg : ∀ i, 0 < degree W i)
    {u : V → ℝ} {μ : ℝ} (hu : u ⬝ᵥ u = 1) (hμ : normalizedLaplacian W *ᵥ u = μ • u) :
    (fun i ↦ (√(degree W i))⁻¹ * u i) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ (√(degree W i))⁻¹ * u i) = μ := by
  have hu' (i : V) (y : ℝ) : √(degree W i) * ((√(degree W i))⁻¹ * y) = y :=
    mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg i)).ne' y
  rw [← dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg]
  simp only [hu']
  rw [hμ, dotProduct_smul, hu, smul_eq_mul, mul_one]

end TauCeti.WeightedGraph
