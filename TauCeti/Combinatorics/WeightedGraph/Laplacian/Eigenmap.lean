/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Combinatorics.WeightedGraph.SpectralGap

/-!
# Laplacian eigenmaps of weighted graphs

Scaling vertex functions by the square roots of their degrees sends degree-weighted
orthonormal families to Euclidean orthonormal families. The change of variables carries
the Laplacian energy to the quadratic form of the normalized Laplacian, to which
`LinearMap.IsSymmetric.sum_eigenvalues_rev_le_sum_re_inner_apply_self` applies.

`TauCeti.WeightedGraph.isLeast_laplacianEigenmap` identifies the minimum total energy of
`k` degree-orthonormal vertex functions with the sum of the `k` smallest normalized
Laplacian eigenvalues. The functions attaining it come from the eigenbasis in
`TauCeti.WeightedGraph.exists_orthonormalBasis_laplacianEigenmap`, by dividing each
coordinate by the square root of its degree. The variational problem includes the
zero modes.

## References

* M. Belkin and P. Niyogi, *Laplacian Eigenmaps for Dimensionality Reduction and Data
  Representation*, Neural Computation 15 (2003), 1373–1396, §3.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V]

/-- Multiplication by the square roots of the degrees identifies the degree-weighted
orthonormality equations with Euclidean orthonormality. -/
theorem orthonormal_sqrt_degree_mul_iff {W : Matrix V V ℝ}
    (hdeg : ∀ i, 0 ≤ degree W i) {ι : Type*} [DecidableEq ι] (Y : ι → V → ℝ) :
    Orthonormal ℝ (fun a ↦ WithLp.toLp 2 (fun i ↦ √(degree W i) * Y a i) :
      ι → EuclideanSpace ℝ V) ↔
    ∀ a b, ∑ i, degree W i * Y a i * Y b i = if a = b then 1 else 0 := by
  rw [orthonormal_iff_ite]
  have hinner (a b : ι) :
      ⟪WithLp.toLp 2 (fun i ↦ √(degree W i) * Y a i),
        WithLp.toLp 2 (fun i ↦ √(degree W i) * Y b i)⟫_ℝ =
        ∑ i, degree W i * Y a i * Y b i := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
    simp only [star_trivial]
    refine sum_congr rfl fun i _ ↦ ?_
    calc
      (√(degree W i) * Y b i) * (√(degree W i) * Y a i) =
          (√(degree W i) * √(degree W i)) * Y a i * Y b i := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hdeg i)]
  simp only [hinner]

variable [DecidableEq V]

/-- Dividing an orthonormal eigenbasis of the normalized Laplacian by the square roots
of the degrees gives degree-orthonormal vertex functions whose individual Laplacian
energies are the corresponding eigenvalues, in decreasing order. -/
theorem exists_orthonormalBasis_laplacianEigenmap {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hdeg : ∀ i, 0 < degree W i) :
    ∃ b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V),
      let Y := fun j i ↦ b j i / √(degree W i)
      (∀ j, normalizedLaplacian W *ᵥ b j =
        (isHermitian_normalizedLaplacian hW).eigenvalues₀ j • ⇑(b j)) ∧
      (∀ a c, ∑ i, degree W i * Y a i * Y c i = if a = c then 1 else 0) ∧
      (∀ j, Y j ⬝ᵥ (laplacian W *ᵥ Y j) = (isHermitian_normalizedLaplacian hW).eigenvalues₀ j) := by
  obtain ⟨b, hb⟩ :=
    (isHermitian_normalizedLaplacian hW).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  let Y := fun j i ↦ b j i / √(degree W i)
  have hscale (j : Fin (Fintype.card V)) :
      (fun i ↦ √(degree W i) * Y j i) = (b j).ofLp := by
    funext i
    simp [Y, mul_div_cancel₀, (Real.sqrt_pos.2 (hdeg i)).ne']
  refine ⟨b, hb, (orthonormal_sqrt_degree_mul_iff (fun i ↦ (hdeg i).le) Y).1 ?_, ?_⟩
  · simpa only [hscale, WithLp.toLp_ofLp] using b.orthonormal
  · intro j
    rw [← dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg (Y j), hscale, hb,
      dotProduct_smul, smul_eq_mul]
    have hj : (b j).ofLp ⬝ᵥ (b j).ofLp = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        b.inner_eq_one j
    simp [hj]

/-- For symmetric weights with positive degrees and `k` at most the number of vertices,
the least total Laplacian energy of `k` degree-orthonormal functions is the sum of the
`k` smallest eigenvalues of the normalized Laplacian, counted with multiplicity. -/
theorem isLeast_laplacianEigenmap {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hdeg : ∀ i, 0 < degree W i) {k : ℕ} (hk : k ≤ Fintype.card V) :
    IsLeast {t | ∃ Y : Fin k → V → ℝ,
        (∀ a b, ∑ i, degree W i * Y a i * Y b i = if a = b then 1 else 0) ∧
        t = ∑ a, Y a ⬝ᵥ (laplacian W *ᵥ Y a)}
      (∑ j : Fin k, (isHermitian_normalizedLaplacian hW).eigenvalues₀ (Fin.castLE hk j).rev) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, _, horth, henergy⟩ := exists_orthonormalBasis_laplacianEigenmap hW hdeg
    let idx (j : Fin k) := (Fin.castLE hk j).rev
    refine ⟨fun j i ↦ b (idx j) i / √(degree W i), ?_, ?_⟩
    · intro a c
      simpa [idx] using horth (idx a) (idx c)
    · exact sum_congr rfl fun j _ ↦ (henergy (idx j)).symm
  · rintro t ⟨Y, hY, rfl⟩
    have horth := (orthonormal_sqrt_degree_mul_iff (fun i ↦ (hdeg i).le) Y).2 hY
    have hT := isSymmetric_toEuclideanLin_iff.2 (isHermitian_normalizedLaplacian hW)
    have h := hT.sum_eigenvalues_rev_le_sum_re_inner_apply_self finrank_euclideanSpace horth
    rw [Fintype.card_fin, ← prefixSum_def, prefixSum_eq_sum_castLE hk,
      ← IsHermitian.eigenvalues₀_eq_eigenvalues] at h
    simpa only [RCLike.re_to_real, inner_toEuclideanLin_toLp_eq_dotProduct_mulVec,
      dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg] using h

end TauCeti.WeightedGraph
