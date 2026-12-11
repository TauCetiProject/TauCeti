/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.WeightedGraph.Laplacian.Spectrum
import TauCeti.LinearAlgebra.Matrix.Eigenvectors
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Random walks and diffusion distances on weighted graphs

For a weighted graph `W` with positive degrees `dᵢ`, the random walk moves from `i` to `j`
with probability
`Pᵢⱼ = Wᵢⱼ / dᵢ`: its transition matrix is `P = D⁻¹ W`, read with `0⁻¹ = 0`. The stationary law
is `π = d / vol V`, with `vol V = ∑ⱼ dⱼ`. The squared diffusion distance at time `t` between two
vertices is the squared distance, in `L²(1 / π)`, between the laws of the walk at time `t` started
at them: `∑_z (Pᵗ(x, z) - Pᵗ(y, z))² / π(z)`.

The definitions extend algebraically to arbitrary real matrices. Rows of degree zero in `P`
vanish, and terms with `π(z) = 0` contribute zero to the diffusion formula, by division by zero.
The probability-law interpretation requires nonnegative weights and positive degrees; the
stationarity and spectral statements additionally use symmetry where indicated below.

With positive degrees, `P = D^{-1/2} (I - 𝓛) D^{1/2}`, where `𝓛` is the normalized Laplacian. The
orthonormal eigenvectors `uⱼ` of the symmetric matrix `𝓛` therefore give eigenvectors
`ψⱼ = √(vol V) D^{-1/2} uⱼ` of `P`, with eigenvalues `λⱼ = 1 - μⱼ ∈ [-1, 1]` where `μⱼ ∈ [0, 2]`
are the eigenvalues of `𝓛`, and the `ψⱼ` are orthonormal in `L²(π)`. For every such family the
walk has the spectral expansion `Pᵗ(x, z) = ∑ⱼ λⱼᵗ ψⱼ(x) ψⱼ(z) π(z)`, and the squared diffusion
distance is the squared Euclidean distance `∑ⱼ λⱼ^{2t} (ψⱼ(x) - ψⱼ(y))²` between the images of
`x` and `y` under the diffusion map `x ↦ (λⱼᵗ ψⱼ(x))ⱼ`.

## Main definitions

* `TauCeti.WeightedGraph.stationary W`: the normalized degree vector `π = d / vol V`.
* `TauCeti.WeightedGraph.transitionMatrix W`: the transition matrix `P = D⁻¹ W`.
* `TauCeti.WeightedGraph.diffusionDistSq W t x y`: the squared diffusion distance at time `t`.

## Main results

* `TauCeti.WeightedGraph.transitionMatrix_mem_rowStochastic`: with nonnegative weights and
  nonzero degrees, `P` is row stochastic.
* `TauCeti.WeightedGraph.hasDetailedBalance_transitionMatrix`: reversibility,
  `πᵢ Pᵢⱼ = πⱼ Pⱼᵢ`, for every weighted graph.
* `TauCeti.WeightedGraph.stationary_vecMul_transitionMatrix`: stationarity, `π P = π`.
* `TauCeti.WeightedGraph.transitionMatrix_eq_diagonal_mul_one_sub_normalizedLaplacian_mul_diagonal`:
  `P = D^{-1/2} (I - 𝓛) D^{1/2}` with positive degrees.
* `TauCeti.WeightedGraph.exists_eigenbasis_transitionMatrix`: with positive degrees, `P` has an
  eigenbasis, orthonormal in `L²(π)`, with eigenvalues in `[-1, 1]`, and the spectral expansion
  `P(x, z) = ∑ⱼ λⱼ ψⱼ(x) ψⱼ(z) π(z)`.
* `TauCeti.WeightedGraph.diffusionDistSq_eq_sum`: for every `L²(π)`-orthonormal eigenbasis of `P`,
  the squared diffusion distance is `∑ⱼ λⱼ^{2t} (ψⱼ(x) - ψⱼ(y))²`; no hypothesis on `W` is needed.
* `TauCeti.WeightedGraph.diffusionDistSq_eq`: both statements together, for a weighted graph with
  positive degrees.

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, §1.5, p. 14.
* J. Wang, *Geometric Structure of High-Dimensional Data and Dimensionality Reduction*, Springer,
  2012, Definition 14.3, p. 290, and Lemma 14.1, p. 291.
* R. R. Coifman and S. Lafon, *Diffusion maps*, Appl. Comput. Harmon. Anal. 21 (2006), 5–30.

The transition matrix and the reversibility of the walk are adapted from
`ASGT/StandIns/KernelsAndSpectralMethods.lean` (`transitionMatrix`,
`isSymm_diagonal_stationary_mul_transitionMatrix`) of B. Braams, `lean-ASGT`,
<https://github.com/bjbraams/lean-ASGT>; the rest was written for this file, with AI assistance
(Claude).
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] {W : Matrix V V ℝ}

/-- The normalized degree vector `π = d / vol V`, where `vol V = ∑ⱼ dⱼ`. For a weighted graph
with positive degrees this is the stationary probability law. When `vol V = 0`, for instance
for `W = 0`, the algebraic formula gives `0`. -/
noncomputable def stationary (W : Matrix V V ℝ) (i : V) : ℝ :=
  degree W i / graphVolume W univ

/-- The defining formula of the stationary law. -/
theorem stationary_def (W : Matrix V V ℝ) (i : V) :
    stationary W i = degree W i / ∑ j, degree W j := by
  rw [stationary, graphVolume_univ]

/-- The normalized degree vector of the zero matrix is zero. -/
@[simp] theorem stationary_zero : stationary (0 : Matrix V V ℝ) = 0 := by
  ext i
  simp [stationary_def]

/-- With nonnegative weights the stationary law is nonnegative. -/
theorem stationary_nonneg (hW : ∀ i j, 0 ≤ W i j) (i : V) : 0 ≤ stationary W i :=
  div_nonneg (degree_nonneg (hW i)) (graphVolume_nonneg hW univ)

/-- The entries of `stationary W` sum to one when the total degree is nonzero. Together with
`stationary_nonneg`, nonnegative weights then give a probability vector. -/
theorem sum_stationary (h : ∑ j, degree W j ≠ 0) : ∑ i, stationary W i = 1 := by
  simp only [stationary_def, ← sum_div, div_self h]

variable [DecidableEq V]

/-- The transition matrix `P = D⁻¹ W` of the random walk on `W`, read with `0⁻¹ = 0`: a vertex of
degree `0` gives a zero row. -/
noncomputable def transitionMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (fun i ↦ (degree W i)⁻¹) * W

/-- The defining formula of the transition matrix. -/
theorem transitionMatrix_def (W : Matrix V V ℝ) :
    transitionMatrix W = diagonal (fun i ↦ (degree W i)⁻¹) * W := (rfl)

/-- When every degree is nonzero, the random-walk Laplacian is `I - P`. -/
theorem randomWalkLaplacian_eq_one_sub_transitionMatrix (h : ∀ i, degree W i ≠ 0) :
    randomWalkLaplacian W = 1 - transitionMatrix W := by
  rw [randomWalkLaplacian_eq_one_sub h, transitionMatrix_def]

/-- The entries of the transition matrix: `Pᵢⱼ = Wᵢⱼ / dᵢ`, read with `0⁻¹ = 0`. -/
theorem transitionMatrix_apply (W : Matrix V V ℝ) (i j : V) :
    transitionMatrix W i j = (degree W i)⁻¹ * W i j := by
  rw [transitionMatrix_def, diagonal_mul]

/-- The transition matrix of the zero matrix is zero. -/
@[simp] theorem transitionMatrix_zero : transitionMatrix (0 : Matrix V V ℝ) = 0 := by
  simp [transitionMatrix_def]

/-- A vertex of degree zero gives a zero row of the transition matrix. -/
@[simp] theorem transitionMatrix_apply_of_degree_eq_zero {i : V}
    (h : degree W i = 0) (j : V) : transitionMatrix W i j = 0 := by
  simp [transitionMatrix_apply, h]

/-- With nonnegative weights and nonzero degrees, the transition matrix is row stochastic. -/
theorem transitionMatrix_mem_rowStochastic (hW : ∀ i j, 0 ≤ W i j)
    (hdeg : ∀ i, degree W i ≠ 0) : transitionMatrix W ∈ rowStochastic ℝ V := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [transitionMatrix_apply]
    exact mul_nonneg (inv_nonneg.2 (degree_nonneg (hW i))) (hW i j)
  · simp only [transitionMatrix_apply, ← mul_sum, ← degree_def, inv_mul_cancel₀ (hdeg i)]

/-- With nonnegative weights, `πᵢ Pᵢⱼ = Wᵢⱼ / vol V`. At a vertex of degree `0` both sides
vanish, since all weights there are `0`. -/
theorem stationary_mul_transitionMatrix (hW : ∀ i j, 0 ≤ W i j) (i j : V) :
    stationary W i * transitionMatrix W i j = W i j / graphVolume W univ := by
  rw [stationary_def, transitionMatrix_apply, graphVolume_univ]
  by_cases hd : degree W i = 0
  · simp [apply_eq_zero_of_degree_eq_zero (hW i) hd j]
  · field_simp

/-- **Reversibility of the random walk** (Chung, §1.5): for a weighted graph,
`πᵢ Pᵢⱼ = πⱼ Pⱼᵢ`. -/
theorem hasDetailedBalance_transitionMatrix (hW : IsWeightedGraph W) :
    (transitionMatrix W).HasDetailedBalance (stationary W) := by
  rw [hasDetailedBalance_iff]
  intro i j
  rw [stationary_mul_transitionMatrix hW.nonneg, stationary_mul_transitionMatrix hW.nonneg,
    hW.apply_comm]

/-- **Stationarity** (Chung, §1.5): for a weighted graph, `π P = π`. -/
theorem stationary_vecMul_transitionMatrix (hW : IsWeightedGraph W) :
    stationary W ᵥ* transitionMatrix W = stationary W := by
  ext j
  simp only [vecMul, dotProduct, stationary_mul_transitionMatrix hW.nonneg]
  rw [graphVolume_univ, ← sum_div, stationary_def, degree_def]
  exact congrArg (· / _) (sum_congr rfl fun i _ ↦ hW.apply_comm i j)

/-- The squared diffusion distance `∑_z (Pᵗ(x, z) - Pᵗ(y, z))² / π(z)` at time `t` between the
vertices `x` and `y`. For nonnegative weights and positive degrees this is the squared distance
in `L²(1 / π)` between the laws at time `t` of the random walks started at `x` and `y`. For an
arbitrary matrix it is an algebraic formula; terms with zero stationary weight contribute zero. -/
noncomputable def diffusionDistSq (W : Matrix V V ℝ) (t : ℕ) (x y : V) : ℝ :=
  ∑ z, ((transitionMatrix W ^ t) x z - (transitionMatrix W ^ t) y z) ^ 2 / stationary W z

/-- The defining formula of the squared diffusion distance. -/
theorem diffusionDistSq_def (W : Matrix V V ℝ) (t : ℕ) (x y : V) :
    diffusionDistSq W t x y =
      ∑ z, ((transitionMatrix W ^ t) x z - (transitionMatrix W ^ t) y z) ^ 2 /
        stationary W z := (rfl)

/-- The squared diffusion distance from a vertex to itself is `0`. -/
@[simp] theorem diffusionDistSq_self (W : Matrix V V ℝ) (t : ℕ) (x : V) :
    diffusionDistSq W t x x = 0 := by
  simp [diffusionDistSq_def]

/-- The squared diffusion distance is symmetric. -/
theorem diffusionDistSq_comm (W : Matrix V V ℝ) (t : ℕ) (x y : V) :
    diffusionDistSq W t x y = diffusionDistSq W t y x := by
  simp only [diffusionDistSq_def, ← neg_sub ((transitionMatrix W ^ t) x _), neg_sq]

/-- With nonnegative weights the squared diffusion distance is nonnegative. -/
theorem diffusionDistSq_nonneg (hW : ∀ i j, 0 ≤ W i j) (t : ℕ) (x y : V) :
    0 ≤ diffusionDistSq W t x y :=
  sum_nonneg fun z _ ↦ div_nonneg (sq_nonneg _) (stationary_nonneg hW z)

/-- **Diffusion distance as a Euclidean distance** (Wang, Lemma 14.1): if `ψ j`, for `j` in an
index type with as many elements as `V`, are eigenvectors of the transition matrix with eigenvalues
`lam j`, orthonormal in `L²(π)`, then the squared diffusion distance at time `t` is
`∑ⱼ lam j ^ (2 t) (ψ j x - ψ j y)²`: the diffusion map `x ↦ (lam j ^ t * ψ j x)ⱼ` realizes
squared diffusion distance as squared Euclidean distance. Distinct vertices can have zero
diffusion distance. No hypothesis on `W` is needed. -/
theorem diffusionDistSq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ}
    {ψ : ι → V → ℝ} (hcard : Fintype.card ι = Fintype.card V)
    (hP : ∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j)
    (hψ : ∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0)
    (t : ℕ) (x y : V) :
    diffusionDistSq W t x y = ∑ j, lam j ^ (2 * t) * (ψ j x - ψ j y) ^ 2 := by
  set c : ι → ℝ := fun j ↦ lam j ^ t * (ψ j x - ψ j y) with hc
  -- By the spectral expansion, the two rows of `Pᵗ` differ by `π(z) ∑ⱼ cⱼ ψⱼ(z)`.
  have hdiff (z : V) : (transitionMatrix W ^ t) x z - (transitionMatrix W ^ t) y z =
      stationary W z * ∑ j, c j * ψ j z := by
    have hexp := pow_apply_eq_sum_of_mulVec_eq_smul hcard hP hψ t
    rw [hexp, hexp, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hsq (a b : ℝ) : (b * a) ^ 2 / b = b * a ^ 2 := by
    calc
      (b * a) ^ 2 / b = (b * a ^ 2) * b / b := by ring
      _ = b * a ^ 2 := mul_div_cancel_of_imp fun hb ↦ by simp [hb]
  calc diffusionDistSq W t x y = ∑ z, stationary W z * (∑ j, c j * ψ j z) ^ 2 := by
        simp only [diffusionDistSq_def, hdiff, hsq]
    _ = ∑ j, c j ^ 2 := sum_weight_mul_sq_eq_sum_sq hψ c
    _ = ∑ j, lam j ^ (2 * t) * (ψ j x - ψ j y) ^ 2 := by
        simp only [hc, mul_pow, pow_mul']

/-- With positive degrees, the transition matrix is the conjugate
`P = D^{-1/2} (I - 𝓛) D^{1/2}` of `I - 𝓛`, where `𝓛` is the normalized Laplacian. -/
theorem transitionMatrix_eq_diagonal_mul_one_sub_normalizedLaplacian_mul_diagonal
    (hdeg : ∀ i, 0 < degree W i) :
    transitionMatrix W = diagonal (fun i ↦ (√(degree W i))⁻¹) * (1 - normalizedLaplacian W) *
      diagonal (fun i ↦ √(degree W i)) := by
  ext i j
  simp only [mul_diagonal, diagonal_mul, Matrix.sub_apply, normalizedLaplacian_apply,
    laplacian_def, transitionMatrix_apply]
  have hi : √(degree W i) ≠ 0 := (Real.sqrt_pos.2 (hdeg i)).ne'
  have hj : √(degree W j) ≠ 0 := (Real.sqrt_pos.2 (hdeg j)).ne'
  have hd : degree W i ≠ 0 := (hdeg i).ne'
  have hsq : √(degree W i) ^ 2 = degree W i := Real.sq_sqrt (hdeg i).le
  rcases eq_or_ne i j with rfl | hij
  · simp only [one_apply_eq, diagonal_apply_eq]
    field_simp
    linear_combination (W i i - degree W i) * hsq
  · simp only [one_apply_ne hij, diagonal_apply_ne _ hij]
    field_simp
    linear_combination W i j * hsq

/-- **The spectral expansion of the random walk** (Chung, §1.5): for a weighted graph with
positive degrees, the transition matrix has eigenvectors `ψ j`, orthonormal in `L²(π)`, with
eigenvalues `lam j ∈ [-1, 1]`, and `P(x, z) = ∑ⱼ lam j ψ j x ψ j z π(z)`. -/
theorem exists_eigenbasis_transitionMatrix (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) :
    ∃ (lam : V → ℝ) (ψ : V → V → ℝ),
      (∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j) ∧
      (∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0) ∧
      (∀ j, |lam j| ≤ 1) ∧
      (∀ x z, transitionMatrix W x z = ∑ j, lam j * ψ j x * (stationary W z * ψ j z)) := by
  have hN := isHermitian_normalizedLaplacian hW.symm
  set u := hN.eigenvectorBasis
  have hs (i : V) : √(degree W i) ≠ 0 := (Real.sqrt_pos.2 (hdeg i)).ne'
  -- `ψ j = √(vol V) D^{-1/2} u j`, for the orthonormal eigenvectors `u j` of `𝓛`.
  set ψ : V → V → ℝ := fun j ↦
    √(graphVolume W univ) • (diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ ⇑(u j)) with hψ_def
  have hP (j : V) : transitionMatrix W *ᵥ ψ j = (1 - hN.eigenvalues j) • ψ j := by
    have hu : (1 - normalizedLaplacian W) *ᵥ ⇑(u j) =
        (1 - hN.eigenvalues j) • ⇑(u j) := by
      have hNu : normalizedLaplacian W *ᵥ ⇑(u j) = hN.eigenvalues j • ⇑(u j) :=
        hN.mulVec_eigenvectorBasis j
      simp only [sub_mulVec, one_mulVec, hNu, sub_smul, one_smul]
    rw [hψ_def, mulVec_smul,
      mulVec_diagonal_mulVec_eq_smul_of_mulVec_eq_smul
        (transitionMatrix_eq_diagonal_mul_one_sub_normalizedLaplacian_mul_diagonal hdeg)
        (fun i ↦ mul_inv_cancel₀ (hs i)) hu, smul_comm]
  have hψ (j l : V) : ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0 := by
    rw [← orthonormal_iff_ite.1 u.orthonormal j l, PiLp.inner_apply]
    have hscale (z : V) : stationary W z *
        (√(graphVolume W univ) * (√(degree W z))⁻¹) ^ 2 = 1 := by
      have hvol : 0 < graphVolume W univ := by
        rw [graphVolume_univ]
        exact (hdeg z).trans_le (single_le_sum (fun k _ ↦ (hdeg k).le) (mem_univ z))
      simp only [stationary, mul_pow, inv_pow, Real.sq_sqrt hvol.le,
        Real.sq_sqrt (hdeg z).le]
      field_simp [hvol.ne', (hdeg z).ne']
    calc
      _ = ∑ z, stationary W z *
          ((√(graphVolume W univ) * (√(degree W z))⁻¹) * u j z) *
          ((√(graphVolume W univ) * (√(degree W z))⁻¹) * u l z) := by
        refine sum_congr rfl fun z _ ↦ ?_
        simp only [hψ_def, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
        ring
      _ = ∑ z, u j z * u l z :=
        sum_weight_mul_mul_of_mul_sq_eq_one hscale (fun z ↦ u j z) (fun z ↦ u l z)
      _ = _ := by
        refine sum_congr rfl fun z _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        ring
  refine ⟨fun j ↦ 1 - hN.eigenvalues j, ψ, hP, hψ, fun j ↦ ?_, fun x z ↦ ?_⟩
  · -- The eigenvalues of `𝓛` lie in `[0, 2]`.
    have hμ := mem_Icc_of_mem_spectrum_normalizedLaplacian hW
      (hN.eigenvalues_mem_spectrum_real j)
    exact abs_le.2 ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  · simpa only [pow_one] using pow_apply_eq_sum_of_mulVec_eq_smul rfl hP hψ 1 x z

/-- **Diffusion maps** (Wang, Definition 14.3 and Lemma 14.1): for a weighted graph with positive
degrees, the transition matrix `P` has an eigenbasis `ψ j`, orthonormal in `L²(π)`, with
eigenvalues `lam j ∈ [-1, 1]` and the spectral expansion `P(x, z) = ∑ⱼ lam j ψ j x ψ j z π(z)`;
and for every eigenbasis of `P` orthonormal in `L²(π)`, the squared diffusion distance at time `t`
is `∑ⱼ lam j ^ (2 t) (ψ j x - ψ j y)²`. -/
theorem diffusionDistSq_eq (hW : IsWeightedGraph W) (hdeg : ∀ i, 0 < degree W i) :
    (∃ (lam : V → ℝ) (ψ : V → V → ℝ),
      (∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j) ∧
      (∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0) ∧
      (∀ j, |lam j| ≤ 1) ∧
      (∀ x z, transitionMatrix W x z = ∑ j, lam j * ψ j x * (stationary W z * ψ j z))) ∧
    (∀ (lam : V → ℝ) (ψ : V → V → ℝ),
      (∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j) →
      (∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0) →
      ∀ (t : ℕ) (x y : V),
        diffusionDistSq W t x y = ∑ j, lam j ^ (2 * t) * (ψ j x - ψ j y) ^ 2) :=
  ⟨exists_eigenbasis_transitionMatrix hW hdeg,
    fun _ _ hP hψ ↦ diffusionDistSq_eq_sum rfl hP hψ⟩

end TauCeti.WeightedGraph
