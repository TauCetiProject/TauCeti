/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Spectral projectors, traces, continuity and measurability of the Hermitian functional calculus

For a Hermitian matrix `A` over `𝕜 = ℝ` or `ℂ` (any `RCLike` field) and a real function `f`,
Mathlib's continuous functional calculus defines the matrix `cfc f A`. Every real function is
continuous on the finite spectrum of `A`, so `cfc f A` is meaningful for arbitrary `f`. This file
relates it to the eigenspaces of `A` and studies its dependence on `A`.

*Eigenvectors and spectral projectors.* The Euclidean operator of `cfc f A` multiplies an
eigenvector of `A` with eigenvalue `μ` by `f μ`, so it is the functional calculus
`LinearMap.IsSymmetric.cfc` of the symmetric operator `Matrix.toEuclideanLin A`. For a set
`Ω ⊆ ℝ`, the Euclidean operator of the star projection `cfc (Ω.indicator 1) A` (see
`TauCeti.isStarProjection_cfc_indicator`) is therefore the orthogonal projection onto the sum
`Module.End.pointSpectralSubspace A.toEuclideanLin Ω` of the eigenspaces of `A` at eigenvalues in
`Ω`. For `Ω = [c, ∞)` this is the fixed-threshold spectral projector `P_[c,∞)(A)`, the cluster
object used for spectral subspaces in the presence of eigenvalue multiplicity.

*Intertwiners.* A rectangular matrix `V` with `A * V = V * B` for Hermitian `A` and `B` also
satisfies `cfc f A * V = V * cfc f B`, since both functional calculi agree with one polynomial on
the two finite spectra. Compressing `cfc f A` to an `A`-invariant subspace thus gives the
functional calculus of the compression of `A`. For the same reason the functional calculus
commutes with transposition, and, being a continuous unital ⋆-algebra isomorphism, reindexing
rows and columns along one equivalence commutes with it too. The coordinate inclusions of the two
blocks intertwine a block diagonal Hermitian matrix with its blocks, so the functional calculus
acts blockwise on it, and likewise on a block-diagonal matrix with any number of blocks.

*Traces.* The trace of `cfc f A` is `∑ᵢ f(aᵢ)` over the eigenvalues `aᵢ` of `A`. For a second
Hermitian matrix `B` with eigenvalues `bⱼ`, the trace of `cfc f A * cfc g B` is
`∑ᵢ ∑ⱼ f(aᵢ) g(bⱼ) ‖⟪uᵢ, vⱼ⟫‖²`, where `uᵢ` and `vⱼ` are the orthonormal eigenvectors. This reduces
trace inequalities for noncommuting Hermitian matrices, such as the positivity of relative entropy,
to scalar inequalities between eigenvalues.

*Frobenius norms.* The squared Frobenius norm of `cfc f A` is `∑ᵢ f(aᵢ)²`. It depends only on the
characteristic polynomial of `A`, so Hermitian matrices with the same characteristic polynomial
have functional calculi of the same Frobenius norm.

*Continuity.* For continuous `f`, the map `A ↦ cfc f A` is continuous on the Hermitian matrices
for the entrywise topology. This is Mathlib's continuity of the isometric functional calculus in
its operator variable, which is available for matrices under the scoped `ℓ²` operator norm.

*Measurability.* For continuous `f`, the map `A ↦ cfc f A` is Borel measurable on all of
`Matrix n n 𝕜`: it is continuous on the closed set of Hermitian matrices and zero off it. Since the
spectrum of a matrix is finite, pointwise convergence `F k → f` gives `cfc (F k) A → cfc f A`, so
measurability passes to pointwise limits of continuous functions. The indicator of a closed set is
such a limit, so spectral projectors `A ↦ cfc (Ω.indicator 1) A` for closed `Ω`, in particular the
fixed-threshold projectors, are Borel measurable even though they are not continuous. Composing
with a measurable random matrix `ω ↦ A ω` gives measurability of `ω ↦ cfc f (A ω)` and of
`ω ↦ P_[c,∞)(A ω)`; no Hermitian hypothesis on `A ω` is needed for this.

## Main results

* `Matrix.cfc_sqrt_mul_cfc_mul_cfc_sqrt`, `Matrix.cfc_inv_sqrt_mul_cfc_mul_cfc_inv_sqrt` —
  congruence by `A^(1/2)` or `A^(-1/2)` multiplies or divides the scalar function by the identity;
* `Matrix.IsHermitian.cfc_mul_eq_mul_cfc` — `A * V = V * B` implies `cfc f A * V = V * cfc f B`;
* `Matrix.cfc_transpose`, `Matrix.cfc_reindex` — the functional calculus commutes with
  transposition and with reindexing;
* `Matrix.cfc_mul_mul_conjTranspose` — `cfc f (V * X * Vᴴ) = V * cfc f X * Vᴴ` for an isometry `V`
  and `f 0 = 0`;
* `Matrix.cfc_diagonal_ofReal` — the functional calculus of a real diagonal matrix;
* `Matrix.cfc_fromBlocks_zero₁₂_zero₂₁` — the functional calculus of a block diagonal Hermitian
  matrix is block diagonal, with the functional calculi of the blocks on the diagonal;
* `Matrix.cfc_blockDiagonal` — the functional calculus of a block-diagonal Hermitian matrix acts
  blockwise;
* `Matrix.IsHermitian.star_eigenvectorUnitary_mul_cfc_mul_eigenvectorUnitary` — in the eigenbasis
  of Hermitian `A`, `cfc f A` is `diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)`;
* `Matrix.IsHermitian.cfc_mulVec_of_mulVec_eq_smul` — `A *ᵥ v = (μ : 𝕜) • v` implies
  `cfc f A *ᵥ v = (f μ : 𝕜) • v`;
* `Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul` — `cfc f A` acts by `f μ` on an
  eigenvector of `A` with eigenvalue `μ`;
* `Matrix.IsHermitian.toEuclideanLin_cfc` — the Euclidean operator of `cfc f A` is the symmetric
  functional calculus `LinearMap.IsSymmetric.cfc f` of `A.toEuclideanLin`;
* `Matrix.IsHermitian.cfc_eq_sum_smul_mul_single_mul_star` — the expansion
  `cfc f A = ∑ i, f (λ i) • (U * single i i 1 * star U)` over the rank-one eigenprojections, which
  are positive semidefinite by `Matrix.posSemidef_mul_single_one_mul_conjTranspose`;
* `Matrix.IsHermitian.sum_smul_cfc_indicator_eq_cfc`, `Matrix.IsHermitian.sum_smul_cfc_indicator`:
  the spectral decompositions `cfc f A = ∑ c, f c • cfc ({c}.indicator 1) A` and
  `A = ∑ c, c • cfc ({c}.indicator 1) A` over the eigenvalues `c` of `A`;
* `Matrix.IsHermitian.toEuclideanLin_cfc_indicator` — the Euclidean operator of
  `cfc (Ω.indicator 1) A` is the orthogonal projection onto the point-spectral subspace
  `Module.End.pointSpectralSubspace A.toEuclideanLin Ω`;
* `Matrix.IsHermitian.trace_cfc`, `Matrix.IsHermitian.trace_cfc_eq_sum_eigenvalues₀`,
  `Matrix.IsHermitian.rank_cfc`,
  `Matrix.IsHermitian.trace_cfc_mul_cfc` and `Matrix.IsHermitian.re_trace_cfc_mul_cfc` — the
  traces and rank of `cfc f A`, and traces of `cfc f A * cfc g B`, in terms of eigenvalues and
  eigenvector overlaps;
* `Matrix.IsHermitian.re_trace_cfc_abs` — the trace norm `Tr |A|` is the sum of the absolute values
  of the eigenvalues of `A`;
* `Matrix.IsHermitian.trace_cfc_mul_mul_cfc_mul_conjTranspose` and
  `Matrix.IsHermitian.re_trace_cfc_mul_mul_cfc_mul_conjTranspose` — the trace of
  `cfc f A * K * cfc g B * Kᴴ` and its real part for rectangular `K`;
* `TauCeti.re_trace_sum_cfc_mul_cfc_nonneg` — scalar inequalities on pairs of spectral points
  lift to nonnegative traces of sums of products of functional calculi;
* `Matrix.IsHermitian.frobenius_norm_cfc_sq`,
  `Matrix.IsHermitian.frobenius_norm_cfc_sq_eq_sum_roots` and
  `Matrix.IsHermitian.frobenius_norm_cfc_eq_of_charpoly_eq` — the Frobenius norm of `cfc f A` in
  terms of the eigenvalues of `A`, and its dependence on the characteristic polynomial alone;
* `TauCeti.continuousOn_matrix_cfc` — for continuous `f`, `A ↦ cfc f A` is continuous on the
  Hermitian matrices;
* `TauCeti.tendsto_matrix_cfc_fun` — pointwise convergence of functions gives convergence of
  their functional calculi at every matrix;
* `TauCeti.tendsto_matrix_cfc_smul_nhds_one` — for `f` continuous at the nonzero eigenvalues of
  `A`, `cfc f (c • A) → cfc f A` as `c → 1`;
* `TauCeti.measurable_matrix_cfc` — for continuous `f`, `A ↦ cfc f A` is measurable;
* `TauCeti.measurable_matrix_cfc_of_tendsto` — the same for pointwise limits of continuous `f`;
* `TauCeti.measurable_matrix_cfc_indicator` — for closed `Ω`, the spectral projector
  `A ↦ cfc (Ω.indicator 1) A` is measurable.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  §§2.5 and 7.2 (the spectral theorem and functions of Hermitian matrices).
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), §VII.3
  (spectral projectors of Hermitian matrices).
-/

public section

open Filter Polynomial Topology
open scoped InnerProductSpace

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- Multiplying the functional calculus by its Hermitian matrix on the left multiplies the
scalar function by the identity. -/
theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A :=
  (TauCeti.cfc_id_mul f A (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint).symm

/-- Multiplying the functional calculus by its Hermitian matrix on the right multiplies the
scalar function by the identity. -/
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A :=
  (TauCeti.cfc_mul_id f A (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint).symm

/-- Congruence by `A^(1/2)` multiplies the scalar function by the identity:
`A^(1/2) u(A) A^(1/2) = cfc (fun x ↦ x * u x) A` for `A` with spectrum in `[0, ∞)`. -/
theorem cfc_sqrt_mul_cfc_mul_cfc_sqrt (hA : spectrum ℝ A ⊆ Set.Ici 0) (u : ℝ → ℝ) :
    cfc Real.sqrt A * cfc u A * cfc Real.sqrt A = cfc (fun x ↦ x * u x) A := by
  have hc (v : ℝ → ℝ) : ContinuousOn v (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  rw [← cfc_mul _ _ A (hc _) (hc _), ← cfc_mul _ _ A (hc _) (hc _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (hA hx)]

/-- Congruence by `A^(-1/2)` divides the scalar function by the identity:
`A^(-1/2) u(A) A^(-1/2) = cfc (fun x ↦ u x / x) A` for `A` with spectrum in `[0, ∞)`. -/
theorem cfc_inv_sqrt_mul_cfc_mul_cfc_inv_sqrt (hA : spectrum ℝ A ⊆ Set.Ici 0) (u : ℝ → ℝ) :
    cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc u A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A =
      cfc (fun x ↦ u x / x) A := by
  have hc (v : ℝ → ℝ) : ContinuousOn v (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  rw [← cfc_mul _ _ A (hc _) (hc _), ← cfc_mul _ _ A (hc _) (hc _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [mul_comm, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hA hx), div_eq_inv_mul]

/-- **The functional calculus preserves intertwiners.** If a rectangular matrix `V` intertwines
the Hermitian matrices `A` and `B`, that is `A * V = V * B`, then `cfc f A * V = V * cfc f B` for
every real function `f`. -/
theorem IsHermitian.cfc_mul_eq_mul_cfc {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m 𝕜} {V : Matrix n m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * V = V * B) (f : ℝ → ℝ) : cfc f A * V = V * cfc f B := by
  -- Replace `f` by a polynomial `q` agreeing with it on the spectra of `A` and `B`.
  classical
  set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hA' : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hB' : cfc f B = aeval B (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q B hB.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  rw [hA', hB', aeval_mul_eq_mul_aeval h]

/-- **The functional calculus commutes with transposition**: `cfc f Aᵀ = (cfc f A)ᵀ`. -/
@[simp]
theorem cfc_transpose (f : ℝ → ℝ) (A : Matrix n n 𝕜) : cfc f Aᵀ = (cfc f A)ᵀ := by
  by_cases hA : A.IsHermitian
  · -- Replace `f` by a polynomial `q` agreeing with it on the spectra of `A` and `Aᵀ`.
    classical
    set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ Aᵀ.finite_real_spectrum.toFinset
    set q : ℝ[X] := Lagrange.interpolate s id f
    have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
      Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
    have h1 : cfc f A = aeval A q := by
      rw [← cfc_polynomial q A hA.isSelfAdjoint]
      exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
    have h2 : cfc f Aᵀ = aeval Aᵀ q := by
      rw [← cfc_polynomial q Aᵀ hA.transpose.isSelfAdjoint]
      exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
    rw [h1, h2, aeval_eq_sum_range, aeval_eq_sum_range, transpose_sum]
    simp [transpose_smul, transpose_pow]
  · have hA' : ¬IsSelfAdjoint Aᵀ := fun h ↦ hA (isHermitian_transpose_iff.1 h.isHermitian)
    rw [cfc_apply_of_not_predicate A (fun h ↦ hA h.isHermitian),
      cfc_apply_of_not_predicate _ hA', transpose_zero]

/-- **The functional calculus commutes with reindexing** rows and columns along one equivalence:
`cfc f (reindex e e A) = reindex e e (cfc f A)`. -/
theorem cfc_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m) (f : ℝ → ℝ)
    (A : Matrix n n 𝕜) : cfc f (reindex e e A) = reindex e e (cfc f A) := by
  let φ : Matrix n n 𝕜 →⋆ₐ[𝕜] Matrix m m 𝕜 :=
    { (reindexAlgEquiv 𝕜 𝕜 e).toAlgHom with
      map_star' := fun B ↦ by simp [star_eq_conjTranspose] }
  have hφ : ∀ B, φ B = reindex e e B := fun _ ↦ rfl
  by_cases hA : IsSelfAdjoint A
  · simpa only [hφ] using (StarAlgHom.map_cfc φ f A (A.finite_real_spectrum.continuousOn _)
      (continuous_id.matrix_reindex e e) hA (hA.map φ)).symm
  · have hA' : ¬IsSelfAdjoint (reindex e e A) := fun h ↦ hA <| by
      rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_reindex] at h
      exact (reindex e e).injective h
    rw [cfc_apply_of_not_predicate A hA, cfc_apply_of_not_predicate _ hA']
    simp

/-- **The functional calculus acts blockwise on block diagonal matrices**: for Hermitian `A` and
`D`, `cfc f (fromBlocks A 0 0 D) = fromBlocks (cfc f A) 0 0 (cfc f D)`. -/
theorem cfc_fromBlocks_zero₁₂_zero₂₁ {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜}
    {D : Matrix m m 𝕜} (hA : A.IsHermitian) (hD : D.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 D) = fromBlocks (cfc f A) 0 0 (cfc f D) := by
  -- The coordinate inclusions `fromRows 1 0` and `fromRows 0 1` of the two blocks intertwine
  -- `fromBlocks A 0 0 D` with `A` and with `D`; their columns pick out the columns of `cfc f`.
  have hM : (fromBlocks A 0 0 D).IsHermitian := hA.fromBlocks (by simp) hD
  have h₁ := hM.cfc_mul_eq_mul_cfc hA (V := fromRows 1 0)
    (by simp [fromBlocks_mul_fromRows, fromRows_mul]) f
  have h₂ := hM.cfc_mul_eq_mul_cfc hD (V := fromRows 0 1)
    (by simp [fromBlocks_mul_fromRows, fromRows_mul]) f
  -- The two inclusions are the two column groups of the identity.
  calc cfc f (fromBlocks A 0 0 D)
      = cfc f (fromBlocks A 0 0 D) * fromCols (fromRows 1 0) (fromRows 0 1) := by
        rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, mul_one]
    _ = fromBlocks (cfc f A) 0 0 (cfc f D) := by
        rw [mul_fromCols, h₁, h₂]
        simp [fromRows_mul, fromCols_fromRows_eq_fromBlocks]

/-- **The functional calculus acts blockwise on block-diagonal matrices**: for Hermitian blocks
`M k`, `cfc f (blockDiagonal M) = blockDiagonal (fun k ↦ cfc f (M k))`. -/
theorem cfc_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    {M : o → Matrix m m 𝕜} (hM : ∀ k, (M k).IsHermitian) (f : ℝ → ℝ) :
    cfc f (blockDiagonal M) = blockDiagonal fun k ↦ cfc f (M k) := by
  ext ⟨i, k'⟩ ⟨j, k⟩
  -- The inclusion `V` of the `k`-th block intertwines `blockDiagonal M` with `M k`.
  set V : Matrix (m × o) m 𝕜 := of fun p l ↦ if p = (l, k) then 1 else 0
  have hV : blockDiagonal M * V = V * M k := by
    ext ⟨i, k'⟩ j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hk : k' = k <;> simp [V, blockDiagonal_apply, hk]
  have h := congr_fun₂ ((isHermitian_blockDiagonal_iff.2 hM).cfc_mul_eq_mul_cfc (hM k) hV f)
    (i, k') j
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  by_cases hk : k' = k <;> simpa [V, blockDiagonal_apply, hk] using h

/-- **The functional calculus of an isometric conjugate.** For `V` with `Vᴴ * V = 1` and a real
function `f` with `f 0 = 0`, `cfc f (V * X * Vᴴ) = V * cfc f X * Vᴴ` for every square `X`. -/
theorem cfc_mul_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m] {X : Matrix m m 𝕜}
    {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1) {f : ℝ → ℝ} (hf : f 0 = 0) :
    cfc f (V * X * Vᴴ) = V * cfc f X * Vᴴ := by
  by_cases hX : X.IsHermitian
  swap
  · -- Then `V * X * Vᴴ` is not Hermitian either, and both sides are `0`.
    have hX' := mul_mul_mul_mul_of_mul_eq_one hV X
    have hVX : ¬IsSelfAdjoint (V * X * Vᴴ) := fun h ↦ hX <| by
      simpa only [hX'] using isHermitian_conjTranspose_mul_mul V h.isHermitian
    rw [cfc_apply_of_not_predicate X (mt IsSelfAdjoint.isHermitian hX),
      cfc_apply_of_not_predicate _ hVX, Matrix.mul_zero, Matrix.zero_mul]
  have hA : (V * X * Vᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose V hX
  have h1 : V * X * Vᴴ * V = V * X := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have h2 : V * X * Vᴴ * (1 - V * Vᴴ) = (1 - V * Vᴴ) * (0 : Matrix n n 𝕜) := by
    rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1, sub_self]
  have hc1 := hA.cfc_mul_eq_mul_cfc hX h1 f
  have hc2 := hA.cfc_mul_eq_mul_cfc isHermitian_zero h2 f
  rw [cfc_apply_zero, hf, map_zero, Matrix.mul_zero] at hc2
  calc cfc f (V * X * Vᴴ)
        = cfc f (V * X * Vᴴ) * (V * Vᴴ) + cfc f (V * X * Vᴴ) * (1 - V * Vᴴ) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = V * cfc f X * Vᴴ := by rw [hc2, add_zero, ← Matrix.mul_assoc, hc1]

/-- **The functional calculus of a real diagonal matrix** is the diagonal matrix of the values:
`cfc f (diagonal d) = diagonal (f ∘ d)`. -/
@[simp]
theorem cfc_diagonal_ofReal (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (diagonal fun i ↦ (d i : 𝕜)) = diagonal fun i ↦ (f (d i) : 𝕜) := by
  have hD := isHermitian_diagonal_ofReal (𝕜 := 𝕜) d
  ext i j
  -- The `j`-th matrix unit intertwines `diagonal d` with the scalar `d j`.
  have h : (diagonal fun i ↦ (d i : 𝕜)) * single j j 1 =
      single j j 1 * algebraMap ℝ (Matrix n n 𝕜) (d j) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
    ext a b
    simp only [diagonal_mul, Matrix.smul_apply, single_apply]
    split_ifs with h1 <;> simp_all [RCLike.real_smul_eq_coe_mul]
  have key := hD.cfc_mul_eq_mul_cfc (IsSelfAdjoint.algebraMap _ (.all (d j))).isHermitian h f
  rw [cfc_algebraMap] at key
  have hij := congr_fun₂ key i j
  rw [mul_single_apply_same, mul_one] at hij
  rw [hij]
  by_cases hi : i = j <;> simp [hi, Algebra.algebraMap_eq_smul_one]

/-- For symmetric `C` and positive `ε`, `(C² + ε I)⁻¹ C` is the functional calculus of
`x ↦ x / (x² + ε)` at `C`, including when `C` is singular. -/
theorem inv_sq_add_smul_mul_eq_cfc {C : Matrix n n ℝ} (hC : C.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) :
    (C ^ 2 + ε • 1)⁻¹ * C = cfc (fun x : ℝ ↦ x / (x ^ 2 + ε)) C := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ C) := C.finite_real_spectrum.continuousOn f
  have hden : ∀ x ∈ spectrum ℝ C, x ^ 2 + ε ≠ 0 := fun x _ ↦ by positivity
  have hpoly : cfc (fun x : ℝ ↦ x ^ 2 + ε) C = C ^ 2 + ε • 1 := by
    have hadd : cfc (fun x : ℝ ↦ x ^ 2 + ε) C =
        cfc (fun x : ℝ ↦ x ^ 2) C + cfc (fun _ : ℝ ↦ ε) C :=
      cfc_add C (fun x : ℝ ↦ x ^ 2) (fun _ ↦ ε) (hcont _) (hcont _)
    simpa only [cfc_pow_id C 2 hC.isSelfAdjoint, cfc_const ε C hC.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one] using
      hadd
  calc
    (C ^ 2 + ε • 1)⁻¹ * C =
        Ring.inverse (cfc (fun x : ℝ ↦ x ^ 2 + ε) C) * cfc (fun x : ℝ ↦ x) C := by
      simp only [hpoly, cfc_id' ℝ C hC.isSelfAdjoint, nonsing_inv_eq_ringInverse]
    _ = cfc (fun x : ℝ ↦ (x ^ 2 + ε)⁻¹) C * cfc (fun x : ℝ ↦ x) C := by
      rw [cfc_inv (fun x : ℝ ↦ x ^ 2 + ε) C hden (hcont _) hC.isSelfAdjoint]
    _ = cfc (fun x : ℝ ↦ (x ^ 2 + ε)⁻¹ * x) C :=
      (cfc_mul _ _ _ (hcont _) (hcont _)).symm
    _ = cfc (fun x : ℝ ↦ x / (x ^ 2 + ε)) C :=
      cfc_congr fun x _ ↦ by simp only [div_eq_mul_inv, mul_comm]

/-- The functional calculus `cfc f A` of a Hermitian matrix multiplies an eigenvector of `A`
with eigenvalue `μ` by `f μ`. -/
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  -- Replace `f` by a polynomial `q` agreeing with it on the spectrum of `A` and at `μ`.
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    -- `toLinAlgEquiv` at the standard basis of `EuclideanSpace 𝕜 n` is `toEuclideanLin` by
    -- definition, so `aeval` commutes with `toEuclideanLin` as with any algebra homomorphism.
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  -- Both sides are `aeval μ q` once `f μ` is replaced by `q.eval μ`.
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]

/-- The Euclidean operator of the functional calculus `cfc f A` of a Hermitian matrix is the
functional calculus `LinearMap.IsSymmetric.cfc f` of the symmetric operator `A.toEuclideanLin`. -/
theorem IsHermitian.toEuclideanLin_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    toEuclideanLin (cfc f A) = (isSymmetric_toEuclideanLin_iff.mpr hA).cfc f :=
  (LinearMap.IsSymmetric.eq_cfc_iff _ f).mpr fun _ _ hx ↦
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f hx

/-- **The spectral projector of a Hermitian matrix.** For `Ω ⊆ ℝ`, the Euclidean operator of
`cfc (Ω.indicator 1) A` is the orthogonal projection onto the sum of the eigenspaces of `A` at
eigenvalues in `Ω`. For `Ω = Set.Ici c` this is the fixed-threshold projector `P_[c,∞)(A)`. -/
theorem IsHermitian.toEuclideanLin_cfc_indicator (hA : A.IsHermitian) (Ω : Set ℝ) :
    toEuclideanLin (cfc (Ω.indicator 1) A) =
      (Module.End.pointSpectralSubspace (toEuclideanLin A) Ω).starProjection := by
  rw [hA.toEuclideanLin_cfc, LinearMap.IsSymmetric.coe_starProjection_pointSpectralSubspace]

/-- In the eigenbasis of a Hermitian matrix `A`, `cfc f A` is the diagonal matrix with entries
`f (hA.eigenvalues i)`. -/
theorem IsHermitian.star_eigenvectorUnitary_mul_cfc_mul_eigenvectorUnitary
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    star (hA.eigenvectorUnitary : Matrix n n 𝕜) * cfc f A *
        (hA.eigenvectorUnitary : Matrix n n 𝕜) =
      diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) := by
  let e := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hA.eigenvectorUnitary
  have h1 : star (hA.eigenvectorUnitary : Matrix n n 𝕜) * cfc f A *
      (hA.eigenvectorUnitary : Matrix n n 𝕜) = e.symm (cfc f A) := by
    rw [Unitary.conjStarAlgAut_symm_apply]
  rw [h1, hA.cfc_eq, Matrix.IsHermitian.cfc]
  exact e.symm_apply_apply (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues))

/-- The functional calculus `cfc f A` of a Hermitian matrix multiplies a vector eigenvector of
`A` with real eigenvalue `μ` by `f μ`. -/
theorem IsHermitian.cfc_mulVec_of_mulVec_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {v : n → 𝕜} (hv : A *ᵥ v = (μ : 𝕜) • v) :
    cfc f A *ᵥ v = (f μ : 𝕜) • v := by
  have he : toEuclideanLin A (WithLp.toLp 2 v) = (μ : 𝕜) • WithLp.toLp 2 v := by
    rw [Matrix.toLpLin_apply, hv, WithLp.toLp_smul]
  have hact := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f he
  rw [Matrix.toLpLin_apply] at hact
  have hmul := congrArg WithLp.ofLp hact
  simpa only [WithLp.ofLp_toLp, WithLp.ofLp_smul] using hmul

/-- The trace of `cfc f A` is the sum of the values of `f` at the eigenvalues of `A`, counted with
multiplicity. -/
theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

/-- The trace of `cfc f A` is the sum of the values of `f` at the sorted eigenvalues
`hA.eigenvalues₀`, which are those of the Euclidean operator `A.toEuclideanLin`. -/
theorem IsHermitian.trace_cfc_eq_sum_eigenvalues₀ (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues₀ i) : 𝕜) := by
  rw [hA.trace_cfc]
  exact hA.sum_comp_eigenvalues fun x ↦ (f x : 𝕜)

/-- The rank of `cfc f A` for a Hermitian matrix `A` equals the number of eigenvalues `λ` of
`A`, counted with multiplicity, where `f λ ≠ 0`. -/
theorem IsHermitian.rank_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).rank = (Finset.univ.filter fun i : n ↦ f (hA.eigenvalues i) ≠ 0).card := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hconj : (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *
      star (hA.eigenvectorUnitary : Matrix n n 𝕜) =
      ConjAct.toConjAct (Unitary.toUnits hA.eigenvectorUnitary) •
        diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) := by
    simp [ConjAct.units_smul_def]
  rw [hconj, Matrix.rank_conjAct_smul, Matrix.rank_diagonal, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [Function.comp_def]

/-- The trace norm `‖A‖₁ = Tr |A|` of a Hermitian matrix is the sum of the absolute values of its
eigenvalues. -/
theorem IsHermitian.re_trace_cfc_abs (hA : A.IsHermitian) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) A).trace = ∑ i, |hA.eigenvalues₀ i| := by
  simp only [hA.trace_cfc_eq_sum_eigenvalues₀, map_sum, RCLike.ofReal_re]

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of `cfc f A` is the sum of the squares of the values of `f` at the
eigenvalues of `A`, counted with multiplicity. -/
theorem IsHermitian.frobenius_norm_cfc_sq (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ‖cfc f A‖ ^ 2 = ∑ i, f (hA.eigenvalues i) ^ 2 := by
  have hfin := A.finite_real_spectrum
  rw [← re_trace_conjTranspose_mul_self, ← star_eq_conjTranspose,
    (cfc_predicate f A : IsSelfAdjoint (cfc f A)).star_eq,
    ← _root_.cfc_mul f f A (hfin.continuousOn _) (hfin.continuousOn _), hA.trace_cfc, map_sum]
  simp [sq]

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of `cfc f A` is the sum of `f (re z) ^ 2` over the roots `z` of the
characteristic polynomial of `A`, counted with multiplicity. -/
theorem IsHermitian.frobenius_norm_cfc_sq_eq_sum_roots (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ‖cfc f A‖ ^ 2 = (A.charpoly.roots.map fun z ↦ f (RCLike.re z) ^ 2).sum := by
  rw [hA.frobenius_norm_cfc_sq, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Finset.sum_map_val]
  simp

open scoped Matrix.Norms.Frobenius in
/-- Hermitian matrices with the same characteristic polynomial have functional calculi of the same
Frobenius norm. -/
theorem IsHermitian.frobenius_norm_cfc_eq_of_charpoly_eq {B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) (f : ℝ → ℝ) :
    ‖cfc f A‖ = ‖cfc f B‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hA.frobenius_norm_cfc_sq_eq_sum_roots,
    hB.frobenius_norm_cfc_sq_eq_sum_roots, h]

/-- The entrywise spectral expansion of the functional calculus of a Hermitian matrix: with
`U = hA.eigenvectorUnitary` and `λ = hA.eigenvalues`,
`cfc f A i j = ∑ k, U i k * f (λ k) * conj (U j k)`. -/
theorem IsHermitian.cfc_apply (hA : A.IsHermitian) (f : ℝ → ℝ) (i j : n) :
    cfc f A i j =
      ∑ k, (hA.eigenvectorUnitary : Matrix n n 𝕜) i k * (f (hA.eigenvalues k) : 𝕜) *
        star ((hA.eigenvectorUnitary : Matrix n n 𝕜) j k) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp [mul_diagonal]

/-- **The spectral expansion of the functional calculus** of a Hermitian matrix: with
`U = hA.eigenvectorUnitary` and `λ = hA.eigenvalues`,
`cfc f A = ∑ i, f (λ i) • (U * single i i 1 * star U)`, a combination of the rank-one projections
onto the eigenvectors of `A` (positive semidefinite by
`Matrix.posSemidef_mul_single_one_mul_conjTranspose`). -/
theorem IsHermitian.cfc_eq_sum_smul_mul_single_mul_star (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = ∑ i, f (hA.eigenvalues i) • ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
      single i i 1 * star (hA.eigenvectorUnitary : Matrix n n 𝕜)) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← sum_single_eq_diagonal,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_single]
  simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]

omit [Fintype n] [DecidableEq n] in
open scoped ComplexOrder in
/-- For every rectangular matrix `U`, the matrix `U * single i i 1 * Uᴴ` is positive
semidefinite. For the eigenvector unitary of a Hermitian matrix these are its rank-one
eigenprojections. -/
theorem posSemidef_mul_single_one_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix n m 𝕜) (i : m) : (U * single i i (1 : 𝕜) * Uᴴ).PosSemidef := by
  rw [← diagonal_single]
  exact (PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)).mul_mul_conjTranspose_same U

/-- The entries of `U⋆ V`, for the eigenvector unitaries `U` of `A` and `V` of `B`, are the inner
products of the eigenvectors of `A` with those of `B`. -/
theorem IsHermitian.star_eigenvectorUnitary_mul_eigenvectorUnitary_apply {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : n) :
    (star (hA.eigenvectorUnitary : Matrix n n 𝕜) * hB.eigenvectorUnitary) i j =
      ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 := by
  simp [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- The trace of `f(A) K g(B) Kᴴ` is a sum of products of eigenvalue functions weighted by
the squared norms of the entries of the rectangular matrix `K` in the two eigenbases. -/
theorem IsHermitian.trace_cfc_mul_mul_cfc_mul_conjTranspose {m : Type*}
    [Fintype m] [DecidableEq m] {B : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (K : Matrix n m 𝕜) (f g : ℝ → ℝ) :
    (cfc f A * K * cfc g B * Kᴴ).trace =
      ∑ i, ∑ j, ((f (hA.eigenvalues i) * g (hB.eigenvalues j) *
        ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) * K *
          (hB.eigenvectorUnitary : Matrix m m 𝕜)) i j‖ ^ 2 : ℝ) : 𝕜) := by
  -- Adapt the proof of Matrix.IsHermitian.trace_cfc_mul_cfc at TauCeti commit
  -- 59c6e4584d9d4582b7963d3556b436844110024f to the change of basis Uᴴ K V.
  let U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  let V : Matrix m m 𝕜 := ↑hB.eigenvectorUnitary
  let W := star U * K * V
  have key : (cfc f A * K * cfc g B * Kᴴ).trace =
      (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) * W *
        diagonal (RCLike.ofReal ∘ g ∘ hB.eigenvalues) * Wᴴ).trace := by
    rw [hA.cfc_eq, hB.cfc_eq, IsHermitian.cfc, IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
    simp only [W, U, V, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [trace_mul_comm (hA.eigenvectorUnitary : Matrix n n 𝕜)]
    simp only [Matrix.mul_assoc]
  rw [key, trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_diagonal, diagonal_mul, conjTranspose_apply, Function.comp_apply, RCLike.star_def]
  push_cast
  rw [← RCLike.mul_conj]
  dsimp only [W, U, V]
  ring

/-- The real part of the spectral expansion of `Tr (f(A) K g(B) Kᴴ)`. -/
theorem IsHermitian.re_trace_cfc_mul_mul_cfc_mul_conjTranspose {m : Type*}
    [Fintype m] [DecidableEq m] {B : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (K : Matrix n m 𝕜) (f g : ℝ → ℝ) :
    RCLike.re (cfc f A * K * cfc g B * Kᴴ).trace =
      ∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) *
        ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) * K *
          (hB.eigenvectorUnitary : Matrix m m 𝕜)) i j‖ ^ 2 := by
  simp only [hA.trace_cfc_mul_mul_cfc_mul_conjTranspose hB, map_sum, RCLike.ofReal_re]

/-- **The trace of a product of two functional calculi.** For Hermitian `A` and `B` with
eigenvalues `aᵢ`, `bⱼ` and orthonormal eigenvectors `uᵢ`, `vⱼ`,
`Tr (f(A) g(B)) = ∑ᵢ ∑ⱼ f(aᵢ) g(bⱼ) ‖⟪uᵢ, vⱼ⟫‖²`. The weights `‖⟪uᵢ, vⱼ⟫‖²` form a doubly
stochastic matrix (`OrthonormalBasis.sum_sq_norm_inner_right` and
`OrthonormalBasis.sum_sq_norm_inner_left`); this identity reduces trace inequalities for pairs of
noncommuting Hermitian matrices to scalar inequalities between their eigenvalues. -/
theorem IsHermitian.trace_cfc_mul_cfc {B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace = ∑ i, ∑ j, ((f (hA.eigenvalues i) * g (hB.eigenvalues j) *
      ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  simpa only [conjTranspose_one, Matrix.mul_one,
    hA.star_eigenvectorUnitary_mul_eigenvectorUnitary_apply hB] using
    hA.trace_cfc_mul_mul_cfc_mul_conjTranspose hB 1 f g

/-- The real part of the trace formula `Matrix.IsHermitian.trace_cfc_mul_cfc`:
`re Tr (f(A) g(B)) = ∑ᵢ ∑ⱼ f(aᵢ) g(bⱼ) ‖⟪uᵢ, vⱼ⟫‖²`, as an identity of real numbers. -/
theorem IsHermitian.re_trace_cfc_mul_cfc {B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    RCLike.re (cfc f A * cfc g B).trace = ∑ i, ∑ j, f (hA.eigenvalues i) *
      g (hB.eigenvalues j) * ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  simp only [hA.trace_cfc_mul_cfc hB, map_sum, RCLike.ofReal_re]


/-- **Spectral decomposition of the functional calculus.** The spectral projections
`cfc ({c}.indicator 1) A` of a Hermitian matrix `A`, weighted by the values `f c` at the
eigenvalues `c`, sum to `cfc f A`. -/
theorem IsHermitian.sum_smul_cfc_indicator_eq_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ c ∈ Finset.univ.image hA.eigenvalues, f c • cfc (Set.indicator {c} (1 : ℝ → ℝ)) A =
      cfc f A := by
  have hspec := hA.spectrum_real_eq_range_eigenvalues
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) :=
    (hspec ▸ Set.finite_range hA.eigenvalues).continuousOn g
  calc ∑ c ∈ Finset.univ.image hA.eigenvalues, f c • cfc (Set.indicator {c} (1 : ℝ → ℝ)) A
      = cfc (∑ c ∈ Finset.univ.image hA.eigenvalues,
          fun x ↦ f c * Set.indicator {c} (1 : ℝ → ℝ) x) A := by
        rw [cfc_sum _ _ _ fun c _ ↦ hc _]
        exact Finset.sum_congr rfl fun c _ ↦ (cfc_const_mul (f c) _ A (hc _)).symm
    _ = cfc f A := cfc_congr fun x hx ↦ by
        obtain ⟨i, rfl⟩ := hspec ▸ hx
        simp [Set.indicator_apply]

/-- **Spectral decomposition.** The spectral projections `cfc ({c}.indicator 1) A` of a Hermitian
matrix `A`, weighted by the eigenvalues `c`, sum to `A`. -/
theorem IsHermitian.sum_smul_cfc_indicator (hA : A.IsHermitian) :
    ∑ c ∈ Finset.univ.image hA.eigenvalues, c • cfc (Set.indicator {c} (1 : ℝ → ℝ)) A = A :=
  (hA.sum_smul_cfc_indicator_eq_cfc fun x ↦ x).trans (cfc_id' ℝ A hA.isSelfAdjoint)

end Matrix

namespace TauCeti

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open Matrix
open scoped InnerProductSpace

/-- **The generalized Klein inequality.** If `∑ i ∈ s, fᵢ(a) gᵢ(h) ≥ 0` for all
`a ∈ spectrum ℝ A` and `h ∈ spectrum ℝ B`, then `Tr (∑ i ∈ s, fᵢ(A) gᵢ(B)) ≥ 0`.
If `A` or `B` is not Hermitian, the functional calculus of it is `0` by convention and the
trace is `0`.

See J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Proposition 8.3.4
(p. 182). -/
theorem re_trace_sum_cfc_mul_cfc_nonneg {κ : Type*} {s : Finset κ} {f g : κ → ℝ → ℝ}
    {A B : Matrix n n 𝕜}
    (hfg : ∀ a ∈ spectrum ℝ A, ∀ h ∈ spectrum ℝ B, 0 ≤ ∑ i ∈ s, f i a * g i h) :
    0 ≤ RCLike.re (∑ i ∈ s, cfc (f i) A * cfc (g i) B).trace := by
  by_cases hA : A.IsHermitian
  swap
  · simp [cfc_apply_of_not_predicate A (mt isHermitian_iff_isSelfAdjoint.2 hA)]
  by_cases hB : B.IsHermitian
  swap
  · simp [cfc_apply_of_not_predicate B (mt isHermitian_iff_isSelfAdjoint.2 hB)]
  simp only [trace_sum, map_sum, hA.re_trace_cfc_mul_cfc hB]
  rw [← Finset.sum_comm_cycle]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_nonneg (hfg _ (hA.eigenvalues_mem_spectrum_real j) _
    (hB.eigenvalues_mem_spectrum_real k)) (by positivity)

/-- **Continuity of the Hermitian functional calculus.** For a continuous `f : ℝ → ℝ`, the map
`A ↦ cfc f A` is continuous on the Hermitian matrices. -/
theorem continuousOn_matrix_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (cfc f : Matrix n n 𝕜 → Matrix n n 𝕜) {A | A.IsHermitian} := by
  -- Mathlib's continuity of `cfc` in its operator variable needs the isometric calculus, which
  -- matrices carry for the scoped `ℓ²` operator norm; that norm induces the entrywise topology.
  -- The lemma is stated over `ℝ`, so it also needs `Matrix n n 𝕜` as a normed `ℝ`-algebra; we
  -- extend the existing `ℝ`-algebra structure rather than restricting scalars, to avoid a diamond.
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  exact ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) (t := {A : Matrix n n 𝕜 | A.IsHermitian})
    f univ_mem continuousOn_id (fun _ hA ↦ Matrix.IsHermitian.isSelfAdjoint hA) hf.continuousOn

/-- If `F k → f` pointwise along a filter `l`, then `cfc (F k) A → cfc f A` for every square
matrix `A`. No continuity is needed, because the spectrum of a matrix is finite. -/
theorem tendsto_matrix_cfc_fun {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hFf : ∀ t, Tendsto (fun k ↦ F k t) l (𝓝 (f t))) (A : Matrix n n 𝕜) :
    Tendsto (fun k ↦ cfc (F k) A) l (𝓝 (cfc f A)) :=
  tendsto_cfc_fun_of_finite_spectrum Matrix.finite_real_spectrum fun t _ ↦ hFf t

/-- If `f` is continuous at every nonzero real eigenvalue of a square matrix `A`, then
`cfc f (c • A) → cfc f A` as `c → 1`. No continuity at `0` is needed, since scaling fixes the
eigenvalue `0`. (For a non-Hermitian `A` both sides are the junk value `0` near `c = 1`.) -/
theorem tendsto_matrix_cfc_smul_nhds_one {f : ℝ → ℝ} {A : Matrix n n 𝕜}
    (hf : ∀ t ∈ spectrum ℝ A, t ≠ 0 → ContinuousAt f t) :
    Tendsto (fun c : ℝ ↦ cfc f (c • A)) (𝓝 1) (𝓝 (cfc f A)) :=
  tendsto_cfc_smul_nhds_one_of_finite_spectrum A.finite_real_spectrum hf

/-- **Measurability of the Hermitian functional calculus.** For a continuous `f : ℝ → ℝ`, the
map `A ↦ cfc f A` is Borel measurable on `Matrix n n 𝕜`. It is continuous on the closed set of
Hermitian matrices and zero elsewhere. -/
theorem measurable_matrix_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (cfc f : Matrix n n 𝕜 → Matrix n n 𝕜) := by
  classical
  have h : cfc f = {A : Matrix n n 𝕜 | A.IsHermitian}.piecewise (cfc f) 0 := by
    ext1 A
    by_cases hA : A.IsHermitian
    · simp [hA]
    · have hA' : ¬IsSelfAdjoint A := by rwa [← Matrix.isHermitian_iff_isSelfAdjoint]
      simp [hA, cfc_apply_of_not_predicate A hA']
  rw [h]
  exact (continuousOn_matrix_cfc hf).measurable_piecewise continuousOn_const
    (isClosed_eq (by fun_prop) continuous_id).measurableSet

/-- If `f : ℝ → ℝ` is a pointwise limit of continuous functions, then `A ↦ cfc f A` is Borel
measurable on `Matrix n n 𝕜`, although it need not be continuous on the Hermitian matrices. -/
theorem measurable_matrix_cfc_of_tendsto {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ k, Continuous (F k)) (hFf : ∀ t, Tendsto (fun k ↦ F k t) atTop (𝓝 (f t))) :
    Measurable (cfc f : Matrix n n 𝕜 → Matrix n n 𝕜) :=
  measurable_of_tendsto_metrizable (fun k ↦ measurable_matrix_cfc (hF k))
    (tendsto_pi_nhds.2 (tendsto_matrix_cfc_fun hFf))

/-- **Measurability of spectral projectors.** For a closed set `Ω ⊆ ℝ`, the spectral projector
`A ↦ cfc (Ω.indicator 1) A` is Borel measurable on `Matrix n n 𝕜`. For `Ω = Set.Ici c` this is
the fixed-threshold projector `P_[c,∞)(A)`. -/
theorem measurable_matrix_cfc_indicator {Ω : Set ℝ} (hΩ : IsClosed Ω) :
    Measurable (cfc (Ω.indicator 1) : Matrix n n 𝕜 → Matrix n n 𝕜) := by
  -- The thickened indicators of `Ω` are continuous and tend pointwise to its indicator.
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun _ ↦ Nat.one_div_pos_of_nat
  refine measurable_matrix_cfc_of_tendsto (F := fun k t ↦ thickenedIndicator (hδ k) Ω t)
    (fun k ↦ NNReal.continuous_coe.comp (thickenedIndicator (hδ k) Ω).continuous) fun t ↦ ?_
  have h := (NNReal.continuous_coe.tendsto _).comp <| tendsto_pi_nhds.1
    (thickenedIndicator_tendsto_indicator_closure hδ tendsto_one_div_add_atTop_nhds_zero_nat Ω) t
  rw [hΩ.closure_eq] at h
  have h1 : Ω.indicator 1 t = ((Ω.indicator (fun _ ↦ (1 : NNReal)) t : NNReal) : ℝ) := by
    by_cases ht : t ∈ Ω <;> simp [ht]
  rw [h1]
  exact h

end TauCeti
