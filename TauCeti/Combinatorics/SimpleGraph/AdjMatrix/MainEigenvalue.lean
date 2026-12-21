/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Constant
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Automorphism
import TauCeti.Order.RelIso.Basic

/-!
# Main eigenvalues, main angles and walk counts

Let `G` be a finite simple graph on `n` vertices with real adjacency matrix `A`, acting on
Euclidean space `EuclideanSpace ℝ V`, and let `𝟙` be the all-ones vector. For a real `θ` let
`P_θ` be the orthogonal projection onto the `θ`-eigenspace of `A`. An eigenvalue `θ` is *main*
when its eigenspace is not orthogonal to `𝟙`, that is when `P_θ 𝟙 ≠ 0`, and its *main angle* is
`β_θ = ‖P_θ 𝟙‖ / √n`. The main eigenvalues and angles determine the numbers `N_h = 𝟙ᵀ Aʰ 𝟙` of
walks of length `h`: `N_h = n ∑_θ β_θ² θʰ`, the sum over the distinct eigenvalues. On a
nonempty vertex type, a graph is regular exactly when `𝟙` is an eigenvector, which happens exactly
when there is a single main eigenvalue. Since every automorphism commutes with each `P_θ` and
fixes `𝟙`, the vectors `P_θ 𝟙` are constant on the orbits of the automorphism group, and being
pairwise orthogonal they bound the number of main eigenvalues by the number of orbits.

The general facts about the eigenspace projections of a Hermitian matrix used here are in
`TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection`; the action of automorphisms on
eigenvectors is `SimpleGraph.adjMatrix_mulVec_comp_symm`.

## Main definitions

* `SimpleGraph.onesVec`: the all-ones vector `𝟙` of Euclidean space.
* `SimpleGraph.adjEigenspace`: the `θ`-eigenspace of the real adjacency matrix.
* `SimpleGraph.adjEigenspaceProjection`: the matrix `∑ vᵢ vᵢᵀ` over the vectors of Mathlib's
  orthonormal eigenvector basis with eigenvalue `θ`.
* `SimpleGraph.IsMainEigenvalue`: the eigenspace of `θ` is not orthogonal to `𝟙`.
* `SimpleGraph.mainAngle`: the main angle `β_θ = ‖P_θ 𝟙‖ / √n`.
* `SimpleGraph.walkCount`: the number `N_h` of walks of length `h`.

## Main results

* `SimpleGraph.toEuclideanLin_adjEigenspaceProjection`: `adjEigenspaceProjection θ` is the
  matrix of `P_θ`.
* `SimpleGraph.adjMatrix_mul_adjEigenspaceProjection`: `A P_θ = θ P_θ`.
* `SimpleGraph.adjMatrix_pow_eq_sum_adjEigenspaceProjection`: `Aʰ = ∑_θ θʰ P_θ`.
* `SimpleGraph.smul_one_sub_adjMatrix_mul_sum`: `(t I - A) ∑_θ (t - θ)⁻¹ P_θ = I`.
* `SimpleGraph.inv_smul_one_sub_adjMatrix`: `(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`.
* `SimpleGraph.walkCount_eq_sum_mainAngle`: `N_h = n ∑_θ β_θ² θʰ`.
* `SimpleGraph.sum_mainAngle_sq`: on a nonempty vertex type, `∑_θ β_θ² = 1`.
* `SimpleGraph.card_filter_isMainEigenvalue_eq_one_iff`: on a nonempty vertex type, `G` is
  regular exactly when it has exactly one main eigenvalue.
* `SimpleGraph.card_filter_isMainEigenvalue_le_natCard_quot`: the number of main eigenvalues is
  at most the number of orbits of the automorphism group.
* `SimpleGraph.card_mainEigenvalue`: the last two results together.

## Provenance

Google DeepMind's `formal-papers` has earlier Lean formalizations of several of these results, in
a different setup: `PaperLib/Combinatorics/SpectralGraph/SpectralProjection.lean` defines
`SimpleGraph.spectralProj` as the matrix of the orthogonal projection onto an eigenspace and proves
`sum_spectralProj_eq_one` and `sum_pow_smul_spectralProj_eq_adjMatrix_pow`;
`MainEigenvalue.lean` defines `SimpleGraph.IsMainEigenvalue` through an eigenvector with nonzero
coordinate sum and proves `ncard_mainEigenvalues_eq_one_iff` (regular exactly when there is one
main eigenvalue); `GeneralizedCospectral.lean` has `adjWalkCount`, `mainAngleWeight` (the number
`n β_θ²`) and the walk-count formula `adjWalkCount_cast_eq_sum_mainAngleWeight`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press (2010),
  Theorem 1.3.5 (p. 15) and Corollaries 3.9.10 and 3.9.12 (pp. 86–87).
-/

public section

open Finset Matrix Module

namespace SimpleGraph

/-! ### The all-ones vector -/

/-- The all-ones vector `𝟙` of Euclidean space. -/
noncomputable def onesVec {V : Type*} : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ ↦ 1

/-- The defining formula of `SimpleGraph.onesVec`. -/
theorem onesVec_def {V : Type*} : (onesVec : EuclideanSpace ℝ V) = WithLp.toLp 2 fun _ ↦ 1 := (rfl)

/-- Every coordinate of the all-ones vector is `1`. -/
@[simp]
theorem onesVec_apply {V : Type*} (x : V) : (onesVec : EuclideanSpace ℝ V) x = 1 := (rfl)

/-- The underlying function of the all-ones vector is the constant function `1`. -/
@[simp]
theorem ofLp_onesVec {V : Type*} : (onesVec : EuclideanSpace ℝ V).ofLp = 1 := (rfl)

variable {V : Type*} [Fintype V]

/-- The inner product of the all-ones vector with a vector is the sum of its coordinates. -/
@[simp]
theorem inner_onesVec_left (v : EuclideanSpace ℝ V) : inner ℝ onesVec v = ∑ x, v x := by
  rw [onesVec_def, EuclideanSpace.inner_const_one_left]

/-- The inner product of a vector with the all-ones vector is the sum of its coordinates. -/
@[simp]
theorem inner_onesVec_right (v : EuclideanSpace ℝ V) : inner ℝ v onesVec = ∑ x, v x := by
  rw [real_inner_comm, inner_onesVec_left]

/-- The squared norm of the all-ones vector is the number of coordinates. -/
@[simp]
theorem norm_onesVec_sq : ‖(onesVec : EuclideanSpace ℝ V)‖ ^ 2 = Fintype.card V := by
  rw [← real_inner_self_eq_norm_sq, inner_onesVec_right]
  simp

/-- Reindexing the coordinates along a bijection fixes the all-ones vector. -/
@[simp]
theorem piLpCongrLeft_onesVec {W : Type*} [Fintype W] (e : V ≃ W) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e onesVec = onesVec :=
  WithLp.ofLp_injective 2 <| by
    rw [LinearIsometryEquiv.ofLp_piLpCongrLeft, ofLp_onesVec, ofLp_onesVec, Pi.one_comp]

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Eigenspaces and their orthogonal projections -/

/-- The eigenspace of the real adjacency matrix for `θ`, in Euclidean space. -/
noncomputable def adjEigenspace (θ : ℝ) : Submodule ℝ (EuclideanSpace ℝ V) :=
  Module.End.eigenspace (toEuclideanLin (G.adjMatrix ℝ)) θ

/-- The defining formula of `SimpleGraph.adjEigenspace`. -/
theorem adjEigenspace_def (θ : ℝ) :
    G.adjEigenspace θ = Module.End.eigenspace (toEuclideanLin (G.adjMatrix ℝ)) θ := (rfl)

variable {G} in
/-- A vector lies in `G.adjEigenspace θ` exactly when the adjacency matrix multiplies it by
`θ`. -/
@[simp]
theorem mem_adjEigenspace_iff {θ : ℝ} {v : EuclideanSpace ℝ V} :
    v ∈ G.adjEigenspace θ ↔ G.adjMatrix ℝ *ᵥ v.ofLp = θ • v.ofLp := by
  rw [adjEigenspace_def, Module.End.mem_eigenspace_iff, toLpLin_apply,
    ← (WithLp.toLp_injective 2).eq_iff (b := θ • v.ofLp), WithLp.toLp_smul, WithLp.toLp_ofLp]

variable {G} in
/-- Eigenspaces of the adjacency matrix for distinct eigenvalues are orthogonal. -/
theorem isOrtho_adjEigenspace {θ θ' : ℝ} (h : θ ≠ θ') :
    G.adjEigenspace θ ⟂ G.adjEigenspace θ' :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ hv _ hw ↦
    (isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_adjMatrix ℝ)).orthogonalFamily_eigenspaces
      h ⟨_, hv⟩ ⟨_, hw⟩

/-- `θ` belongs to the adjacency spectrum exactly when its eigenspace is nonzero. -/
theorem adjEigenspace_ne_bot_iff {θ : ℝ} : G.adjEigenspace θ ≠ ⊥ ↔ θ ∈ G.adjSpectrum := by
  rw [mem_adjSpectrum_iff, ← spectrum_toLpLin 2, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff, adjEigenspace_def]

/-- Every eigenvalue of the real adjacency matrix, in Mathlib's enumeration indexed by the
vertices, lies in the adjacency spectrum. -/
theorem eigenvalues_mem_adjSpectrum (x : V) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues x ∈ G.adjSpectrum :=
  G.mem_adjSpectrum_iff.mpr ((G.isHermitian_adjMatrix ℝ).eigenvalues_mem_spectrum_real x)

/-- **Resolution of the identity.** A vector is the sum of its orthogonal projections onto the
eigenspaces of the adjacency matrix, over the distinct eigenvalues. -/
theorem sum_starProjection_adjEigenspace_apply (v : EuclideanSpace ℝ V) :
    ∑ θ ∈ G.adjSpectrum.toFinset, (G.adjEigenspace θ).starProjection v = v :=
  (G.isHermitian_adjMatrix ℝ).sum_starProjection_eigenspace_toEuclideanLin_apply
    (fun x ↦ Multiset.mem_toFinset.mpr (G.eigenvalues_mem_adjSpectrum x)) v

/-- **Spectral decomposition of the powers of the adjacency matrix.** `Aʰ v = ∑ θʰ • P_θ v`, the
sum over the distinct eigenvalues `θ`, where `P_θ` is the orthogonal projection onto the
`θ`-eigenspace. -/
theorem toEuclideanLin_adjMatrix_pow_apply_eq_sum (h : ℕ) (v : EuclideanSpace ℝ V) :
    toEuclideanLin (G.adjMatrix ℝ ^ h) v =
      ∑ θ ∈ G.adjSpectrum.toFinset, θ ^ h • (G.adjEigenspace θ).starProjection v :=
  (G.isHermitian_adjMatrix ℝ).toEuclideanLin_pow_apply_eq_sum
    (fun x ↦ Multiset.mem_toFinset.mpr (G.eigenvalues_mem_adjSpectrum x)) h v

/-- The matrix `∑ vᵢ vᵢᵀ`, over the vectors `vᵢ` of Mathlib's orthonormal eigenvector basis of
the real adjacency matrix whose eigenvalue is `θ` (the zero matrix when `θ` is not an
eigenvalue). By `SimpleGraph.toEuclideanLin_adjEigenspaceProjection` it is the matrix of the
orthogonal projection `P_θ` onto the `θ`-eigenspace. -/
noncomputable def adjEigenspaceProjection (θ : ℝ) : Matrix V V ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenspaceProjection θ

/-- The graph projection is the spectral projection of the real adjacency matrix. -/
theorem adjEigenspaceProjection_def (θ : ℝ) :
    G.adjEigenspaceProjection θ = (G.isHermitian_adjMatrix ℝ).eigenspaceProjection θ := (rfl)

/-- The entries of `SimpleGraph.adjEigenspaceProjection`. -/
theorem adjEigenspaceProjection_apply (θ : ℝ) (x y : V) :
    G.adjEigenspaceProjection θ x y =
      ∑ i with (G.isHermitian_adjMatrix ℝ).eigenvalues i = θ,
        (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i x *
          (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i y := by
  simp [adjEigenspaceProjection, IsHermitian.eigenspaceProjection_def, Matrix.sum_apply,
    vecMulVec_apply]

/-- **The eigenspace projection.** `adjEigenspaceProjection θ` is the matrix of the orthogonal
projection onto `adjEigenspace θ`, a map that involves no choice of eigenvector basis. -/
theorem toEuclideanLin_adjEigenspaceProjection (θ : ℝ) :
    toEuclideanLin (G.adjEigenspaceProjection θ) =
      ((G.adjEigenspace θ).starProjection : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
  rw [adjEigenspaceProjection, IsHermitian.eigenspaceProjection_def, adjEigenspace_def]
  simpa only [star_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    (G.isHermitian_adjMatrix ℝ).toEuclideanLin_sum_vecMulVec_eigenvectorBasis θ

/-- The matrix `adjEigenspaceProjection θ` is zero when `θ` is not an adjacency eigenvalue. -/
theorem adjEigenspaceProjection_eq_zero_of_notMem_adjSpectrum {θ : ℝ} (hθ : θ ∉ G.adjSpectrum) :
    G.adjEigenspaceProjection θ = 0 := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  rw [toEuclideanLin_adjEigenspaceProjection, ContinuousLinearMap.coe_coe, map_zero,
    LinearMap.zero_apply]
  exact (Submodule.eq_bot_iff _).mp (not_not.mp (mt G.adjEigenspace_ne_bot_iff.mp hθ)) _
    ((G.adjEigenspace θ).starProjection_apply_mem v)

/-- The matrices `adjEigenspaceProjection θ`, over the distinct eigenvalues `θ`, sum to the
identity matrix. -/
theorem sum_adjEigenspaceProjection :
    ∑ θ ∈ G.adjSpectrum.toFinset, G.adjEigenspaceProjection θ = 1 := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  simp_rw [map_sum, LinearMap.sum_apply, toEuclideanLin_adjEigenspaceProjection,
    ContinuousLinearMap.coe_coe, sum_starProjection_adjEigenspace_apply, toLpLin_one,
    LinearMap.id_apply]

/-- **Spectral decomposition of the powers of the adjacency matrix.** `Aʰ = ∑ θʰ • P_θ`, the sum
over the distinct eigenvalues `θ`, where `P_θ = adjEigenspaceProjection θ`. -/
theorem adjMatrix_pow_eq_sum_adjEigenspaceProjection (h : ℕ) :
    G.adjMatrix ℝ ^ h = ∑ θ ∈ G.adjSpectrum.toFinset, θ ^ h • G.adjEigenspaceProjection θ := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  simp_rw [toEuclideanLin_adjMatrix_pow_apply_eq_sum, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, toEuclideanLin_adjEigenspaceProjection, ContinuousLinearMap.coe_coe]

/-- The adjacency matrix acts on the range of `P_θ = adjEigenspaceProjection θ` as
multiplication by `θ`: `A P_θ = θ P_θ`. Both sides are `0` when `θ` is not an eigenvalue. -/
@[simp]
theorem adjMatrix_mul_adjEigenspaceProjection (θ : ℝ) :
    G.adjMatrix ℝ * G.adjEigenspaceProjection θ = θ • G.adjEigenspaceProjection θ := by
  simpa only [adjEigenspaceProjection, RCLike.ofReal_real_eq_id, id_eq] using
    (G.isHermitian_adjMatrix ℝ).mul_eigenspaceProjection θ

/-- The distinct adjacency eigenvalues are the image of the eigenvalue enumeration. -/
theorem adjSpectrum_toFinset_eq_image_eigenvalues :
    G.adjSpectrum.toFinset = univ.image (G.isHermitian_adjMatrix ℝ).eigenvalues := by
  ext θ
  simp [mem_adjSpectrum_iff, (G.isHermitian_adjMatrix ℝ).spectrum_real_eq_range_eigenvalues,
    Set.mem_range]

/-- For a real `t` that is not an adjacency eigenvalue, `∑_θ (t - θ)⁻¹ P_θ`, the sum over the
distinct eigenvalues, is a right inverse of `t I - A`. -/
theorem smul_one_sub_adjMatrix_mul_sum {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    (t • 1 - G.adjMatrix ℝ) *
      ∑ θ ∈ G.adjSpectrum.toFinset, (t - θ)⁻¹ • G.adjEigenspaceProjection θ = 1 := by
  simpa only [adjSpectrum_toFinset_eq_image_eigenvalues, adjEigenspaceProjection_def,
    RCLike.ofReal_real_eq_id, id_eq] using
    (G.isHermitian_adjMatrix ℝ).smul_one_sub_mul_sum_eigenspaceProjection
      (mt G.mem_adjSpectrum_iff.mpr ht)

/-- **The resolvent of the adjacency matrix.** For a real `t` that is not an eigenvalue,
`(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`, the sum over the distinct eigenvalues. -/
theorem inv_smul_one_sub_adjMatrix {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    (t • 1 - G.adjMatrix ℝ)⁻¹ =
      ∑ θ ∈ G.adjSpectrum.toFinset, (t - θ)⁻¹ • G.adjEigenspaceProjection θ :=
  inv_eq_right_inv (G.smul_one_sub_adjMatrix_mul_sum ht)

/-! ### Main eigenvalues and main angles -/

/-- `θ` is a **main eigenvalue** of `G` when its eigenspace is not orthogonal to the all-ones
vector `𝟙`. -/
def IsMainEigenvalue (θ : ℝ) : Prop :=
  ∃ v ∈ G.adjEigenspace θ, inner ℝ v onesVec ≠ (0 : ℝ)

/-- The **main angle** `β_θ = ‖P_θ 𝟙‖ / √n` of `θ`, where `P_θ` is the orthogonal projection onto
the `θ`-eigenspace and `n` is the number of vertices. Since `‖𝟙‖ = √n`, for `n > 0` this is the
cosine of the angle between the all-ones vector `𝟙` and the `θ`-eigenspace; for `n = 0` it is
`0`. -/
noncomputable def mainAngle (θ : ℝ) : ℝ :=
  ‖(G.adjEigenspace θ).starProjection onesVec‖ / √(Fintype.card V)

variable {G} {θ : ℝ}

/-- The defining property of `SimpleGraph.IsMainEigenvalue`. -/
theorem isMainEigenvalue_iff :
    G.IsMainEigenvalue θ ↔ ∃ v ∈ G.adjEigenspace θ, inner ℝ v onesVec ≠ (0 : ℝ) := (Iff.rfl)

/-- `θ` is a main eigenvalue exactly when the adjacency matrix has an eigenvector for `θ` whose
coordinates do not sum to zero. -/
theorem isMainEigenvalue_iff_exists_sum_ne_zero :
    G.IsMainEigenvalue θ ↔ ∃ f : V → ℝ, G.adjMatrix ℝ *ᵥ f = θ • f ∧ ∑ x, f x ≠ 0 := by
  rw [isMainEigenvalue_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v.ofLp, mem_adjEigenspace_iff.mp hv, by simpa using h⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨WithLp.toLp 2 f, mem_adjEigenspace_iff.mpr hf, by simpa using h⟩

/-- `θ` is a main eigenvalue exactly when the orthogonal projection of the all-ones vector onto
the `θ`-eigenspace is nonzero. -/
theorem isMainEigenvalue_iff_starProjection_ne_zero :
    G.IsMainEigenvalue θ ↔ (G.adjEigenspace θ).starProjection onesVec ≠ 0 := by
  rw [Ne, Submodule.starProjection_apply_eq_zero_iff, isMainEigenvalue_iff,
    Submodule.mem_orthogonal]
  push Not
  rfl

/-- A main eigenvalue belongs to the adjacency spectrum. -/
theorem IsMainEigenvalue.mem_adjSpectrum (h : G.IsMainEigenvalue θ) : θ ∈ G.adjSpectrum := by
  obtain ⟨v, hv, hne⟩ := isMainEigenvalue_iff.mp h
  refine G.adjEigenspace_ne_bot_iff.mp fun hbot ↦ hne ?_
  rw [hbot, Submodule.mem_bot] at hv
  rw [hv, inner_zero_left]

variable (G) in
/-- The defining formula of `SimpleGraph.mainAngle`. -/
theorem mainAngle_def (θ : ℝ) :
    G.mainAngle θ = ‖(G.adjEigenspace θ).starProjection onesVec‖ / √(Fintype.card V) := (rfl)

variable (G) in
/-- Main angles are nonnegative. -/
theorem mainAngle_nonneg (θ : ℝ) : 0 ≤ G.mainAngle θ := by
  rw [mainAngle_def]
  positivity

/-- On an empty vertex type the projection of the all-ones vector onto an eigenspace vanishes. -/
theorem starProjection_adjEigenspace_onesVec_of_isEmpty [IsEmpty V] :
    (G.adjEigenspace θ).starProjection onesVec = 0 :=
  Subsingleton.elim _ _

variable (G) in
/-- The squared norm of the projection of the all-ones vector onto the `θ`-eigenspace is
`n β_θ²`. -/
theorem card_mul_mainAngle_sq (θ : ℝ) :
    Fintype.card V * G.mainAngle θ ^ 2 = ‖(G.adjEigenspace θ).starProjection onesVec‖ ^ 2 := by
  rw [mainAngle_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [starProjection_adjEigenspace_onesVec_of_isEmpty]
  · field_simp

/-- The main angle of `θ` vanishes exactly when `θ` is not a main eigenvalue. -/
theorem mainAngle_eq_zero_iff : G.mainAngle θ = 0 ↔ ¬ G.IsMainEigenvalue θ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [mainAngle_def, isMainEigenvalue_iff_starProjection_ne_zero,
      starProjection_adjEigenspace_onesVec_of_isEmpty]
  · rw [mainAngle_def, div_eq_zero_iff,
      or_iff_left (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne', norm_eq_zero,
      isMainEigenvalue_iff_starProjection_ne_zero, not_not]

/-- The main angle of `θ` is positive exactly when `θ` is a main eigenvalue. -/
theorem mainAngle_pos_iff : 0 < G.mainAngle θ ↔ G.IsMainEigenvalue θ := by
  rw [(G.mainAngle_nonneg θ).lt_iff_ne', Ne, mainAngle_eq_zero_iff, not_not]

/-! ### Walk counts -/

variable (G)

/-- The number `N_h` of walks of length `h` in `G`, with arbitrary endpoints. -/
def walkCount (h : ℕ) : ℕ := ∑ x, ∑ y, (G.finsetWalkLength h x y).card

/-- The defining formula of `SimpleGraph.walkCount`. -/
theorem walkCount_def (h : ℕ) : G.walkCount h = ∑ x, ∑ y, #(G.finsetWalkLength h x y) := (rfl)

/-- The number of walks of length `h` is `𝟙ᵀ Aʰ 𝟙`, the sum of the entries of the `h`-th power of
the adjacency matrix. -/
theorem natCast_walkCount_eq_dotProduct (R : Type*) [Semiring R] (h : ℕ) :
    (G.walkCount h : R) = (1 : V → R) ⬝ᵥ (G.adjMatrix R ^ h *ᵥ 1) := by
  simp [walkCount_def, dotProduct, mulVec, adjMatrix_pow_apply_eq_card_walk]

/-- The walks of length `0` are the vertices. -/
@[simp]
theorem walkCount_zero : G.walkCount 0 = Fintype.card V := by
  simpa using G.natCast_walkCount_eq_dotProduct ℕ 0

/-- **Walk counts from main angles.** `N_h = n ∑_θ β_θ² θʰ`, the sum over the distinct
eigenvalues `θ`. The terms of the eigenvalues that are not main vanish, since their main angles
are `0` (`SimpleGraph.mainAngle_eq_zero_iff`). -/
theorem walkCount_eq_sum_mainAngle (h : ℕ) :
    (G.walkCount h : ℝ) =
      Fintype.card V * ∑ θ ∈ G.adjSpectrum.toFinset, G.mainAngle θ ^ 2 * θ ^ h := by
  have key : (G.walkCount h : ℝ) =
      inner ℝ onesVec (toEuclideanLin (G.adjMatrix ℝ ^ h) onesVec) := by
    rw [G.natCast_walkCount_eq_dotProduct ℝ, inner_onesVec_left]
    simp [-toLpLin_pow, toLpLin_apply, dotProduct]
  rw [key, toEuclideanLin_adjMatrix_pow_apply_eq_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [inner_smul_right, ← mul_assoc, card_mul_mainAngle_sq, mul_comm,
    ← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

/-- The squares of the main angles, over the distinct eigenvalues, sum to `1`. -/
theorem sum_mainAngle_sq [Nonempty V] : ∑ θ ∈ G.adjSpectrum.toFinset, G.mainAngle θ ^ 2 = 1 := by
  have h := G.walkCount_eq_sum_mainAngle 0
  simp only [walkCount_zero, pow_zero, mul_one] at h
  exact (mul_eq_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp h.symm

/-! ### Regular graphs -/

variable {G}

/-- The all-ones vector lies in the `θ`-eigenspace exactly when every vertex has degree `θ`. -/
theorem onesVec_mem_adjEigenspace_iff :
    onesVec ∈ G.adjEigenspace θ ↔ ∀ x, (G.degree x : ℝ) = θ := by
  simp [mem_adjEigenspace_iff, funext_iff]

/-- On a nonempty vertex type, the only main eigenvalue of a graph that is regular of degree `k`
is `k`. -/
theorem IsRegularOfDegree.isMainEigenvalue_iff [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k) : G.IsMainEigenvalue θ ↔ θ = k := by
  have h1 : onesVec ∈ G.adjEigenspace k :=
    onesVec_mem_adjEigenspace_iff.mpr fun x ↦ by rw [hG.degree_eq x]
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, hv, hv1⟩ := SimpleGraph.isMainEigenvalue_iff.mp h
    exact hv1 ((isOrtho_adjEigenspace hne).inner_eq hv h1)
  · rintro rfl
    exact SimpleGraph.isMainEigenvalue_iff.mpr ⟨onesVec, h1, by simp⟩

variable (G) in
/-- **Regularity and main eigenvalues.** A graph on a nonempty vertex type is regular exactly
when it has exactly one main eigenvalue. -/
theorem card_filter_isMainEigenvalue_eq_one_iff [Nonempty V] [DecidablePred G.IsMainEigenvalue] :
    #{θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ} = 1 ↔ ∃ k, G.IsRegularOfDegree k := by
  constructor
  · intro h
    obtain ⟨θ, hθ⟩ := Finset.card_eq_one.mp h
    -- `𝟙` is the sum of its projections onto the eigenspaces, of which only one is nonzero.
    have h1 : onesVec ∈ G.adjEigenspace θ := by
      rw [← G.sum_starProjection_adjEigenspace_apply onesVec,
        ← Finset.sum_filter_of_ne (p := G.IsMainEigenvalue) fun θ' _ h' ↦
          isMainEigenvalue_iff_starProjection_ne_zero.mpr h', hθ, Finset.sum_singleton]
      exact Submodule.starProjection_apply_mem _ _
    obtain ⟨x⟩ := ‹Nonempty V›
    refine ⟨G.degree x, fun y ↦ Nat.cast_injective (R := ℝ) ?_⟩
    rw [onesVec_mem_adjEigenspace_iff.mp h1 y, onesVec_mem_adjEigenspace_iff.mp h1 x]
  · rintro ⟨k, hG⟩
    refine Finset.card_eq_one.mpr ⟨k, Finset.ext fun θ ↦ ?_⟩
    rw [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton,
      and_iff_right_of_imp IsMainEigenvalue.mem_adjSpectrum, hG.isMainEigenvalue_iff]

/-! ### Automorphisms -/

/-- An automorphism of `G` maps each eigenspace of the adjacency matrix to itself. -/
theorem Iso.piLpCongrLeft_mem_adjEigenspace (φ : G ≃g G) {v : EuclideanSpace ℝ V}
    (hv : v ∈ G.adjEigenspace θ) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv v ∈ G.adjEigenspace θ := by
  rw [mem_adjEigenspace_iff, LinearIsometryEquiv.ofLp_piLpCongrLeft, RelIso.coe_symm_toEquiv]
  exact G.adjMatrix_mulVec_comp_symm φ (mem_adjEigenspace_iff.mp hv)

/-- An automorphism of `G` maps each eigenspace of the adjacency matrix onto itself. -/
theorem Iso.map_piLpCongrLeft_adjEigenspace (φ : G ≃g G) (θ : ℝ) :
    (G.adjEigenspace θ).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv).toLinearEquiv.toLinearMap =
      G.adjEigenspace θ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun v hv ↦
    φ.piLpCongrLeft_mem_adjEigenspace hv) fun w hw ↦
      ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv).symm w, ?_,
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv).apply_symm_apply w⟩
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, ← RelIso.toEquiv_symm]
  exact φ.symm.piLpCongrLeft_mem_adjEigenspace hw

/-- The orthogonal projection onto an eigenspace of the adjacency matrix commutes with the
automorphisms of `G`. -/
theorem Iso.starProjection_adjEigenspace_piLpCongrLeft (φ : G ≃g G) (θ : ℝ)
    (v : EuclideanSpace ℝ V) :
    (G.adjEigenspace θ).starProjection (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv v) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv
        ((G.adjEigenspace θ).starProjection v) := by
  have h := Submodule.starProjection_map_apply (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv)
    (G.adjEigenspace θ) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv v)
  simpa only [φ.map_piLpCongrLeft_adjEigenspace, LinearIsometryEquiv.symm_apply_apply] using h

/-- The orthogonal projection of the all-ones vector onto an eigenspace of the adjacency matrix
is constant on the orbits of the automorphism group. -/
theorem Iso.starProjection_adjEigenspace_onesVec_apply_apply (φ : G ≃g G) (θ : ℝ) (x : V) :
    (G.adjEigenspace θ).starProjection onesVec (φ x) =
      (G.adjEigenspace θ).starProjection onesVec x := by
  have h := LinearIsometryEquiv.piLpCongrLeft_apply_apply (𝕜 := ℝ) φ.toEquiv
    ((G.adjEigenspace θ).starProjection onesVec) x
  rw [← φ.starProjection_adjEigenspace_piLpCongrLeft, piLpCongrLeft_onesVec] at h
  simpa only [RelIso.coe_fn_toEquiv] using h

variable (G) in
/-- **Main eigenvalues and orbits.** The number of main eigenvalues is at most the number of
orbits of the automorphism group on the vertices. -/
theorem card_filter_isMainEigenvalue_le_natCard_quot [DecidablePred G.IsMainEigenvalue] :
    #{θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ} ≤
      Nat.card (Quot fun x y : V ↦ ∃ σ : G ≃g G, σ x = y) := by
  have := Fintype.ofFinite (Quot fun x y : V ↦ ∃ σ : G ≃g G, σ x = y)
  -- The projections of `𝟙` onto the main eigenspaces, as functions on the orbits.
  let g (θ : {θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ}) :
      Quot (fun x y : V ↦ ∃ σ : G ≃g G, σ x = y) → ℝ :=
    Quot.lift (fun x ↦ (G.adjEigenspace θ).starProjection onesVec x) (by
      rintro x y ⟨σ, rfl⟩
      exact (σ.starProjection_adjEigenspace_onesVec_apply_apply θ x).symm)
  -- Functions on the orbits, as vectors that are constant on the orbits.
  let L : (Quot (fun x y : V ↦ ∃ σ : G ≃g G, σ x = y) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ V :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ (Quot.mk _)
  have hL (θ) : L (g θ) = (G.adjEigenspace θ).starProjection onesVec := by
    ext x
    simp [L, g, LinearMap.funLeft_apply]
  -- They are nonzero and pairwise orthogonal, hence linearly independent.
  have hli : LinearIndependent ℝ (L ∘ g) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun θ ↦ ?_) fun θ θ' hne ↦ ?_
    · rw [Function.comp_apply, hL]
      exact isMainEigenvalue_iff_starProjection_ne_zero.mp (Finset.mem_filter.mp θ.property).2
    · simp only [Function.comp_apply, hL]
      exact (isOrtho_adjEigenspace (Subtype.coe_injective.ne hne)).inner_eq
        (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  have h := (LinearIndependent.of_comp L hli).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h

variable (G) in
open Classical in
/-- **Regularity and main eigenvalues.** A graph on a nonempty vertex type is regular exactly
when it has exactly one main eigenvalue, and the number of main eigenvalues is at most the number
of orbits of the automorphism group. -/
theorem card_mainEigenvalue [Nonempty V] :
    ((G.adjSpectrum.toFinset.filter G.IsMainEigenvalue).card = 1 ↔ ∃ k, G.IsRegularOfDegree k) ∧
      (G.adjSpectrum.toFinset.filter G.IsMainEigenvalue).card ≤
        Nat.card (Quot fun x y : V ↦ ∃ σ : G ≃g G, σ x = y) :=
  ⟨G.card_filter_isMainEigenvalue_eq_one_iff, G.card_filter_isMainEigenvalue_le_natCard_quot⟩

end SimpleGraph
