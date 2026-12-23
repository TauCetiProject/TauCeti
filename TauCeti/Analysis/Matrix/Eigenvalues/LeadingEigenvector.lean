/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.LeadingEigenvector.Perturbation

public import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalProjection
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector

import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Simple leading eigenvalues of Hermitian matrices

Let `S` be a Hermitian matrix, read as an operator on `EuclideanSpace 𝕜 ι`, and let `θ` be a
nonzero eigenvector of `S` for an eigenvalue `γ`. If the quadratic form of `S` is less than
`c ‖u‖²` at every nonzero `u` orthogonal to `θ`, for some `c ≤ γ`, then exactly one eigenvalue of
`S`, counted with multiplicity, is at least `c`. This is the form in which a spectral gap below a
simple leading eigenvalue enters statements about the spectral projection of `S` for the
eigenvalues at least `c`, such as the principal subspaces of a second-moment matrix: that
projection then has rank one.

Over `ℝ`, simplicity of the leading eigenvalue persists under small symmetric perturbations,
with the count taken at the new eigenvalue. If `θ` is a unit eigenvector of `S` for `γ`, the
quadratic form of `S` is at most `(γ - ν) ‖u‖²` at every `u` orthogonal to `θ`, and `S'` is
symmetric with `‖S' - S‖ < ν / 2` in operator norm, then the Davis–Kahan theorem
`IsSelfAdjoint.leading_eigenvector_perturbation` gives a leading unit eigenvector `θ̂` of `S'`, for
its largest eigenvalue `γ'`, unique up to sign and close to `θ`. Uniqueness up to sign makes the
quadratic form of `S'` strictly less than `γ' ‖u‖²` at every nonzero `u` orthogonal to `θ̂`, so
exactly one eigenvalue of `S'` is at least `γ'`.

## Main results

* `Matrix.IsHermitian.card_le_eigenvalues_eq_one`: the count of eigenvalues at least `c`.
* `Matrix.IsHermitian.principalProjection_eq_rankOneHermitianProjector`: when exactly one
  eigenvalue is at least `c`, the principal projection at `c` is the Hermitian projector of an
  eigenvector for an eigenvalue at least `c`.
* `Matrix.IsHermitian.leading_eigenvector_perturbation`: Davis–Kahan for the leading
  eigenvector of a perturbed real symmetric matrix, whose largest eigenvalue is simple.

## References

* C. Davis, W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. **7** (1970), 1–46.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Theorem 8.5.
-/

public section

open Finset Module
open scoped ComplexOrder Matrix.Norms.Frobenius

namespace Matrix.IsHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Exactly one eigenvalue above a threshold.** Let `θ` be a nonzero eigenvector of the
Hermitian matrix `S` for an eigenvalue `γ ≥ c`, and let the quadratic form of `S` be less than
`c ‖u‖²` at every nonzero `u` orthogonal to `θ`. Then exactly one eigenvalue of `S`, counted with
multiplicity, is at least `c`. -/
theorem card_le_eigenvalues_eq_one {S : Matrix ι ι 𝕜} (hS : S.IsHermitian)
    {θ : EuclideanSpace 𝕜 ι} (hθ : θ ≠ 0) {γ c : ℝ}
    (hγ : toEuclideanCLM (𝕜 := 𝕜) S θ = (γ : 𝕜) • θ) (hc : c ≤ γ)
    (h : ∀ u, inner 𝕜 u θ = 0 → u ≠ 0 →
      RCLike.re (inner 𝕜 u (toEuclideanCLM (𝕜 := 𝕜) S u)) < c * ‖u‖ ^ 2) :
    #{i | c ≤ hS.eigenvalues i} = 1 := by
  -- At most one: the form is below `c` on the orthogonal complement of `θ`, of dimension
  -- `card ι - 1`, so at least `card ι - 1` sorted eigenvalues are below `c`.
  have hle : #{i | c ≤ hS.eigenvalues i} ≤ 1 := by
    set W := (𝕜 ∙ θ)ᗮ.map (WithLp.linearEquiv 2 𝕜 (ι → 𝕜) : EuclideanSpace 𝕜 ι →ₗ[𝕜] ι → 𝕜)
    have hW : finrank 𝕜 W = Fintype.card ι - 1 := by
      rw [LinearEquiv.finrank_map_eq,
        Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hθ, finrank_euclideanSpace]
    have hlt := hS.finrank_le_card_eigenvalues₀_lt (θ := c) (W := W) fun v hv hv0 ↦ by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
      simp only [LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv] at hv0 ⊢
      have hu0 : u ≠ 0 := by simpa only [ne_eq, WithLp.ofLp_eq_zero] using hv0
      rw [← re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec, inner_re_symm,
        EuclideanSpace.star_dotProduct_self_eq_norm_sq, RCLike.ofReal_re,
        ← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]
      exact h u (Submodule.mem_orthogonal_singleton_iff_inner_left.1 hu) hu0
    have hcard := hS.card_eigenvalues_eq_card_eigenvalues₀ (c ≤ ·)
    rw [Fintype.card_subtype] at hcard
    have hsplit := card_filter_add_card_filter_not (s := univ) fun i ↦ hS.eigenvalues₀ i < c
    simp only [not_lt, card_univ, Fintype.card_fin] at hsplit
    omega
  -- At least one: `γ ≥ c` is an eigenvalue of `S`.
  have hpos : 0 < #{i | c ≤ hS.eigenvalues i} := by
    have hmem : γ ∈ spectrum ℝ S := by
      apply spectrum.of_algebraMap_mem 𝕜
      rw [← Matrix.spectrum_toLpLin 2]
      rw [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin] at hγ
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 hγ, hθ⟩ |>.mem_spectrum
    obtain ⟨i, hi⟩ := hS.spectrum_real_eq_range_eigenvalues ▸ hmem
    exact card_pos.2 ⟨i, by simp [hi, hc]⟩
  omega

/-- **The principal projection of a simple top eigenvalue.** If exactly one eigenvalue of the
Hermitian matrix `S`, counted with multiplicity, is at least `c`, and `v` is a nonzero eigenvector
of `S` for an eigenvalue `μ ≥ c`, then the principal projection of `S` at the threshold `c` is the
Hermitian projector `v vᴴ / (vᴴ v)` of `v`. -/
theorem principalProjection_eq_rankOneHermitianProjector {S : Matrix ι ι 𝕜} (hS : S.IsHermitian)
    {c μ : ℝ} {v : ι → 𝕜} (hv0 : v ≠ 0) (hv : S *ᵥ v = (μ : 𝕜) • v) (hcμ : c ≤ μ)
    (hc : #{i | c ≤ hS.eigenvalues i} = 1) :
    S.principalProjection c = TauCeti.rankOneHermitianProjector v := by
  set P := S.principalProjection c
  set Q := TauCeti.rankOneHermitianProjector v
  have hP : IsStarProjection P := S.isStarProjection_principalProjection c
  have hQ : IsStarProjection Q := TauCeti.isStarProjection_rankOneHermitianProjector v
  have hvv : star v ⬝ᵥ v ≠ 0 := dotProduct_star_self_eq_zero.not.2 hv0
  -- Both projections have rank one, and the range of `Q`, the line of `v`, is fixed by `P`.
  have hrankP : P.rank = 1 := (hS.rank_principalProjection c).trans hc
  have hrankQ : Q.rank = 1 := by
    have h := Matrix.IsIdempotentElem.trace_eq_rank hQ.isIdempotentElem
    rw [TauCeti.trace_rankOneHermitianProjector hvv] at h
    exact_mod_cast h.symm
  have hPv : P *ᵥ v = v := by
    simpa [hcμ] using hS.principalProjection_mulVec_of_mulVec_eq_smul c hv
  have hPQ : P * Q = Q := by
    simp only [Q, TauCeti.rankOneHermitianProjector_def, Matrix.mul_smul, mul_vecMulVec, hPv]
  have hQP : Q * P = Q := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using
      congrArg star hPQ
  -- Rank balance: `‖P - Q P‖² + rank Q = ‖Q - Q P‖² + rank P`.
  have h := hP.frobenius_norm_sub_mul_sq_add_rank hQ
  rw [hQP, sub_self, hrankP, hrankQ] at h
  rw [← sub_eq_zero, ← norm_eq_zero (E := Matrix ι ι 𝕜)]
  simpa using h

open scoped RealInnerProductSpace in
/-- **Davis–Kahan for the leading eigenvector of a perturbed symmetric matrix.** Let `θ` be a
unit eigenvector of the real symmetric matrix `S` for `γ`, with the quadratic form of `S` at most
`(γ - ν) ‖u‖²` on `θ^⟂`, and let `S'` be symmetric with `‖S' - S‖ < ν / 2` in operator norm. Then
`S'` has a unit eigenvector `θ̂` for an eigenvalue `γ'` such that exactly one eigenvalue of `S'`,
counted with multiplicity, is at least `γ'`: `γ'` is the largest eigenvalue of `S'`, and it is
simple. The sign of `θ̂` can be chosen with `⟪θ̂, θ⟫ ≥ 0`, and then
`‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)` for `P = S' - S`. -/
theorem leading_eigenvector_perturbation {S S' : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hS' : S'.IsHermitian) {θ : EuclideanSpace ℝ ι} (hθ : ‖θ‖ = 1) {γ ν : ℝ}
    (hγ : toEuclideanCLM (𝕜 := ℝ) S θ = γ • θ)
    (hgap : ∀ u, ⟪u, θ⟫ = 0 → ⟪u, toEuclideanCLM (𝕜 := ℝ) S u⟫ ≤ (γ - ν) * ‖u‖ ^ 2)
    (hP : ‖toEuclideanCLM (𝕜 := ℝ) (S' - S)‖ < ν / 2) :
    ∃ θh : EuclideanSpace ℝ ι, ∃ γ' : ℝ, ‖θh‖ = 1 ∧ toEuclideanCLM (𝕜 := ℝ) S' θh = γ' • θh ∧
      #{i | γ' ≤ hS'.eigenvalues i} = 1 ∧ 0 ≤ ⟪θh, θ⟫ ∧
      ‖θh - θ‖ ≤ √2 * ‖toEuclideanCLM (𝕜 := ℝ) (S' - S) θ -
          ⟪θ, toEuclideanCLM (𝕜 := ℝ) (S' - S) θ⟫ • θ‖ /
        (ν - 2 * ‖toEuclideanCLM (𝕜 := ℝ) (S' - S)‖) := by
  have hSig : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) S) := hS.isSelfAdjoint.map _
  have hPsa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (S' - S)) :=
    (hS'.sub hS).isSelfAdjoint.map _
  obtain ⟨θh, hθh, hsign, huniq, hbound⟩ :=
    hSig.leading_eigenvector_perturbation hPsa hθ hγ hgap hP
  rw [← map_add, add_sub_cancel] at hθh huniq
  have hM : (toEuclideanCLM (𝕜 := ℝ) S' : EuclideanSpace ℝ ι →ₗ[ℝ] _).IsSymmetric :=
    (hS'.isSelfAdjoint.map _).isSymmetric
  have hθh0 : θh ≠ 0 := by
    rintro rfl
    simpa using hθh.norm_eq_one
  set γ' := ⟪θh, toEuclideanCLM (𝕜 := ℝ) S' θh⟫
  have hθhS' : toEuclideanCLM (𝕜 := ℝ) S' θh = γ' • θh := by
    simpa only [ContinuousLinearMap.coe_coe] using hθh.apply_eq_smul hM
  -- The count lemma states the eigenvalue through `RCLike.ofReal`, the identity on `ℝ`.
  have hγ' : toEuclideanCLM (𝕜 := ℝ) S' θh = (RCLike.ofReal γ' : ℝ) • θh := by
    rw [RCLike.ofReal_real_eq_id, id, hθhS']
  refine ⟨θh, γ', hθh.norm_eq_one, hθhS', ?_, hsign, hbound⟩
  -- Uniqueness up to sign makes the form of `S'` strictly smaller off the line of `θ̂`.
  exact hS'.card_le_eigenvalues_eq_one hθh0 hγ' le_rfl fun u hu hu0 ↦ by
    simpa only [ContinuousLinearMap.coe_coe, RCLike.re_to_real] using
      hθh.inner_self_apply_lt_of_forall_eq_or_eq_neg huniq hu0 hu

end Matrix.IsHermitian
