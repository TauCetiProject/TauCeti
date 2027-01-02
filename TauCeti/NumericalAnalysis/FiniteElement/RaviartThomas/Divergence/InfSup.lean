/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Stability
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.InnerProductSpace.Projection.Inner

/-!
# A uniform right inverse of the Raviart–Thomas divergence

The discrete pressure estimate bounds the orthogonal projection onto broken polynomials
by the adjoint of the discrete divergence. Factoring the projection through this adjoint
with `ContinuousLinearMap.factorThru` and taking adjoints gives a linear lift with the
same bound. Normalization in the graph norm yields the uniform inf-sup condition for
the mixed pair of matching degree.

This argument also applies to graded interval meshes, where a uniformly L²-bounded
commuting projection need not exist.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 51.10 and Remark 51.12, pp. 387–388.
* R. G. Douglas, *On majorization, factorization, and range inclusion of operators on
  Hilbert space*, Proc. Amer. Math. Soc. 17 (1966), 413–415, Theorem 1.
-/

public section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

/-- **Bounded linear right inverse of the discrete divergence.** Every broken pressure
of degree at most `k` lifts to a conforming Raviart–Thomas field of order `k` with that
divergence. The L² operator norm of the lift is bounded by the domain diameter times
a constant depending only on dimension, degree and the shape bound. -/
theorem exists_rtDivergence_rightInverse (k : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∃ L : M.brokenPolyLp 2 k →L[ℝ] M.rtFamiliesL2 k,
        ‖L‖ ≤ C * Metric.diam M.domain ∧
        ∀ q : M.brokenPolyLp 2 k, ((L q).val, q.val) ∈ M.rtDivergenceGraph k := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_of_inner_rtDivergenceGraph_le (d := d) k ρ
  refine ⟨C, hC, fun M hρ ↦ ?_⟩
  obtain ⟨D, hD⟩ := M.exists_continuousLinearMap_rtDivergence k
  let Q := M.brokenPolyLp 2 k
  have h (p) : ‖Q.orthogonalProjectionOnto p‖ ≤ C * Metric.diam M.domain * ‖adjoint D p‖ := by
    rw [← Submodule.norm_coe, ← Submodule.starProjection_apply]
    refine hbound M hρ (Q.starProjection_apply_mem p) (norm_nonneg _) ?_
    intro v g hvg
    obtain ⟨hv, hg⟩ := M.rtDivergenceGraph_le_prod k hvg
    let w : M.rtFamiliesL2 k := ⟨v, hv⟩
    rw [Submodule.inner_starProjection_right_of_mem hg, ← M.eq_of_mem_rtDivergenceGraph (hD w) hvg,
      ← adjoint_inner_right, real_inner_comm]
    have hw := real_inner_le_norm (adjoint D p) w
    rwa [← Submodule.norm_coe w] at hw
  let T := Q.orthogonalProjectionOnto.factorThru (adjoint D)
  refine ⟨adjoint T, ?_, fun q ↦ ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact norm_factorThru_le (by positivity) h
  · have he : T.comp (adjoint D) = Q.orthogonalProjectionOnto := factorThru_comp ⟨_, h⟩
    have hd := congrArg adjoint he
    rw [adjoint_comp, adjoint_adjoint, Submodule.adjoint_orthogonalProjectionOnto] at hd
    have hq := hD (adjoint T q)
    rwa [← comp_apply, hd, Submodule.subtypeL_apply] at hq

/-- **Uniform discrete inf-sup condition for Raviart–Thomas elements.** A common shape
bound and an upper bound on the domain diameters suffice for one positive constant
`β` on all meshes. Each broken pressure `q` admits a conforming test of H(div) norm
at most the L² norm of `q`, with divergence exactly `β • q` and pairing `β ‖q‖²`. -/
theorem exists_raviartThomas_infSup (k : ℕ) (ρ R : ℝ) :
    ∃ β > (0 : ℝ), ∀ M : SimplicialMesh d, Metric.diam M.domain ≤ R →
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ q ∈ M.brokenPoly k, ∃ v ∈ M.rtFamilies k, (fun i ↦ polyDivergence (v i)) = β • q ∧
        (∑ i, ∫ x in (M.cell i).closedInterior,
          ((∑ l, (polynomialEvalₗ (Fin d) (v i l) x) ^ 2) +
            (polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2)) ≤
          ∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2 ∧
        β * (∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2) =
          ∑ i, ∫ x in (M.cell i).closedInterior,
            polynomialEvalₗ (Fin d) (polyDivergence (v i)) x *
              polynomialEvalₗ (Fin d) (q i) x := by
  obtain ⟨C, hC, hlift⟩ := exists_rtDivergence_rightInverse (d := d) k ρ
  refine ⟨(Real.sqrt (1 + (C * R) ^ 2))⁻¹, by positivity, fun M hR hρ q hq ↦ ?_⟩
  obtain ⟨L, hL, hdiv⟩ := hlift M hρ
  let p : M.brokenPolyLp 2 k := ⟨M.brokenPolyToLp 2 q, M.brokenPolyToLp_mem_brokenPolyLp.mpr hq⟩
  have hn := hL.trans (mul_le_mul_of_nonneg_left hR hC)
  have hp := L.le_of_opNorm_le hn p
  rw [← Submodule.norm_coe (L p), ← Submodule.norm_coe p] at hp
  exact M.raviartThomas_infSup_of_discreteLift (hdiv p) hp

end TauCeti.SimplicialMesh
