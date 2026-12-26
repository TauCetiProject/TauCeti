/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Potential
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Commuting
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.SobolevStability

/-!
# The uniform discrete inf-sup condition for Raviart–Thomas elements

Mixed methods for diffusion problems pair the global Raviart–Thomas space `RT_k` with the broken
polynomials of degree at most `k`. They are stable if every discrete pressure `q` is, up to a
constant, the divergence of a discrete flux whose `L²` norm is bounded by that of `q`, uniformly
over the meshes used. This file proves this for shape-regular meshes, with constants depending only
on the dimension, the degree, the shape-regularity parameter `σ` and the diameter of the region.

The lift is the composition of two maps. A test function `φ` on the mesh region `Ω` is the
divergence of the smooth field `u = φ ⋆ G`, where `G` is the gradient of the fundamental solution
of the Laplacian, and `‖u‖_{L²(Ω)} ≤ diam(Ω) ‖φ‖_{L²}` and `‖Du‖_{L²} ≤ ‖φ‖_{L²}`. The canonical
interpolant of `u` is stable for such fields, and by the commuting property its divergence is the
`L²` projection of `φ` onto the broken polynomials. Since test functions are dense, the composition
extends to a bounded operator on `L²(Ω)`.

No boundary condition is imposed on the flux, so the potential `φ ⋆ G` may be taken on the whole
space. In particular no regularity of the boundary of `Ω` is used, neither elliptic regularity nor
the Lipschitz property.

## Main results

* `TauCeti.SimplicialMesh.exists_raviartThomas_divergence_rightInverse`: a linear operator
  `S : L²(Ω) → RT_k` with `div (S f)` the `L²` projection of `f`, and `‖S‖ ≤ C diam(Ω)`.
* `TauCeti.SimplicialMesh.exists_raviartThomas_infSup`: the inf-sup condition, uniform over all
  meshes with shape-regularity parameter `σ` and diameter at most `R`.
* `TauCeti.IsShapeRegular.exists_raviartThomas_infSup`: the inf-sup condition for a shape-regular
  family of meshes of one domain.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 51.10, p. 387 (the discrete inf-sup condition).
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Lemma 16.2, p. 189 (the commuting property).
-/

public section

noncomputable section

open MeasureTheory Metric MvPolynomial Set TopologicalSpace
open scoped Convolution Distributions ENNReal NNReal

namespace TauCeti

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The potential `φ ⋆ G` of a test function, as a continuous field depending linearly on `φ`. -/
private def potential (Ω : Opens E) : 𝓓(Ω, ℝ) →ₗ[ℝ] C(E, E) where
  toFun φ := ⟨φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] divergenceKernel volume,
    φ.hasCompactSupport.continuous_convolution_left _ φ.continuous
      (locallyIntegrable_divergenceKernel volume)⟩
  map_add' φ ψ := by
    have h (χ : 𝓓(Ω, ℝ)) := χ.hasCompactSupport.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) χ.continuous
      (locallyIntegrable_divergenceKernel (volume : Measure E))
    ext1 x
    exact congrFun ((h φ).add_distrib (h ψ)) x
  map_smul' c φ := by
    ext1 x
    exact congrFun smul_convolution x

omit [NeZero d] in
private theorem potential_apply {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ⇑(potential Ω φ) = φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] divergenceKernel volume := (rfl)

omit [NeZero d] in
private theorem contDiff_potential {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) : ContDiff ℝ 1 (potential Ω φ) :=
  φ.hasCompactSupport.contDiff_convolution_left _ (φ.contDiff.of_le (by simp))
    (locallyIntegrable_divergenceKernel volume)

namespace SimplicialMesh

variable (M : SimplicialMesh d)

/-- Interpolating the potential of a test function supported in the mesh domain gives a pair in the
discrete divergence graph over the projection of the test function. -/
private theorem interpolant_potential_mem_rtDivergenceGraph (k : ℕ) (φ : 𝓓(M.domainOpens, ℝ)) :
    (M.brokenPolyFieldToL2
        fun i ↦ (M.raviartThomasInterpolant k (potential M.domainOpens φ) i).val,
      (M.brokenPolyLp 2 k).starProjection
        (TestFunction.ambientToLp ℝ 2 (volume.restrict (M.domainOpens : Set E)) φ)) ∈
      M.rtDivergenceGraph k := by
  have hu (x : E) (_ : x ∈ M.domain) : ContDiffAt ℝ 1 (potential M.domainOpens φ) x :=
    (contDiff_potential φ).contDiffAt
  refine M.mem_rtDivergenceGraph_iff.2 ⟨_, M.mem_rtFamilies.2
    ⟨fun i ↦ (M.raviartThomasInterpolant k _ i).property, fun i a j h ↦
      M.eqOn_normalComp_raviartThomasInterpolant k _ h⟩, rfl, ?_⟩
  rw [← M.starProjection_eq_polyDivergence_raviartThomasInterpolant k hu]
  congr 1
  refine Lp.ext ((M.memLp_trace_fderiv 2 hu).coeFn_toLp.trans
    (.trans (.of_eq (funext fun x ↦ ?_)) (TestFunction.coeFn_ambientToLp φ).symm))
  rw [potential_apply]
  exact trace_fderiv_convolution_divergenceKernel (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport x

omit [NeZero d] in
/-- The potential of a test function supported in the mesh domain is bounded in `H¹` of the domain,
with weight `r ≤ diam Ω` on the derivative, by the diameter times the `L²` norm. -/
private theorem eLpNorm_potential_add_le (φ : 𝓓(M.domainOpens, ℝ)) {r : ℝ}
    (hr : r ≤ diam M.domain) :
    eLpNorm (potential M.domainOpens φ) 2 (volume.restrict M.domain) +
        ENNReal.ofReal r *
          eLpNorm (fderiv ℝ (potential M.domainOpens φ)) 2 (volume.restrict M.domain) ≤
      ENNReal.ofReal (2 * diam M.domain) *
        ‖TestFunction.ambientToLp ℝ 2 (volume.restrict (M.domainOpens : Set E)) φ‖ₑ := by
  have h0 (x) (hx : x ∉ M.domain) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (M.domainOpens_subset_domain (φ.tsupport_subset h))
  have hN : ‖TestFunction.ambientToLp ℝ 2 (volume.restrict (M.domainOpens : Set E)) φ‖ₑ =
      eLpNorm φ 2 (volume.restrict M.domain) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (TestFunction.coeFn_ambientToLp φ), M.restrict_domainOpens]
  rw [hN, potential_apply, two_mul, ENNReal.ofReal_add diam_nonneg diam_nonneg, add_mul]
  refine add_le_add (eLpNorm_convolution_divergenceKernel_restrict_le M.isCompact_domain.isBounded
    h0 one_le_two) (mul_le_mul' (ENNReal.ofReal_le_ofReal hr) ?_)
  rw [eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
    (Function.support_subset_iff'.2 h0)]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_fderiv_convolution_divergenceKernel_le (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport)

/-- **A uniformly bounded discrete right inverse of the divergence.** Let every cell of a mesh with
region `Ω` have diameter at most `σ` times that of its inscribed ball. There is a bounded linear
operator `S` from `L²(Ω)` to the global Raviart–Thomas space of degree `k` such that `div (S f)` is
the `L²` projection of `f` onto the broken polynomials of degree at most `k`, and
`‖S‖ ≤ C diam(Ω)`, where `C` depends only on the dimension, `k` and `σ`. -/
theorem exists_raviartThomas_divergence_rightInverse (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∃ S : Lp ℝ 2 (volume.restrict (M.domainOpens : Set E)) →L[ℝ]
          Lp E 2 (volume.restrict (M.domainOpens : Set E)),
        ‖S‖ ≤ C * diam M.domain ∧
        ∀ f, (S f, (M.brokenPolyLp 2 k).starProjection f) ∈ M.rtDivergenceGraph k := by
  obtain ⟨C, hC⟩ := exists_enorm_brokenPolyFieldToL2_raviartThomasInterpolant_le (d := d) k σ
  refine ⟨C * 2, by positivity, fun M hM ↦ ?_⟩
  -- The operator on test functions: solve `div u = φ` by a potential, then interpolate `u`.
  let T : 𝓓(M.domainOpens, ℝ) →ₗ[ℝ] Lp E 2 (volume.restrict (M.domainOpens : Set E)) :=
    M.brokenPolyFieldToL2 ∘ₗ (LinearMap.piMap fun _ ↦ (raviartThomas (Fin d) ℝ k).subtype) ∘ₗ
      M.raviartThomasInterpolant k ∘ₗ potential M.domainOpens
  let e : 𝓓(M.domainOpens, ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict (M.domainOpens : Set E)) :=
    (TestFunction.ambientToLp ℝ 2 (volume.restrict (M.domainOpens : Set E))).toLinearMap
  have he : DenseRange e := TestFunction.denseRange_ambientToLp_restrict ENNReal.ofNat_ne_top
  have hmesh : M.meshSize ≤ diam M.domain := M.meshSize_le diam_nonneg fun i ↦
    diam_mono (M.closedInterior_subset_domain i) M.isCompact_domain.isBounded
  have hT (φ) : ‖T φ‖ ≤ C * 2 * diam M.domain * ‖e φ‖ := by
    have h := (hC M hM (potential M.domainOpens φ) fun x _ ↦
      (contDiff_potential φ).contDiffAt).trans
        (mul_le_mul_right (M.eLpNorm_potential_add_le φ hmesh) _)
    rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc] at h
    exact h
  have hbound : 0 ≤ C * 2 * diam M.domain := by positivity
  refine ⟨T.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le he hbound hT, fun f ↦ ?_⟩
  -- The graph is finite dimensional, hence closed, so the inclusion passes to the limit.
  refine he.induction_on f ((M.rtDivergenceGraph k).isClosed_of_finiteDimensional.preimage
    (by fun_prop)) fun φ ↦ ?_
  rw [LinearMap.extendOfNorm_eq he ⟨_, hT⟩]
  exact M.interpolant_potential_mem_rtDivergenceGraph k φ

/-- **The uniform discrete inf-sup condition for Raviart–Thomas elements.** For every degree `k`,
shape-regularity parameter `σ` and bound `R` there is `β > 0` such that the following holds on every
mesh of diameter at most `R` whose cells have diameter at most `σ` times that of their inscribed
balls. Every broken polynomial `q` of degree at most `k` admits a field `v` in the global
Raviart–Thomas space of degree `k` with `div v = β q`, with `‖v‖² + ‖div v‖² ≤ ‖q‖²` in `L²`, and
hence with `∫ (div v) q = β ‖q‖²`. -/
theorem exists_raviartThomas_infSup (k : ℕ) (σ R : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → diam M.domain ≤ R →
      ∀ q ∈ M.brokenPoly k, ∃ v ∈ M.rtFamilies k, (fun i ↦ polyDivergence (v i)) = β • q ∧
        (∑ i, ∫ x in (M.cell i).closedInterior,
          ((∑ l, (polynomialEvalₗ (Fin d) (v i l) x) ^ 2) +
            (polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2)) ≤
          ∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2 ∧
        β * (∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2) =
          ∑ i, ∫ x in (M.cell i).closedInterior,
            polynomialEvalₗ (Fin d) (polyDivergence (v i)) x *
              polynomialEvalₗ (Fin d) (q i) x := by
  obtain ⟨C, hC, hS⟩ := exists_raviartThomas_divergence_rightInverse (d := d) k σ
  refine ⟨(√(1 + (C * R) ^ 2))⁻¹, by positivity, fun M hM hR q hq ↦ ?_⟩
  obtain ⟨S, hSn, hSg⟩ := hS M hM
  refine M.raviartThomas_infSup_of_discreteLift (u := S (M.brokenPolyToLp 2 q)) (C := C * R) ?_
    ((S.le_of_opNorm_le hSn _).trans (by gcongr))
  have h := hSg (M.brokenPolyToLp 2 q)
  rwa [Submodule.starProjection_eq_self_iff.2 (M.brokenPolyToLp_mem_brokenPolyLp.2 hq)] at h

end SimplicialMesh

/-- **The discrete inf-sup condition along a shape-regular family of meshes.** Let `T` be a
shape-regular family of meshes of one open set `Ω`. There is `β > 0` such that on every mesh of the
family every broken polynomial `q` of degree at most `k` admits a field `v` in the global
Raviart–Thomas space of degree `k` with `div v = β q`, with `‖v‖² + ‖div v‖² ≤ ‖q‖²` in `L²`, and
hence with `∫ (div v) q = β ‖q‖²`. -/
theorem IsShapeRegular.exists_raviartThomas_infSup {T : ℕ → SimplicialMesh d} {σ : ℝ}
    (hT : IsShapeRegular T σ) {Ω : Opens E} (hΩ : ∀ n, (T n).domainOpens = Ω) (k : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∀ n, ∀ q ∈ (T n).brokenPoly k, ∃ v ∈ (T n).rtFamilies k,
      (fun i ↦ polyDivergence (v i)) = β • q ∧
        (∑ i, ∫ x in ((T n).cell i).closedInterior,
          ((∑ l, (polynomialEvalₗ (Fin d) (v i l) x) ^ 2) +
            (polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2)) ≤
          ∑ i, ∫ x in ((T n).cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2 ∧
        β * (∑ i, ∫ x in ((T n).cell i).closedInterior,
            (polynomialEvalₗ (Fin d) (q i) x) ^ 2) =
          ∑ i, ∫ x in ((T n).cell i).closedInterior,
            polynomialEvalₗ (Fin d) (polyDivergence (v i)) x *
              polynomialEvalₗ (Fin d) (q i) x := by
  obtain ⟨β, hβ, h⟩ := SimplicialMesh.exists_raviartThomas_infSup (d := d) k σ
    (diam (closure (Ω : Set E)))
  refine ⟨β, hβ, fun n ↦ h (T n) (fun i ↦ ?_) ?_⟩
  · rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact isShapeRegular_iff.1 hT n i
  · rw [← (T n).closure_domainOpens, hΩ n]

end TauCeti
