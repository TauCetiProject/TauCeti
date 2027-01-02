/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Variational
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Pressure

/-!
# Well-posedness of the mixed Poisson method

On a fixed mesh, almost everywhere positive definiteness of the compliance gives
uniqueness for every load. Testing the difference of two solutions against itself
forces the flux difference to vanish. The discrete divergences span the pressure
space, so the pressures agree as well.

For essentially bounded measurable compliance the same two injectivity properties
give existence by finite-dimensional mixed Galerkin theory on the divergence graph.

The solution consists of formal polynomials on each cell, as required for the
cellwise conservation law and the mixed Poisson error estimates.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Proposition 50.1, p. 364, and (51.21), p. 387.
-/

public section

open MeasureTheory MvPolynomial

namespace TauCeti.SimplicialMesh

open PDE

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d} {k : ℕ}
  {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "μ" => volume.restrict (M.domainOpens : Set E)
local notation "V" => Lp E 2 μ
local notation "W" => Lp ℝ 2 μ
local notation "X" => Fin M.numCells → Fin d → P
local notation "Y" => Fin M.numCells → P

/-- Almost everywhere positive definiteness gives uniqueness for any load, without
a uniform lower bound or any upper bound on the compliance. -/
theorem IsMixedPoissonSolution.unique {g : E → ℝ} {σ σ' : X} {p p' : Y}
    (hpos : ∀ᵐ x ∂μ, ∀ ξ : E, ξ ≠ 0 → 0 < (C x).toQuadraticForm' ξ)
    (h : M.IsMixedPoissonSolution k C g σ p) (h' : M.IsMixedPoissonSolution k C g σ' p') :
    σ = σ' ∧ p = p' := by
  have hd := h.sub h'
  rw [sub_self] at hd
  have he := hd.flux_eq_inner (M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr
    ⟨hd.flux_mem, rfl⟩)
  rw [← hd.starProjection_eq_polyDivergence, MemLp.toLp_zero, map_zero, inner_zero_left] at he
  have hs := eq_zero_of_integral_matrixBilinearForm_self_eq_zero hpos
    (hd.integrableOn_matrixBilinearForm (M.brokenPolyFieldToL2_mem_rtFamiliesL2.mpr
      hd.flux_mem)) he
  refine ⟨sub_eq_zero.mp ((map_eq_zero_iff _ M.brokenPolyFieldToL2_injective).mp hs),
    sub_eq_zero.mp ((map_eq_zero_iff _ (M.brokenPolyToLp_injective 2)).mp ?_)⟩
  refine Submodule.disjoint_def.mp (M.brokenPolyLp 2 k).orthogonal_disjoint _
    (M.brokenPolyToLp_mem_brokenPolyLp.mpr hd.pressure_mem) ?_
  apply M.mem_orthogonal_brokenPolyLp_iff_inner_rtDivergenceGraph_eq_zero.mpr
  intro v q hv
  rw [← hd.flux_eq_inner hv, hs]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
  simp only [hx, Pi.zero_apply, map_zero]

/-- Under almost everywhere positive definiteness, the zero load has precisely
the zero flux and pressure as its solution. -/
theorem isMixedPoissonSolution_zero_iff {σ : X} {p : Y}
    (hpos : ∀ᵐ x ∂μ, ∀ ξ : E, ξ ≠ 0 → 0 < (C x).toQuadraticForm' ξ) :
    M.IsMixedPoissonSolution k C 0 σ p ↔ σ = 0 ∧ p = 0 := by
  refine ⟨fun h ↦ h.unique hpos (M.isMixedPoissonSolution_zero k C), ?_⟩
  rintro ⟨rfl, rfl⟩
  exact M.isMixedPoissonSolution_zero k C

open ContinuousLinearMap in
variable (M) in
/-- **Well-posedness of the mixed Poisson method.** For every L² load, essentially
bounded measurable compliance that is positive definite almost everywhere gives a
unique conforming Raviart–Thomas flux and broken pressure of matching degree.
Neither symmetry nor a mesh shape bound is needed. -/
theorem existsUnique_isMixedPoissonSolution (k : ℕ)
    (hmeas : AEStronglyMeasurable C μ) (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam)
    (hpos : ∀ᵐ x ∂μ, ∀ ξ : E, ξ ≠ 0 → 0 < (C x).toQuadraticForm' ξ)
    {g : E → ℝ} (hg : MemLp g 2 μ) :
    ∃! z : (X) × (Y), M.IsMixedPoissonSolution k C g z.1 z.2 := by
  let S := M.rtDivergenceGraph k
  have : Module.Finite ℝ (M.rtDivergenceGraph k) := by
    rw [rtDivergenceGraph_def]
    infer_instance
  let F := (fst ℝ V W).comp S.subtypeL
  let D := (snd ℝ V W).comp S.subtypeL
  let A := (energyFormL2 hmeas hb).bilinearComp F F
  let B : S →L[ℝ] StrongDual ℝ W := -((innerSL ℝ).comp D)
  have hA (w : S) (hw : w ∈ discreteKernel B (S.comap S.subtype) (M.brokenPolyLp 2 k))
      (h : ∀ v ∈ discreteKernel B (S.comap S.subtype) (M.brokenPolyLp 2 k), A w v = 0) :
      w = 0 := by
    have hs : w.val.1 = 0 := by
      apply eq_zero_of_integral_matrixBilinearForm_self_eq_zero hpos
        (MemLp.integrable_bilinear_apply (𝕜 := ℝ) (p := 2) (q := 2)
          (memLp_top_matrixBilinearForm hmeas hb) (Lp.memLp _) (Lp.memLp _))
      simpa only [A, F, bilinearComp_apply, comp_apply, Submodule.subtypeL_apply, coe_fst',
        energyFormL2_apply] using h w hw
    refine Subtype.ext (Prod.ext hs ?_)
    exact M.eq_of_mem_rtDivergenceGraph w.property (by rw [hs]; exact zero_mem _)
  have hB (p : W) (hp : p ∈ M.brokenPolyLp 2 k)
      (h : ∀ v ∈ S.comap S.subtype, B v p = 0) : p = 0 := by
    refine Submodule.disjoint_def.mp (M.brokenPolyLp 2 k).orthogonal_disjoint p hp ?_
    apply M.mem_orthogonal_brokenPolyLp_iff_inner_rtDivergenceGraph_eq_zero.mpr
    intro v q hv
    simpa only [B, D, neg_apply, comp_apply, Submodule.subtypeL_apply, coe_snd',
      innerSL_apply_apply, neg_eq_zero] using h ⟨(v, q), hv⟩ hv
  obtain ⟨⟨⟨⟨v, q⟩, hv⟩, w⟩, hsol, -⟩ :=
    existsUnique_isDiscreteMixedSolution_of_injective hA hB 0 (-(innerSL ℝ (hg.toLp g)))
  obtain ⟨σ, _, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp hv
  have hw : w ∈ M.brokenPolyLp 2 k := hsol.mem_right
  rw [brokenPolyLp_def, Submodule.mem_map] at hw
  obtain ⟨p, _, rfl⟩ := hw
  have hs : M.IsMixedPoissonSolution k C g σ p :=
    (isMixedPoissonSolution_iff_isDiscreteMixedSolution hmeas hb hg le_rfl).mpr ⟨hv, hsol⟩
  refine ⟨(σ, p), hs, fun z hz ↦ ?_⟩
  obtain ⟨hσ, hp⟩ := hz.unique hpos hs
  exact Prod.ext hσ hp

end TauCeti.SimplicialMesh
