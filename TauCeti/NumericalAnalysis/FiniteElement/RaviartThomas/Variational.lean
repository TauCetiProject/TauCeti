/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.L2
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MixedPoisson
public import TauCeti.NumericalAnalysis.Galerkin.Mixed.Basic
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm

/-!
# The mixed Poisson equations in L²

For bounded measurable compliance, the cell equations are equivalent to two L²
pairings on the mesh domain. This realizes the mixed system as a finite-dimensional
variational problem while keeping the flux and pressure as formal polynomials.
Pairing the assembled flux with its divergence gives the mixed Galerkin formulation
on the Raviart–Thomas divergence graph.
The flux identity alone also applies when only the tested products are integrable.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, discrete problem (51.21), p. 387.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

open PDE

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d} {k : ℕ}
  {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : EuclideanSpace ℝ (Fin d) → ℝ}
  {σ : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}
  {p : Fin M.numCells → MvPolynomial (Fin d) ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Ω" => (M.domainOpens : Set E)
local notation "μ" => volume.restrict Ω
local notation "V" => Lp E 2 μ
local notation "W" => Lp ℝ 2 μ
local notation "P" => MvPolynomial (Fin d) ℝ

-- Keep integrability on both sides so that the identity works in either direction.
private theorem integrableOn_and_flux_eq_iff (τ : Fin M.numCells → Fin d → P) :
    ((∀ i, IntegrableOn (fun x ↦ ∑ l, ∑ m, C x l m * polynomialEvalₗ (Fin d) (σ i m) x *
        polynomialEvalₗ (Fin d) (τ i l) x) (M.cell i).closedInterior) ∧
      ∑ i, ∫ x in (M.cell i).closedInterior,
        ((∑ l, ∑ m, C x l m * polynomialEvalₗ (Fin d) (σ i m) x *
          polynomialEvalₗ (Fin d) (τ i l) x) -
          polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x * polynomialEvalₗ (Fin d) (p i) x) = 0) ↔
    IntegrableOn (fun x ↦ matrixBilinearForm (C x) (M.brokenPolyFieldToL2 τ x)
      (M.brokenPolyFieldToL2 σ x)) Ω ∧
    (∫ x in Ω, matrixBilinearForm (C x) (M.brokenPolyFieldToL2 τ x)
      (M.brokenPolyFieldToL2 σ x)) =
        ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (τ i)), M.brokenPolyToLp 2 p⟫ := by
  let F (x : E) := matrixBilinearForm (C x) (M.brokenPolyFieldToL2 τ x)
    (M.brokenPolyFieldToL2 σ x)
  have he (i : Fin M.numCells) : F =ᵐ[volume.restrict (M.cell i).closedInterior]
      fun x ↦ ∑ l, ∑ m, C x l m * polynomialEvalₗ (Fin d) (σ i m) x *
        polynomialEvalₗ (Fin d) (τ i l) x := by
    filter_upwards [M.coeFn_brokenPolyFieldToL2 τ i, M.coeFn_brokenPolyFieldToL2 σ i]
      with x ht hs
    dsimp only [F]
    rw [matrixBilinearForm_apply_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ht l, hs m, mul_comm, mul_comm (polynomialEvalₗ _ (τ i l) x), ← mul_assoc]
  have hi : IntegrableOn F Ω ↔ ∀ i, IntegrableOn (fun x ↦
      ∑ l, ∑ m, C x l m * polynomialEvalₗ (Fin d) (σ i m) x * polynomialEvalₗ (Fin d) (τ i l) x)
      (M.cell i).closedInterior := by
    rw [IntegrableOn, M.restrict_domainOpens, ← IntegrableOn, M.integrableOn_domain_iff]
    exact forall_congr' fun i ↦ integrable_congr (he i)
  rw [← hi]
  refine and_congr_right fun hF ↦ ?_
  have hp (i : Fin M.numCells) := (M.cell i).integrableOn_polynomialEvalₗ_mul
    (polyDivergence (τ i)) (p i)
  simp only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hp
  have hsum := M.setIntegral_domainOpens_eq_sum hF
  simp only [integral_sub (hi.mp hF _) (hp _), Finset.sum_sub_distrib, sub_eq_zero]
  rw [hsum, M.inner_eq_sum_setIntegral_mul (M.coeFn_brokenPolyToLp 2 _)
    (M.coeFn_brokenPolyToLp 2 p)]
  simp only [integral_congr_ae (he _)]

/-- The assembled compliance pairing is integrable for every conforming test field,
even without a uniform upper bound on the compliance. -/
theorem IsMixedPoissonSolution.integrableOn_matrixBilinearForm
    (h : M.IsMixedPoissonSolution k C g σ p) {v : V} (hv : v ∈ M.rtFamiliesL2 k) :
    IntegrableOn (fun x ↦ matrixBilinearForm (C x) (v x) (M.brokenPolyFieldToL2 σ x)) Ω := by
  obtain ⟨τ, hτ, rfl⟩ := M.mem_rtFamiliesL2_iff.mp hv
  exact ((integrableOn_and_flux_eq_iff τ).mp ⟨h.integrableOn_compliance τ hτ, h.flux_eq τ hτ⟩).1

/-- The discrete constitutive equation in the ambient L² spaces. The test field and its
divergence are any pair in the Raviart–Thomas divergence graph. -/
theorem IsMixedPoissonSolution.flux_eq_inner (h : M.IsMixedPoissonSolution k C g σ p)
    {v : V} {q : W} (hv : (v, q) ∈ M.rtDivergenceGraph k) :
    (∫ x in Ω, matrixBilinearForm (C x) (v x) (M.brokenPolyFieldToL2 σ x)) =
      ⟪q, M.brokenPolyToLp 2 p⟫ := by
  obtain ⟨τ, hτ, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp hv
  exact ((integrableOn_and_flux_eq_iff τ).mp ⟨h.integrableOn_compliance τ hτ, h.flux_eq τ hτ⟩).2

/-- Subtracting two discrete solutions for the same compliance gives a solution
for the difference of their loads, even for unbounded compliance. -/
theorem IsMixedPoissonSolution.sub {g' : E → ℝ} {σ' : Fin M.numCells → Fin d → P}
    {p' : Fin M.numCells → P} (h : M.IsMixedPoissonSolution k C g σ p)
    (h' : M.IsMixedPoissonSolution k C g' σ' p') :
    M.IsMixedPoissonSolution k C (g - g') (σ - σ') (p - p') := by
  have hs := (M.rtFamilies k).sub_mem h.flux_mem h'.flux_mem
  have ht (τ) (hτ : τ ∈ M.rtFamilies k) := (integrableOn_and_flux_eq_iff
      (C := C) (σ := σ - σ') (p := p - p') τ).mpr (by
    have hv := M.brokenPolyFieldToL2_mem_rtFamiliesL2.mpr hτ
    have hd := M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr ⟨hτ, rfl⟩
    have hi := h.integrableOn_matrixBilinearForm hv
    have hi' := h'.integrableOn_matrixBilinearForm hv
    let F (u : V) (x : E) := matrixBilinearForm (C x) (M.brokenPolyFieldToL2 τ x) (u x)
    have he : F (M.brokenPolyFieldToL2 (σ - σ')) =ᵐ[μ]
        F (M.brokenPolyFieldToL2 σ) - F (M.brokenPolyFieldToL2 σ') := by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (M.brokenPolyFieldToL2 σ) (M.brokenPolyFieldToL2 σ')]
        with x hx
      simp only [F, hx, Pi.sub_apply, map_sub]
    refine ⟨(integrable_congr he).mpr (hi.sub hi'), ?_⟩
    rw [integral_congr_ae he]
    simp only [Pi.sub_apply, F]
    rw [integral_sub hi hi', map_sub, inner_sub_right,
      ← h.flux_eq_inner hd, ← h'.flux_eq_inner hd])
  refine ⟨hs, (M.brokenPoly k).sub_mem h.pressure_mem h'.pressure_mem, h.memLp.sub h'.memLp,
    fun τ hτ ↦ (ht τ hτ).1, fun τ hτ ↦ (ht τ hτ).2, ?_⟩
  apply (M.starProjection_brokenPolyLp_eq_iff (h.memLp.sub h'.memLp)
    (M.polyDivergence_mem_brokenPoly (M.mem_rtFamilies.mp hs).1)).mp
  rw [MemLp.toLp_sub h.memLp h'.memLp, map_sub, h.starProjection_eq_polyDivergence,
    h'.starProjection_eq_polyDivergence]
  simp only [Pi.sub_apply, map_sub, ← Pi.sub_def]

/-- For essentially bounded measurable compliance and an L² load, the two mixed
equations can be tested entirely by L² pairings of assembled polynomials. -/
theorem isMixedPoissonSolution_iff (hmeas : AEStronglyMeasurable C μ) {Lam : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam) (hg : MemLp g 2 μ) :
    M.IsMixedPoissonSolution k C g σ p ↔ σ ∈ M.rtFamilies k ∧ p ∈ M.brokenPoly k ∧
      (∀ τ ∈ M.rtFamilies k, energyFormL2 hmeas hb (M.brokenPolyFieldToL2 σ)
        (M.brokenPolyFieldToL2 τ) =
        ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (τ i)), M.brokenPolyToLp 2 p⟫) ∧
      ∀ q ∈ M.brokenPoly k,
        ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (σ i)), M.brokenPolyToLp 2 q⟫ =
        ⟪hg.toLp g, M.brokenPolyToLp 2 q⟫ := by
  simp only [energyFormL2_apply, M.inner_eq_sum_setIntegral_mul
    (M.coeFn_brokenPolyToLp 2 (fun i ↦ polyDivergence (σ i))) (M.coeFn_brokenPolyToLp 2 _),
    M.inner_eq_sum_setIntegral_mul (u := fun _ ↦ g)
      (M.ae_restrict_domainOpens_iff.mp hg.coeFn_toLp) (M.coeFn_brokenPolyToLp 2 _)]
  constructor
  · intro h
    exact ⟨h.flux_mem, h.pressure_mem, fun τ hτ ↦ h.flux_eq_inner
      (M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr ⟨hτ, rfl⟩), h.conservation⟩
  rintro ⟨hσ, hp, hf, hc⟩
  have ht (τ) (hτ : τ ∈ M.rtFamilies k) := (integrableOn_and_flux_eq_iff
      (C := C) (σ := σ) (p := p) τ).mpr ⟨MemLp.integrable_bilinear_apply (𝕜 := ℝ)
        (p := 2) (q := 2) (memLp_top_matrixBilinearForm hmeas hb)
        (Lp.memLp _) (Lp.memLp _), hf τ hτ⟩
  exact ⟨hσ, hp, hg, fun τ hτ ↦ (ht τ hτ).1, fun τ hτ ↦ (ht τ hτ).2, hc⟩

open ContinuousLinearMap in
/-- The mixed Poisson equations are the discrete mixed Galerkin problem on the
divergence graph. The ambient space `S` may be the weak divergence graph in L² × L².
The negative divergence pairing puts a minus sign on the load as well. -/
theorem isMixedPoissonSolution_iff_isDiscreteMixedSolution
    (hmeas : AEStronglyMeasurable C μ) {Lam : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam) (hg : MemLp g 2 μ)
    {S : Submodule ℝ (V × W)} (hS : M.rtDivergenceGraph k ≤ S) :
    M.IsMixedPoissonSolution k C g σ p ↔
      let F := (fst ℝ V W).comp S.subtypeL
      let D := (snd ℝ V W).comp S.subtypeL
      let z := (M.brokenPolyFieldToL2 σ, M.brokenPolyToLp 2 (fun i ↦ polyDivergence (σ i)))
      ∃ hz : z ∈ S, IsDiscreteMixedSolution (Q := W) ((energyFormL2 hmeas hb).bilinearComp F F)
        (-((innerSL ℝ).comp D)) ((M.rtDivergenceGraph k).comap S.subtype)
        (M.brokenPolyLp 2 k) 0 (-(innerSL ℝ (hg.toLp g))) ⟨z, hz⟩ (M.brokenPolyToLp 2 p) := by
  rw [isMixedPoissonSolution_iff hmeas hb hg]
  constructor
  · rintro ⟨hσ, hp, hf, hc⟩
    have hz := M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr ⟨hσ, rfl⟩
    refine ⟨hS hz, hz, M.brokenPolyToLp_mem_brokenPolyLp.mpr hp, ?_, ?_⟩
    · rintro ⟨⟨v, w⟩, hv⟩ ht
      obtain ⟨τ, hτ, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp ht
      simpa only [bilinearComp_apply, comp_apply, Submodule.subtypeL_apply, coe_fst', coe_snd',
        neg_apply, innerSL_apply_apply, zero_apply, ← sub_eq_add_neg, sub_eq_zero] using hf τ hτ
    · intro w hw
      rw [brokenPolyLp_def, Submodule.mem_map] at hw
      obtain ⟨q, hq, rfl⟩ := hw
      simpa only [neg_apply, comp_apply, Submodule.subtypeL_apply, coe_snd', innerSL_apply_apply,
        neg_inj] using hc q hq
  · rintro ⟨hz, h⟩
    refine ⟨(M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mp h.mem_left).1,
      M.brokenPolyToLp_mem_brokenPolyLp.mp h.mem_right, fun τ hτ ↦ ?_, fun q hq ↦ ?_⟩
    · have ht := M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr ⟨hτ, rfl⟩
      simpa only [bilinearComp_apply, comp_apply, Submodule.subtypeL_apply, coe_fst', coe_snd',
        neg_apply, innerSL_apply_apply, zero_apply, ← sub_eq_add_neg, sub_eq_zero] using
        h.first ⟨_, hS ht⟩ ht
    · simpa only [neg_apply, comp_apply, Submodule.subtypeL_apply, coe_snd', innerSL_apply_apply,
        neg_inj] using h.second _ (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq)

end TauCeti.SimplicialMesh
