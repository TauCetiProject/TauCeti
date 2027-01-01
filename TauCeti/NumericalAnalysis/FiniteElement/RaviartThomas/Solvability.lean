/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Variational
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Pressure

/-!
# Well-posedness of the mixed Poisson method

For measurable uniformly elliptic compliance on a fixed mesh, the load determines
the Raviart–Thomas flux and the broken pressure of matching degree uniquely.
Testing the homogeneous equations with
the solution cancels both divergence pairings and forces the flux to vanish.
Every discrete pressure is a discrete divergence, so the pressure vanishes too.
Finite dimensionality then gives existence for every square-integrable load.

The solution consists of formal polynomials on each cell, as required for the
cellwise conservation law and the mixed Poisson error estimates.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Proposition 50.1, p. 364, and (51.21), p. 387.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

open PDE

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d} {k : ℕ}
  {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "μ" => volume.restrict (M.domainOpens : Set E)
local notation "V" => Lp E 2 μ
local notation "W" => Lp ℝ 2 μ
local notation "X" => Fin M.numCells → Fin d → P
local notation "Y" => Fin M.numCells → P

private theorem eq_zero_of_mixedPoisson_pairing_eq_zero
    {A : V →L[ℝ] V →L[ℝ] ℝ} (hA : ∀ u, A u u = 0 → u = 0)
    {σ : X} {p : Y} (hσ : σ ∈ M.rtFamilies k) (hp : p ∈ M.brokenPoly k)
    (h : ∀ τ ∈ M.rtFamilies k, ∀ q ∈ M.brokenPoly k,
      A (M.brokenPolyFieldToL2 σ) (M.brokenPolyFieldToL2 τ) +
        ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (σ i)), M.brokenPolyToLp 2 q⟫ -
        ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (τ i)), M.brokenPolyToLp 2 p⟫ = 0) :
    (σ, p) = 0 := by
  have hs : σ = 0 := by
    apply (map_eq_zero_iff _ M.brokenPolyFieldToL2_injective).mp
    apply hA
    simpa only [add_sub_cancel_right] using h σ hσ p hp
  obtain ⟨τ, hτ, hd⟩ := M.exists_mem_rtFamilies_polyDivergence_eq hp
  refine Prod.ext hs ((map_eq_zero_iff _ (M.brokenPolyToLp_injective 2)).mp ?_)
  simpa [hs, hd, -polyDivergence_apply] using h τ hτ 0 (zero_mem _)

-- Pull the two L² pairings back to the polynomial product space. The skew signs
-- make its diagonal exactly the compliance energy.
private theorem existsUnique_mixedPoisson_pairing (k : ℕ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ u, A u u = 0 → u = 0) (f : W) :
    ∃! z : (X) × (Y), z.1 ∈ M.rtFamilies k ∧ z.2 ∈ M.brokenPoly k ∧
      (∀ τ ∈ M.rtFamilies k, A (M.brokenPolyFieldToL2 z.1) (M.brokenPolyFieldToL2 τ) =
        ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (τ i)), M.brokenPolyToLp 2 z.2⟫) ∧
      ∀ q ∈ M.brokenPoly k,
        ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (z.1 i)), M.brokenPolyToLp 2 q⟫ =
          ⟪f, M.brokenPolyToLp 2 q⟫ := by
  let S := (M.rtFamilies k).prod (M.brokenPoly k)
  have : Module.Finite ℝ S := Module.Finite.equiv (Submodule.prodEquiv _ _).symm
  let F : (X) × (Y) →ₗ[ℝ] V := M.brokenPolyFieldToL2.comp (LinearMap.fst ℝ _ _)
  let Q : (X) × (Y) →ₗ[ℝ] W := (M.brokenPolyToLp 2).comp (LinearMap.snd ℝ _ _)
  let D : (X) × (Y) →ₗ[ℝ] W := (M.brokenPolyToLp 2).comp
    ((LinearMap.piMap fun _ ↦ polyDivergence).comp (LinearMap.fst ℝ _ _))
  let B := (innerₗ W).compl₁₂ D Q
  let L : LinearMap.BilinForm ℝ ((X) × (Y)) :=
    (ContinuousLinearMap.toLinearMap₁₂ A).compl₁₂ F F + B - B.flip
  let ℓ := (innerₗ W f).comp Q
  have hD (z : (X) × (Y)) :
      D z = M.brokenPolyToLp 2 (fun i ↦ polyDivergence (z.1 i)) := by
    simp only [D, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.coe_piMap]
    rw [funext (Pi.map_apply (fun _ ↦ ⇑polyDivergence) z.1)]
  have hL (z t : (X) × (Y)) : L z t = A (M.brokenPolyFieldToL2 z.1)
      (M.brokenPolyFieldToL2 t.1) +
      ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (z.1 i)), M.brokenPolyToLp 2 t.2⟫ -
      ⟪M.brokenPolyToLp 2 (fun i ↦ polyDivergence (t.1 i)), M.brokenPolyToLp 2 z.2⟫ := by
    simp [L, B, hD, Q, F]
  refine (existsUnique_congr fun z ↦ ?_).mp (L.existsUnique_mem_forall_apply_eq S ?_ ℓ)
  · simp only [S, Submodule.mem_prod, hL, ℓ, Q, LinearMap.comp_apply, LinearMap.snd_apply,
      innerₗ_apply_apply]
    constructor
    · rintro ⟨⟨hσ, hp⟩, ht⟩
      refine ⟨hσ, hp, fun τ hτ ↦ ?_, fun q hq ↦ ?_⟩
      · simpa only [map_zero, inner_zero_right, add_zero, sub_eq_zero] using
          ht (τ, 0) ⟨hτ, zero_mem _⟩
      · simpa only [Pi.zero_apply, map_zero, ← Pi.zero_def, inner_zero_left, zero_add,
          sub_zero] using ht (0, q) ⟨zero_mem _, hq⟩
    · rintro ⟨hσ, hp, hf, hc⟩
      refine ⟨⟨hσ, hp⟩, ?_⟩
      rintro t ⟨hτ, hq⟩
      rw [hf _ hτ, hc _ hq, add_sub_cancel_left]
  · rintro ⟨σ, p⟩ hz h
    refine eq_zero_of_mixedPoisson_pairing_eq_zero hA hz.1 hz.2 fun τ hτ q hq ↦ ?_
    rw [← hL (σ, p) (τ, q)]
    exact h (τ, q) ⟨hτ, hq⟩

variable (M) in
/-- **Well-posedness of the mixed Poisson method.** For every L² load, a measurable
uniformly elliptic compliance gives a unique conforming Raviart–Thomas flux and
broken pressure of matching degree. Neither symmetry nor a mesh shape bound is needed. -/
theorem existsUnique_isMixedPoissonSolution (k : ℕ)
    (hC : UniformlyEllipticOn M.domainOpens C lam Lam) (hmeas : AEStronglyMeasurable C μ)
    {g : E → ℝ} (hg : MemLp g 2 μ) :
    ∃! z : (X) × (Y), M.IsMixedPoissonSolution k C g z.1 z.2 := by
  have hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam :=
    ae_restrict_of_forall_mem M.domainOpens.isOpen.measurableSet fun _ hx ↦
      hC.opNorm_matrixBilinearForm_le hx
  simp only [isMixedPoissonSolution_iff hmeas hb hg]
  refine existsUnique_mixedPoisson_pairing k (energyFormL2 hmeas hb) ?_ (hg.toLp g)
  intro u hu
  have h := mul_norm_sq_le_energyFormL2 hmeas hb
    (ae_restrict_of_forall_mem M.domainOpens.isOpen.measurableSet fun _ hx ↦ hC.lower_bound hx) u
  rw [hu] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h hC.pos) (sq_nonneg _)))

/-- For zero source, precisely the zero flux and zero pressure solve the discrete problem. -/
theorem isMixedPoissonSolution_zero_iff {σ : X} {p : Y}
    (hC : UniformlyEllipticOn M.domainOpens C lam Lam) (hmeas : AEStronglyMeasurable C μ) :
    M.IsMixedPoissonSolution k C 0 σ p ↔ σ = 0 ∧ p = 0 := by
  have h0 : M.IsMixedPoissonSolution k C 0 0 0 := by
    refine ⟨zero_mem _, zero_mem _, MemLp.zero, ?_, ?_, ?_⟩ <;> simp
  constructor
  · intro h
    exact Prod.ext_iff.mp ((M.existsUnique_isMixedPoissonSolution k hC hmeas h.memLp).unique
      (y₁ := (σ, p)) (y₂ := (0, 0)) h h0)
  · rintro ⟨rfl, rfl⟩
    exact h0

end TauCeti.SimplicialMesh
