/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
public import TauCeti.NumericalAnalysis.Galerkin.Mixed.Stokes.Stability
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Pressure
import TauCeti.Analysis.Sobolev.W1p.Divergence.Basic
import TauCeti.NumericalAnalysis.FiniteElement.Bubble.MiniElement
import TauCeti.NumericalAnalysis.FiniteElement.ConnectedStars

/-!
# Uniform Stokes stability of the MINI element

The scalar velocity space consists of zero-boundary functions represented by sums
of continuous piecewise affine functions and cell bubbles. The pressure space is the
continuous piecewise affine space, with the mean removed in the inf-sup condition.

A single coordinate direction suffices to test each pressure. The componentwise
gradient bound of the MINI Fortin operator preserves this feature and gives one
inf-sup constant on a shape-regular family of meshes.

## References

* D. N. Arnold, F. Brezzi and M. Fortin, *A stable finite element for the Stokes
  equations*, Calcolo 21 (1984), 337–344.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 54.5.
-/

public section

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)
  {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2

variable (Ω p) in
/-- The scalar MINI velocity space in `W^{1,p}_0(Ω)`, with the same convention on
representatives as `lagrangeSubmoduleW1p0`. -/
def miniSubmoduleW1p0 : Submodule ℝ (W1p0 volume Ω p) where
  carrier := {u | ∃ f ∈ M.lagrangeSpace 1 ⊔ M.bubbleSpace,
    W1p.value (u : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set X)] f}
  zero_mem' := ⟨0, zero_mem _, W1p.value_zero_ae⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    exact ⟨f + g, add_mem hf hg, W1p.value_add_ae_of_ae_eq hu hv⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, W1p.value_smul_ae_of_ae_eq c hu⟩

/-- Membership amounts to having a piecewise affine plus bubble representative. -/
theorem mem_miniSubmoduleW1p0_iff {u : W1p0 volume Ω p} :
    u ∈ M.miniSubmoduleW1p0 Ω p ↔ ∃ f ∈ M.lagrangeSpace 1 ⊔ M.bubbleSpace,
      W1p.value (u : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set X)] f :=
  Iff.rfl

/-- The Dirichlet affine space supplies the first-order velocity approximants for MINI. -/
theorem lagrangeSubmoduleW1p0_le_miniSubmoduleW1p0 :
    M.lagrangeSubmoduleW1p0 1 Ω p ≤ M.miniSubmoduleW1p0 Ω p := by
  intro u hu
  obtain ⟨f, hf, he⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp (M.mem_lagrangeSubmoduleW1p0_iff.mp hu)
  exact M.mem_miniSubmoduleW1p0_iff.mpr ⟨f, Submodule.mem_sup_left hf, he⟩

/-- A MINI velocity component is a Dirichlet Lagrange function of degree at most `d + 1`. -/
theorem miniSubmoduleW1p0_le_lagrangeSubmoduleW1p0 :
    M.miniSubmoduleW1p0 Ω p ≤ M.lagrangeSubmoduleW1p0 (d + 1) Ω p := by
  intro u hu
  obtain ⟨f, hf, he⟩ := M.mem_miniSubmoduleW1p0_iff.mp hu
  refine M.mem_lagrangeSubmoduleW1p0_iff.mpr (M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨f, ?_, he⟩)
  exact sup_le (M.lagrangeSpace_mono (by omega)) M.bubbleSpace_le_lagrangeSpace hf

instance finiteDimensional_miniSubmoduleW1p0 : FiniteDimensional ℝ (M.miniSubmoduleW1p0 Ω p) :=
  Submodule.finiteDimensional_of_le M.miniSubmoduleW1p0_le_lagrangeSubmoduleW1p0

-- Use the componentwise Fortin bound before taking the norm of the gradient matrix.
omit [NeZero d] in
private theorem sqrt_sum_sq_norm_gradient_le_of_single {i : Fin d} {u : V} {v : Fin d → V} {C : ℝ}
    (h : ∀ j, ‖W1p.gradient (v j : H)‖ ≤ C * ‖W1p.gradient ((Pi.single i u : Fin d → V) j : H)‖) :
    Real.sqrt (∑ j, ‖W1p.gradient (v j : H)‖ ^ 2) ≤ C * ‖W1p.gradient (u : H)‖ := by
  have hz (j) (hj : j ≠ i) : ‖W1p.gradient (v j : H)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    simpa [Pi.single_eq_of_ne hj] using h j
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ by simp [hz j hj]),
    Real.sqrt_sq (norm_nonneg _)]
  simpa using h i

omit [NeZero d] in
private theorem integral_single_gradient_mul (i : Fin d) (φ : 𝓓(Ω, ℝ))
    (u : V) (hu : W1p.gradient (u : H) = gradientTestFunctionLp 2 φ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set X))) :
    (∫ x in Ω, (∑ j, W1p.gradient ((Pi.single i u : Fin d → V) j : H) x j) * q x) =
      ∫ x in Ω, q x * ∇ (φ : X → ℝ) x i := by
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
    Lp.coeFn_zero X 2 (volume.restrict (Ω : Set X))] with x hx hz
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, hu, hx, mul_comm]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Submodule.coe_zero, map_zero, hz]
    simp

/-- **Uniform MINI inf-sup condition.** On any shape-regular family of meshes of a
connected Lipschitz domain, piecewise affine velocities enriched by cell bubbles
stably test continuous piecewise affine pressures of mean zero. The mesh diameters
need not be comparable across the domain. -/
theorem isUniformStokesStable_mini {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : (Ω : Set X).IsLipschitzDomain E) (hc : IsPreconnected (Ω : Set X))
    {T : ℕ → SimplicialMesh d} (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ) :
    letI : IsFiniteMeasure (volume.restrict (Ω : Set X)) := by rw [← hT 0]; infer_instance
    Ω.IsUniformStokesStable (fun n ↦ (T n).miniSubmoduleW1p0 Ω 2)
      (fun n ↦ (T n).lagrangeSubmoduleW1p 1 Ω 2) := by
  have hb : Bornology.IsBounded (Ω : Set X) := by
    rw [← hT 0]
    exact (T 0).isCompact_domain.isBounded.subset (T 0).domainOpens_subset_domain
  have : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨β, hβ, htest⟩ := hΩ.exists_lt_integral_mul_gradient hb hc
  obtain ⟨C, hC, hF⟩ := exists_mini_fortin_norm_gradient_le (d := d) (p := 2) (by simp) σ
  refine Opens.isUniformStokesStable_iff.mpr ⟨β / (C + 1), by positivity, fun n q hq hz ↦ ?_⟩
  by_cases h : W1p.value q = 0
  · refine ⟨0, fun _ ↦ zero_mem _, by simp, ?_⟩
    rw [h, ← W1p.inner_divergenceL]
    simp
  obtain ⟨i, φ, he, hφ⟩ := htest _ hz h (‖W1p.value q‖ / (C + 1)) (by positivity)
  let u : V := ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hu : W1p.gradient (u : H) = gradientTestFunctionLp 2 φ := W1p.gradient_ofTestFunctionₗ φ
  have hp := integral_single_gradient_mul i φ u hu (W1p.value q)
  obtain rfl := hT n
  have hcell (j) : ((T n).cell j).cellDiam ≤ σ * ((T n).cell j).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.mp hσ n j
  obtain ⟨v, hv, hpair, hgrad⟩ := hF (T n) hcell
    ((T n).hasConnectedStars_of_isLipschitzDomain hΩ) (Pi.single i u)
  refine ⟨v, fun j ↦ (T n).mem_miniSubmoduleW1p0_iff.mpr (hv j), ?_, ?_⟩
  · refine (sqrt_sum_sq_norm_gradient_le_of_single hgrad).trans ?_
    rw [hu, he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (W1p.value q)]
  · obtain ⟨f, hf, hqf⟩ := (T n).mem_lagrangeSubmoduleW1p_iff.mp hq
    have hcongr (g : X → ℝ) :
        (∫ x in (T n).domainOpens, g x * W1p.value q x) =
          ∫ x in (T n).domainOpens, g x * f x :=
      integral_congr_ae (hqf.mono fun _ hx ↦ congrArg (_ * ·) hx)
    rw [hcongr, hpair f hf, ← hcongr, hp]
    exact le_of_eq_of_le (by ring) hφ.le

end TauCeti.SimplicialMesh
