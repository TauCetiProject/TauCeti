/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm

/-!
# Approximation of compactly supported smooth functions by Lagrange elements

On meshes with sufficiently small diameter, the nodal interpolant of a compactly supported
function vanishes on the mesh frontier. This gives conforming zero-boundary approximants to
test functions, as needed for convergence of the Dirichlet Galerkin method.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Corollary 19.8.
-/

public section

open Set Metric TopologicalSpace MeasureTheory Filter Affine
open scoped ENNReal Distributions Gradient Topology

namespace TauCeti
variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a shape-regular mesh family in positive dimension and of positive degree, with fixed
open domain and mesh sizes tending to zero, every test function admits zero-boundary Lagrange
approximants with arbitrarily small gradient error in Lᵖ on all sufficiently fine meshes,
for every finite exponent p ≥ 1. -/
theorem eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_test_lt {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℕ} (hk : 0 < k)
    {ι : Type*} {l : Filter ι} (T : ι → SimplicialMesh d) (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n => (T n).meshSize) l (𝓝 0))
    (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ v ∈ (T n).lagrangeSubmoduleW1p0 k Ω p,
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω p φ - (v : W1p volume Ω p))‖ < ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    Ω.isOpen φ.tsupport_subset
  obtain ⟨C, hC, hCM⟩ := SimplicialMesh.exists_ae_norm_gradient_sub_le_mul_meshSize (d := d) σ hk
  by_cases hl : l = ⊥
  · simp [hl]
  have : l.NeBot := ⟨hl⟩
  obtain ⟨j⟩ := Filter.nonempty_of_neBot l
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (by
      rw [← hT j]
      exact ((measure_mono (T j).domainOpens_subset_domain).trans_lt
        (T j).isCompact_domain.measure_lt_top).ne)
  let B := (measureUnivNNReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ℝ) ^ p.toReal⁻¹
  let S := Wkp.seminorm 2 2 le_rfl (Wkp.ofTestFunctionₗ (mu := volume) (p := ∞) 2 φ)
  have hlim : Tendsto (fun n => B * (C * (T n).meshSize * S)) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hh.const_mul C).mul_const S).const_mul B
  filter_upwards [hh.eventually_le_const hδ, hlim.eventually_lt_const hε] with n hn hbound
  have hdom := hT n
  -- Transport to the mesh domain so the existing conformity and interpolation APIs apply.
  subst Ω
  obtain ⟨w, hw, hwn⟩ := (T n).exists_mem_lagrangeSpace_eqOn_nodes hk φ
  have hct : cthickening (T n).meshSize (Function.support (φ : EuclideanSpace ℝ (Fin d) → ℝ)) ⊆
      (T n).domainOpens :=
    ((cthickening_subset_of_subset _ (subset_tsupport _)).trans
      (cthickening_mono hn _)).trans hδΩ
  obtain ⟨v, hv, hvg⟩ := (T n).exists_W1p0_of_mem_lagrangeSpace
    (p := p) hp hw ((T n).eqOn_zero_frontier_of_cthickening_support_subset hk hw hwn hct)
  refine ⟨v, (T n).mem_lagrangeSubmoduleW1p0_iff.mpr
    ((T n).mem_lagrangeSubmoduleW1p_iff.mpr ⟨w, hw, hv⟩), ?_⟩
  have hae := hCM (T n) (fun i => by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact (isShapeRegular_iff.mp hσ) n i) φ w hw hwn
  have hgradient : ∀ᵐ x ∂volume.restrict (T n).domainOpens,
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume (T n).domainOpens p φ -
        (v : W1p volume (T n).domainOpens p)) x‖ ≤ C * (T n).meshSize * S := by
    filter_upwards [W1p.gradient_sub_ae (W1p.ofTestFunctionₗ volume _ p φ)
      (v : W1p volume _ p), gradientTestFunctionLp_apply_ae (mu := volume) p φ, hvg, hae]
      with x hx hφ hvg' hle
    simpa only [hx, Pi.sub_apply, W1p.gradient_ofTestFunctionₗ, hφ, hvg'] using hle
  have hnonneg : 0 ≤ C * (T n).meshSize * S :=
    mul_nonneg (mul_nonneg hC (T n).meshSize_nonneg) (apply_nonneg _ _)
  refine (Lp.norm_le_of_ae_bound hnonneg hgradient).trans_lt ?_
  simpa only [B, S] using hbound

/-- On shape-regular meshes in positive dimension, of fixed open domain, positive degree and
vanishing mesh size, every element of W¹ᵖ₀ admits Lagrange approximants of arbitrarily small
gradient error in Lᵖ on all sufficiently fine meshes, for every finite exponent p ≥ 1. -/
theorem eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_lt {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℕ} (hk : 0 < k)
    {ι : Type*} {l : Filter ι} (T : ι → SimplicialMesh d) (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n => (T n).meshSize) l (𝓝 0))
    (u : W1p0 volume Ω p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ v ∈ (T n).lagrangeSubmoduleW1p0 k Ω p,
      ‖W1p.gradient ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ < ε := by
  obtain ⟨φ, hφ⟩ := mem_w1p0Submodule_iff_exists_seq_tendsto.mp u.property
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ (ε / 2) (by positivity)
  have hclose : ‖(u : W1p volume Ω p) - W1p.ofTestFunctionₗ volume Ω p (φ N)‖ < ε / 2 := by
    simpa only [dist_comm (W1p.ofTestFunctionₗ volume Ω p (φ N)), dist_eq_norm]
      using hN N le_rfl
  filter_upwards [eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_test_lt
    hp hk T hT hσ hh (φ N) (half_pos hε)] with n hn
  obtain ⟨v, hv, hvε⟩ := hn
  refine ⟨v, hv, ?_⟩
  calc
    _ ≤ ‖W1p.gradient ((u : W1p volume Ω p) - W1p.ofTestFunctionₗ volume Ω p (φ N))‖ +
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω p (φ N) - (v : W1p volume Ω p))‖ := by
      simp only [map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((W1p.norm_gradient_le _).trans_lt hclose) hvε
    _ = ε := by ring

end TauCeti
