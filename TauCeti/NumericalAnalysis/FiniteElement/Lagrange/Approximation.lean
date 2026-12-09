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
import TauCeti.Analysis.Convex.Measure
import Mathlib.Topology.MetricSpace.Thickening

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
namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)
  {k : ℕ} {f v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- For positive degree, a Lagrange function vanishing at every node of a cell vanishes
on the whole closed cell. -/
theorem eqOn_zero_cell_of_forall_node_eq_zero (hk : 0 < k) (hv : v ∈ M.lagrangeSpace k)
    (i : Fin M.numCells) (hzero : ∀ α : LatticeIndex d k, v ((M.cell i).node k α) = 0) :
    EqOn v 0 (M.cell i).closedInterior := by
  have hq := M.eqOn_cellPolynomial k ⟨v, hv⟩ i
  have heq : (M.cellPolynomial k i ⟨v, hv⟩ : EuclideanSpace ℝ (Fin d) → ℝ) = 0 :=
    (M.cell i).eq_of_forall_node_eq ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)
      (Submodule.coe_mem _) (zero_mem _) fun α => by
        rw [← hq ((M.cell i).node_mem_closedInterior hk α)]
        simpa only [Subtype.coe_mk, Pi.zero_apply] using hzero α
  simpa only [heq] using hq

/-- If a positive-degree Lagrange function interpolates data whose support has closed
mesh-size thickening contained in the open mesh domain, it vanishes on the mesh frontier. -/
theorem eqOn_zero_frontier_of_cthickening_support_subset (hk : 0 < k) (hv : v ∈ M.lagrangeSpace k)
    (hnode : EqOn v f (M.globalNodes k))
    (hs : cthickening M.meshSize (Function.support f) ⊆ M.domainOpens) :
    EqOn v 0 (frontier M.domain) := by
  intro x hx
  have hx' : x ∈ M.domain := M.isClosed_domain.closure_eq ▸ hx.1
  obtain ⟨i, hi⟩ := M.mem_domain.mp hx'
  apply M.eqOn_zero_cell_of_forall_node_eq_zero hk hv i _ hi
  intro α
  rw [hnode (M.range_node_subset_globalNodes k i (mem_range_self α))]
  by_contra hne
  have hdist : dist x ((M.cell i).node k α) ≤ M.meshSize :=
    ((M.cell i).dist_le_cellDiam hi ((M.cell i).node_mem_closedInterior hk α)).trans
      (by rw [Affine.Simplex.cellDiam_def]; exact M.diam_le_meshSize i)
  exact hx.2 (M.coe_domainOpens ▸ hs
    (mem_cthickening_of_dist_le _ _ _ _ hne hdist))

/-- At positive degree, arbitrary function data have a global Lagrange interpolant. -/
theorem exists_mem_lagrangeSpace_eqOn_nodes (hk : 0 < k) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ v ∈ M.lagrangeSpace k, EqOn v f (M.globalNodes k) := by
  obtain ⟨v, hv⟩ := M.lagrangeGlobalElement_evalDof_surjective k hk (fun x => f x)
  let w := Submodule.inclusion (M.lagrangeGlobalElement_P k).le v
  refine ⟨w, w.property, fun x hx => ?_⟩
  have h := congrFun hv ⟨x, hx⟩
  simpa only [CiarletElement.evalDof_apply, M.lagrangeGlobalElement_dof_apply, w,
    Submodule.coe_inclusion] using h

variable [NeZero d]

/-- For a test function on the open mesh domain and its positive-degree nodal interpolant,
the difference of the classical gradients is almost everywhere bounded by the mesh size times
the order-two Sobolev seminorm at exponent infinity, up to a constant uniform over
shape-regular meshes in positive dimension. -/
theorem exists_ae_norm_gradient_sub_le_mul_meshSize (σ : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (φ : 𝓓(M.domainOpens, ℝ)) (v : EuclideanSpace ℝ (Fin d) → ℝ),
        v ∈ M.lagrangeSpace k → EqOn v φ (M.globalNodes k) →
        ∀ᵐ x ∂volume.restrict M.domainOpens,
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x - ∇ v x‖ ≤
            C * M.meshSize * Wkp.seminorm 2 2 le_rfl
              (Wkp.ofTestFunctionₗ (mu := volume) (p := ∞) 2 φ) := by
  obtain ⟨C, hC, hCK⟩ := exists_globalInterpolation_error_le (d := d) (p := ∞) σ
    (k := k) (r := 2) (m := 1) hk (by omega) (by decide) (by simp)
  refine ⟨C, hC, fun M hM φ v hv hn => ?_⟩
  let u := Wkp.ofTestFunctionₗ (mu := volume) (p := ∞) 2 φ
  have herror := hCK M hM u (φ : EuclideanSpace ℝ (Fin d) → ℝ) v
    φ.continuous.continuousOn (Wkp.value_ofTestFunctionₗ_ae 2 φ) hv hn
  rw [M.restrict_domainOpens, M.restrict_domain, Measure.ae_sum_iff]
  intro i
  let K := M.cell i
  let q := M.cellPolynomial k i ⟨v, hv⟩
  have hq := M.eqOn_cellPolynomial k ⟨v, hv⟩ i
  have hU := M.cellOpen_le_domainOpens i
  obtain ⟨e, he, heb⟩ := herror i
  have heq : ⇑(Wkp.value 2 e) =ᵐ[volume.restrict (K.cellOpen : Set _)]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) - q := by
    filter_upwards [he, ae_restrict_mem K.cellOpen.isOpen.measurableSet] with x hx hxK
    have hqx : v x = (q : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      hq (K.cellOpen_subset_closedInterior hxK)
    simpa only [Pi.sub_apply, hqx] using hx
  have hμ : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict K.closedInterior =
      volume.restrict K.cellOpen := by
    rw [K.coe_cellOpen_eq_interior (K.affineSpan_eq_top finrank_euclideanSpace_fin)]
    exact Measure.restrict_congr_set K.interior_ae_eq_closedInterior.symm
  rw [hμ]
  filter_upwards [ae_restrict_mem K.cellOpen.isOpen.measurableSet] with x hx
  have hφ : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff.of_le (by simp)
  have hqdiff := (contDiff_of_mem_polynomialsDegLE q.property (n := 1))
  have hgrad : ∇ v x = ∇ (q : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    Filter.EventuallyEq.gradient_eq (by
      filter_upwards [K.cellOpen.isOpen.mem_nhds hx] with y hy
      exact hq (K.cellOpen_subset_closedInterior hy))
  have hpoint := Wkp.norm_iteratedFDeriv_le_seminorm_exponent_top_of_contDiffOn
    (by decide : 1 ≤ 2) e (hφ.sub hqdiff).contDiffOn heq hx
  rw [norm_iteratedFDeriv_one, ← norm_gradient_eq_norm_fderiv] at hpoint
  have hsub := gradient_sub (hφ.differentiable (by decide) x)
    (hqdiff.differentiable (by decide) x)
  rw [hgrad]
  simp only [Pi.sub_def] at hsub
  rw [hsub] at hpoint
  refine hpoint.trans (heb.trans ?_)
  simp only [Nat.reduceSubDiff, pow_one]
  gcongr
  · exact mul_nonneg hC M.meshSize_nonneg
  · rw [K.cellDiam_def]
    exact M.diam_le_meshSize i
  · exact Wkp.seminorm_restrictL_le hU le_rfl u

end SimplicialMesh

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a shape-regular mesh sequence in positive dimension and of positive degree, with fixed
open domain and mesh sizes tending to zero, every test function admits zero-boundary Lagrange
approximants with arbitrarily
small gradient error in L² on all sufficiently fine meshes. -/
theorem eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_test_lt {k : ℕ} (hk : 0 < k)
    (T : ℕ → SimplicialMesh d) (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n => (T n).meshSize) atTop (𝓝 0))
    (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ v ∈ (T n).lagrangeSubmoduleW1p0 k Ω 2,
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ - (v : W1p volume Ω 2))‖ < ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    Ω.isOpen φ.tsupport_subset
  obtain ⟨C, hC, hCM⟩ := SimplicialMesh.exists_ae_norm_gradient_sub_le_mul_meshSize (d := d) σ hk
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (by
      rw [← hT 0]
      exact ((measure_mono (T 0).domainOpens_subset_domain).trans_lt
        (T 0).isCompact_domain.measure_lt_top).ne)
  let B := (measureUnivNNReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ℝ) ^ (2 : ℝ)⁻¹
  let S := Wkp.seminorm 2 2 le_rfl (Wkp.ofTestFunctionₗ (mu := volume) (p := ∞) 2 φ)
  have hlim : Tendsto (fun n => B * (C * (T n).meshSize * S)) atTop (𝓝 0) := by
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
    (p := 2) (by norm_num) hw ((T n).eqOn_zero_frontier_of_cthickening_support_subset hk hw hwn hct)
  refine ⟨v, (T n).mem_lagrangeSubmoduleW1p0_iff.mpr
    ((T n).mem_lagrangeSubmoduleW1p_iff.mpr ⟨w, hw, hv⟩), ?_⟩
  have hae := hCM (T n) (fun i => by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact (isShapeRegular_iff.mp hσ) n i) φ w hw hwn
  have hgradient : ∀ᵐ x ∂volume.restrict (T n).domainOpens,
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume (T n).domainOpens 2 φ -
        (v : W1p volume (T n).domainOpens 2)) x‖ ≤ C * (T n).meshSize * S := by
    filter_upwards [W1p.gradient_sub_ae (W1p.ofTestFunctionₗ volume _ 2 φ)
      (v : W1p volume _ 2), gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hvg, hae]
      with x hx hφ hvg' hle
    simpa only [hx, Pi.sub_apply, W1p.gradient_ofTestFunctionₗ, hφ, hvg'] using hle
  have hnonneg : 0 ≤ C * (T n).meshSize * S :=
    mul_nonneg (mul_nonneg hC (T n).meshSize_nonneg) (apply_nonneg _ _)
  refine (Lp.norm_le_of_ae_bound hnonneg hgradient).trans_lt ?_
  simpa [B, S] using hbound

/-- On shape-regular meshes in positive dimension, of fixed open domain, positive degree and
vanishing mesh size,
every element of H¹₀ admits Lagrange approximants of arbitrarily small gradient error in L²
on all sufficiently fine meshes. -/
theorem eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_lt {k : ℕ} (hk : 0 < k)
    (T : ℕ → SimplicialMesh d) (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n => (T n).meshSize) atTop (𝓝 0))
    (u : W1p0 volume Ω 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ v ∈ (T n).lagrangeSubmoduleW1p0 k Ω 2,
      ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ < ε := by
  obtain ⟨φ, hφ⟩ := mem_w1p0Submodule_iff_exists_seq_tendsto.mp u.property
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ (ε / 2) (by positivity)
  have hclose : ‖(u : W1p volume Ω 2) - W1p.ofTestFunctionₗ volume Ω 2 (φ N)‖ < ε / 2 := by
    simpa only [dist_comm (W1p.ofTestFunctionₗ volume Ω 2 (φ N)), dist_eq_norm]
      using hN N le_rfl
  filter_upwards [eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_test_lt
    hk T hT hσ hh (φ N) (half_pos hε)] with n hn
  obtain ⟨v, hv, hvε⟩ := hn
  refine ⟨v, hv, ?_⟩
  calc
    _ ≤ ‖W1p.gradient ((u : W1p volume Ω 2) - W1p.ofTestFunctionₗ volume Ω 2 (φ N))‖ +
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ N) - (v : W1p volume Ω 2))‖ := by
      simp only [map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((W1p.norm_gradient_le _).trans_lt hclose) hvε
    _ = ε := by ring

end TauCeti
