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
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Thickening

import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# Zero-boundary and mean-zero approximation by Lagrange elements

On meshes with sufficiently small diameter, the nodal interpolant of a compactly supported
function vanishes on the mesh frontier. This gives conforming zero-boundary approximants to
test functions, as needed for convergence of the Dirichlet Galerkin method.

For `1 ≤ p < ∞` and `s ≤ k`, a function in `W^{s+1,p}(Ω)` with zero boundary values
admits a degree-`k` Lagrange approximant with gradient error bounded by `C h^s |u|_{s+1,p}`.
The constant depends only on the dimension, degree, exponent and shape bound. It works
on every domain for meshes with connected stars satisfying that bound. For positive degree,
Scott–Zhang interpolation preserves the boundary condition and summing the local gradient
estimates gives the global bound. At degree zero the zero function suffices. For positive degree
the same approximant has error at most `C h^(s+1) |u|_{s+1,p}` in `Lᵖ`. In particular every function
in `W₀^{1,p}(Ω)` has an approximant with error at most `C h ‖∇u‖` in `Lᵖ` and `C ‖∇u‖` in the
gradient, which is the approximation property of coarse spaces in domain decomposition methods. If
the `Lᵖ` error on each cell is divided by the diameter of that cell, the ℓᵖ sum over the cells is at
most `C ‖∇u‖`
(`TauCeti.SimplicialMesh.exists_lagrangeSubmoduleW1p0_sum_norm_value_sub_div_cellDiam_rpow_le`).

The gradient bound extends to finite families with the product ℓᵖ norm. For mean-zero L² data,
subtracting the mean of the Scott–Zhang interpolant preserves the degree and does not increase
the L² error.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Corollary 19.8.
* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, Section 4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, (4.8.7)–(4.8.16), pp. 122–123.
-/

public section

open Set Metric TopologicalSpace MeasureTheory Filter Affine
open scoped ENNReal Distributions Gradient Topology

namespace TauCeti
namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)
  {k : ℕ} {f v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- If a positive-degree Lagrange function interpolates data whose support has closed
mesh-size thickening contained in the open mesh domain, it vanishes on the mesh frontier. -/
theorem eqOn_zero_frontier_of_cthickening_support_subset (hk : 0 < k) (hv : v ∈ M.lagrangeSpace k)
    (hnode : EqOn v f (M.globalNodes k))
    (hs : cthickening M.meshSize (Function.support f) ⊆ M.domainOpens) :
    EqOn v 0 (frontier M.domain) := by
  intro x hx
  have hx' : x ∈ M.domain := M.isClosed_domain.closure_eq ▸ hx.1
  obtain ⟨i, hi⟩ := M.mem_domain.mp hx'
  have hcell : EqOn v 0 (M.globalNodes k ∩ convexHull ℝ (range (M.cell i).points)) := by
    rw [Affine.Simplex.convexHull_eq_closedInterior, M.globalNodes_inter_closedInterior k hk i]
    rintro _ ⟨α, rfl⟩
    rw [hnode (M.range_node_subset_globalNodes k i (mem_range_self α))]
    by_contra hne
    have hdist : dist x ((M.cell i).node k α) ≤ M.meshSize :=
      ((M.cell i).dist_le_cellDiam hi ((M.cell i).node_mem_closedInterior hk α)).trans
        (by rw [Affine.Simplex.cellDiam_def]; exact M.diam_le_meshSize i)
    exact hx.2 (M.coe_domainOpens ▸ hs
      (mem_cthickening_of_dist_le _ _ _ _ hne hdist))
  exact M.eqOn_convexHull_of_eqOn_globalNodes hk hv (zero_mem _) i subset_rfl hcell
    (by simpa only [Affine.Simplex.convexHull_eq_closedInterior] using hi)

/-- On the open cell, the classical gradient error of a Lagrange function relative to a
continuously differentiable function is bounded pointwise by the first-order Sobolev seminorm
at exponent infinity of any representative of their local difference. -/
theorem norm_gradient_sub_le_cell_seminorm {r : ℕ} (hr : 1 ≤ r)
    (hv : v ∈ M.lagrangeSpace k) (i : Fin M.numCells)
    (hf : ContDiffOn ℝ 1 f (M.cell i).cellOpen)
    (e : Wkp volume (M.cell i).cellOpen ∞ r)
    (he : ⇑(Wkp.value r e) =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f - v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell i).cellOpen) :
    ‖∇ f x - ∇ v x‖ ≤ Wkp.seminorm r 1 hr e := by
  let K := M.cell i
  let q := M.cellPolynomial k i ⟨v, hv⟩
  have hq := M.eqOn_cellPolynomial k ⟨v, hv⟩ i
  -- On the open cell the Lagrange function agrees locally with its polynomial.
  have heq : ⇑(Wkp.value r e) =ᵐ[volume.restrict (K.cellOpen : Set _)] f - q := by
    filter_upwards [he, ae_restrict_mem K.cellOpen.isOpen.measurableSet] with y hy hyK
    have hqy : v y = (q : EuclideanSpace ℝ (Fin d) → ℝ) y :=
      hq (K.cellOpen_subset_closedInterior hyK)
    simpa only [Pi.sub_apply, hqy] using hy
  have hqdiff := contDiff_of_mem_polynomialsDegLE q.property (n := 1)
  have hgrad : ∇ v x = ∇ (q : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    Filter.EventuallyEq.gradient_eq (by
      filter_upwards [K.cellOpen.isOpen.mem_nhds hx] with y hy
      exact hq (K.cellOpen_subset_closedInterior hy))
  have hfd : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by decide) x hx).differentiableAt (K.cellOpen.isOpen.mem_nhds hx)
  have hpoint := Wkp.norm_iteratedFDeriv_le_seminorm_exponent_top_of_contDiffOn
    hr e (hf.sub hqdiff.contDiffOn) heq hx
  have hsub := gradient_sub hfd (hqdiff.differentiable (by decide) x)
  simp only [Pi.sub_def] at hsub
  rw [norm_iteratedFDeriv_one, ← norm_gradient_eq_norm_fderiv, hsub, ← hgrad] at hpoint
  exact hpoint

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
  have herror := hCK M u (φ : EuclideanSpace ℝ (Fin d) → ℝ) v
    φ.continuous.continuousOn (Wkp.value_ofTestFunctionₗ_ae 2 φ) hv hn
  rw [M.ae_restrict_domainOpens_iff]
  intro i
  let K := M.cell i
  obtain ⟨e, he, heb⟩ := herror i (hM i)
  -- The closed cell and its topological interior carry the same restricted volume.
  rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen]
  filter_upwards [ae_restrict_mem K.cellOpen.isOpen.measurableSet] with x hx
  have hφ : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff.of_le (by simp)
  refine (M.norm_gradient_sub_le_cell_seminorm (by decide) hv i hφ.contDiffOn e he hx).trans
    (heb.trans ?_)
  simp only [Nat.reduceSubDiff, pow_one]
  gcongr
  · exact mul_nonneg hC M.meshSize_nonneg
  · rw [K.cellDiam_def]
    exact M.diam_le_meshSize i
  · exact Wkp.seminorm_restrictL_le (M.cellOpen_le_domainOpens i) le_rfl u

end SimplicialMesh

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a shape-regular mesh sequence in positive dimension and of positive degree, with fixed
open domain and mesh sizes tending to zero, every test function admits zero-boundary Lagrange
approximants with arbitrarily small gradient error in Lᵖ on all sufficiently fine meshes,
for every finite exponent p ≥ 1. -/
theorem eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_test_lt {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℕ} (hk : 0 < k)
    (T : ℕ → SimplicialMesh d) (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n => (T n).meshSize) atTop (𝓝 0))
    (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ v ∈ (T n).lagrangeSubmoduleW1p0 k Ω p,
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω p φ - (v : W1p volume Ω p))‖ < ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    Ω.isOpen φ.tsupport_subset
  obtain ⟨C, hC, hCM⟩ := SimplicialMesh.exists_ae_norm_gradient_sub_le_mul_meshSize (d := d) σ hk
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← hT 0]; infer_instance
  let B := (measureUnivNNReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ℝ) ^ p.toReal⁻¹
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
    (T : ℕ → SimplicialMesh d) (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n => (T n).meshSize) atTop (𝓝 0))
    (u : W1p0 volume Ω p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ v ∈ (T n).lagrangeSubmoduleW1p0 k Ω p,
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

/-- In positive dimension, for `1 ≤ p < ∞`, positive degree `k` and shape bound `σ`, there is a
constant `C ≥ 0` depending only on `d, k, p, σ`. It applies on every domain `Ω` to every simplicial
mesh of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell. For every `s ≤ k` and
`w ∈ W^{s+1,p}(Ω)` with first-order part `u ∈ W₀^{1,p}(Ω)`, some zero-boundary Lagrange function `v`
of degree `k` satisfies both `‖u - v‖_{Lᵖ} ≤ C h^(s+1) |w|_{s+1,p}` and
`‖∇(u - v)‖_{Lᵖ} ≤ C h^s |w|_{s+1,p}`, where `h` is the mesh size. -/
theorem exists_lagrangeSubmoduleW1p0_norm_value_sub_le_and_norm_gradient_sub_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℕ} (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (M : SimplicialMesh d),
      M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s ≤ k, ∀ (w : Wkp volume Ω p (s + 1)) (u : W1p0 volume Ω p),
        Wkp.firstOrder s w = (u : W1p volume Ω p) →
        ∃ v ∈ M.lagrangeSubmoduleW1p0 k Ω p,
          ‖W1p.value ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ ≤
            C * M.meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl w ∧
          ‖W1p.gradient ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ ≤
            C * M.meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨C, hC, hI⟩ := SimplicialMesh.exists_scottZhang (n := n) hp hk σ
    refine ⟨C ^ p.toReal⁻¹, Real.rpow_nonneg hC _, fun {Ω} M hΩ hσ hM s hs w u hw ↦ ?_⟩
    subst Ω
    obtain ⟨I, hmem, _, hzero, herr⟩ := hI M hσ hM
    refine ⟨⟨I (u : W1p volume M.domainOpens p), hzero _ u.property⟩,
      M.mem_lagrangeSubmoduleW1p0_iff.mpr (hmem _), ?_⟩
    let e := Wkp.firstOrder s w - I (Wkp.firstOrder s w)
    simpa only [Subtype.coe_mk, e, hw] using And.intro
      (M.norm_le_mul_meshSize_pow_of_sum_le hp hC w (W1p.value e)
        (fun i ↦ W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) e))
        (fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) e) (herr s hs w).1)
      (M.norm_le_mul_meshSize_pow_of_sum_le hp hC w (W1p.gradient e)
        (fun i ↦ W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) e))
        (fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) e) (herr s hs w).2.1)

/-- **Approximation of `W₀^{1,p}` functions without extra smoothness.** In positive dimension, for
`1 ≤ p < ∞`, positive degree `k` and shape bound `σ` there is `C ≥ 0` such that, on every simplicial
mesh of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell, every `u ∈ W₀^{1,p}(Ω)` has a
zero-boundary Lagrange approximant `v` of degree `k` with `‖u - v‖_{Lᵖ} ≤ C h ‖∇u‖_{Lᵖ}` and
`‖∇(u - v)‖_{Lᵖ} ≤ C ‖∇u‖_{Lᵖ}`. -/
theorem exists_lagrangeSubmoduleW1p0_norm_value_sub_le_mul_norm_gradient {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℕ} (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (M : SimplicialMesh d),
      M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ u : W1p0 volume Ω p, ∃ v ∈ M.lagrangeSubmoduleW1p0 k Ω p,
        ‖W1p.value ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ ≤
          C * M.meshSize * ‖W1p.gradient (u : W1p volume Ω p)‖ ∧
        ‖W1p.gradient ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ ≤
          C * ‖W1p.gradient (u : W1p volume Ω p)‖ := by
  obtain ⟨C, hC, h⟩ :=
    exists_lagrangeSubmoduleW1p0_norm_value_sub_le_and_norm_gradient_sub_le (d := d) hp hk σ
  refine ⟨C, hC, fun {Ω} M hΩ hσ hM u ↦ ?_⟩
  let w : Wkp volume Ω p 1 := (u : W1p volume Ω p)
  have hw : Wkp.firstOrder 0 w = (u : W1p volume Ω p) := Wkp.firstOrder_zero w
  obtain ⟨v, hv, h₀, h₁⟩ := h M hΩ hσ hM 0 k.zero_le w u hw
  rw [Wkp.seminorm_one_apply 0 le_rfl w, hw] at h₀ h₁
  exact ⟨v, hv, by simpa using h₀, by simpa using h₁⟩

/-- **Approximation of `W₀^{1,p}` functions, scaled cell by cell.** In positive dimension, for
`1 ≤ p < ∞`, positive degree `k` and shape bound `σ` there is `C ≥ 0` such that, on every simplicial
mesh of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell, every `u ∈ W₀^{1,p}(Ω)` has a
zero-boundary Lagrange approximant `v` of degree `k` with
`∑_K (‖u - v‖_{Lᵖ(K)} / h_K)^p ≤ C ‖∇u‖_{Lᵖ}^p` and `‖∇(u - v)‖_{Lᵖ}^p ≤ C ‖∇u‖_{Lᵖ}^p`. Unlike the
bound of `‖u - v‖_{Lᵖ}` by `h ‖∇u‖_{Lᵖ}`, the first estimate uses the diameter of each cell, so it
loses nothing on meshes whose cells have very different sizes. -/
theorem exists_lagrangeSubmoduleW1p0_sum_norm_value_sub_div_cellDiam_rpow_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℕ} (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (M : SimplicialMesh d)
      (hΩ : M.domainOpens = Ω),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ u : W1p0 volume Ω p, ∃ v ∈ M.lagrangeSubmoduleW1p0 k Ω p,
        ∑ i, (‖W1p.value (W1p.restrictL ((M.cellOpen_le_domainOpens i).trans hΩ.le)
            ((u : W1p volume Ω p) - (v : W1p volume Ω p)))‖ / (M.cell i).cellDiam) ^ p.toReal ≤
          C * ‖W1p.gradient (u : W1p volume Ω p)‖ ^ p.toReal ∧
        ‖W1p.gradient ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ ^ p.toReal ≤
          C * ‖W1p.gradient (u : W1p volume Ω p)‖ ^ p.toReal := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨C, hC, hI⟩ := SimplicialMesh.exists_scottZhang (n := n) hp hk σ
    refine ⟨C, hC, fun {Ω} M hΩ hσ hM u ↦ ?_⟩
    subst Ω
    obtain ⟨I, hmem, _, hzero, herr⟩ := hI M hσ hM
    refine ⟨⟨I (u : W1p volume M.domainOpens p), hzero _ u.property⟩,
      M.mem_lagrangeSubmoduleW1p0_iff.mpr (hmem _), ?_⟩
    let w : Wkp volume M.domainOpens p 1 := (u : W1p volume M.domainOpens p)
    have hw : Wkp.firstOrder 0 w = (u : W1p volume M.domainOpens p) := Wkp.firstOrder_zero w
    have hsum := M.seminorm_rpow_eq_sum_restrictL hp le_rfl w
    rw [Wkp.seminorm_one_apply 0 le_rfl w, hw] at hsum
    have h := (herr 0 k.zero_le w).2
    simp only [pow_zero, one_mul] at h
    rw [hw, ← hsum] at h
    refine ⟨h.2, le_of_eq_of_le ?_ h.1⟩
    exact M.norm_rpow_eq_sum_of_ae_eq (zero_lt_one.trans_le Fact.out).ne' hp _ _
      fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) _

/-- In positive dimension, for `1 ≤ p < ∞`, degree `k` and shape bound `σ`, there is a
constant `C ≥ 0` depending only on `d, k, p, σ`. It applies on every domain `Ω` to
every simplicial mesh of `Ω` with connected stars and
`h_K ≤ σ ρ_K` on each cell. For every `s ≤ k` and `w ∈ W^{s+1,p}(Ω)` with first-order
part `u ∈ W₀^{1,p}(Ω)`, some zero-boundary Lagrange function `v` of degree `k` satisfies
`‖∇(u - v)‖_{Lᵖ} ≤ C h^s |w|_{s+1,p}`, where `h` is the mesh size. -/
theorem exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (M : SimplicialMesh d),
      M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s ≤ k, ∀ (w : Wkp volume Ω p (s + 1)) (u : W1p0 volume Ω p),
        Wkp.firstOrder s w = (u : W1p volume Ω p) →
        ∃ v ∈ M.lagrangeSubmoduleW1p0 k Ω p,
          ‖W1p.gradient ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ ≤
            C * M.meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun {Ω} M _ _ _ s hs w u hw ↦
      ⟨0, Submodule.zero_mem _, ?_⟩⟩
    obtain rfl := Nat.eq_zero_of_le_zero hs
    simp only [Submodule.coe_zero, sub_zero, pow_zero, one_mul]
    rw [Wkp.seminorm_one_apply 0 le_rfl w, hw]
  | succ k =>
    obtain ⟨C, hC, h⟩ := exists_lagrangeSubmoduleW1p0_norm_value_sub_le_and_norm_gradient_sub_le
      (d := d) hp k.succ_pos σ
    exact ⟨C, hC, fun M hΩ hσ hM s hs w u hw ↦
      (h M hΩ hσ hM s hs w u hw).imp fun _ hv ↦ ⟨hv.1, hv.2.2⟩⟩

/-- **Vector-valued Dirichlet approximation.** For `1 ≤ p < ∞` on meshes with shape bound
`σ` and facet-connected stars at every point, a finite family of zero-boundary functions
in `W^{s+1,p}` admits degree-`k` Dirichlet Lagrange approximants for `s ≤ k`. The scalar
gradient error bound holds with the ℓᵖ norm on both the component Lᵖ errors and the
component seminorms. -/
theorem exists_lagrangeSubmoduleW1p0_norm_piLp_gradient_sub_le {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (M : SimplicialMesh d),
      M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s ≤ k, ∀ (w : ι → Wkp volume Ω p (s + 1)) (u : ι → W1p0 volume Ω p),
        (∀ i, Wkp.firstOrder s (w i) = (u i : W1p volume Ω p)) →
        ∃ v : ι → W1p0 volume Ω p, (∀ i, v i ∈ M.lagrangeSubmoduleW1p0 k Ω p) ∧
          ‖WithLp.toLp p (fun i ↦ W1p.gradient (u i : W1p volume Ω p)) -
            WithLp.toLp p (fun i ↦ W1p.gradient (v i : W1p volume Ω p))‖ ≤
            C * M.meshSize ^ s *
              ‖WithLp.toLp p (fun i ↦ Wkp.seminorm (s + 1) (s + 1) le_rfl (w i))‖ := by
  obtain ⟨C, hC, h⟩ := exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le
    (d := d) hp k σ
  refine ⟨C, hC, fun {Ω} M hΩ hσ hM s hs w u hw ↦ ?_⟩
  choose v hv he using fun i ↦ h M hΩ hσ hM s hs (w i) (u i) (hw i)
  refine ⟨v, hv, ?_⟩
  refine PiLp.norm_le_mul_of_forall_norm_le_mul fun i ↦ ?_
  simp only [PiLp.sub_apply]
  rw [← map_sub,
    Real.norm_of_nonneg (apply_nonneg (Wkp.seminorm (s + 1) (s + 1) le_rfl) (w i))]
  exact he i

/-- **Mean-zero pressure approximation.** A mean-zero pressure in `H^{s+1}` admits a
mean-zero continuous Lagrange approximant of degree `k ≥ max 1 s` with L² error of
order `s+1`. The constant is uniform over domains and meshes with the given shape
bound and facet-connected stars at every point. -/
theorem exists_lagrangeSubmoduleW1p_integral_eq_zero_norm_value_sub_le
    {k : ℕ} (hk : 0 < k) (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s ≤ k, ∀ p : Wkp volume M.domainOpens 2 (s + 1),
        (∫ x in M.domainOpens, Wkp.value (s + 1) p x) = 0 →
        ∃ q ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2,
          (∫ x in M.domainOpens, W1p.value q x) = 0 ∧
          ‖Wkp.value (s + 1) p - W1p.value q‖ ≤
            C * M.meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl p := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨C, hC, hI⟩ := SimplicialMesh.exists_scottZhang (n := n) (p := 2) (by norm_num) hk σ
    refine ⟨C ^ (2 : ENNReal).toReal⁻¹, Real.rpow_nonneg hC _, fun M hσ hM s hs p hp ↦ ?_⟩
    obtain ⟨I, hmem, _, _, herr⟩ := hI M hσ hM
    let r := I (Wkp.firstOrder s p)
    let ν := volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1))))
    let c := ⨍ x, W1p.value r x ∂ν
    let Z : Submodule ℝ (Lp ℝ 2 ν) := ν.meanZeroL2 ℝ
    have hc : W1p.const c ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2 := by
      let a : polynomialsDegLE (Fin (n + 1)) k := ⟨_, const_mem_polynomialsDegLE _ k c⟩
      refine M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨_, (M.lagrangeOfPolynomial k a).property,
        (W1p.value_const_ae c).trans ?_⟩
      filter_upwards [ae_restrict_mem M.domainOpens.isOpen.measurableSet] with x hx
      exact (M.eqOn_lagrangeOfPolynomial k a (M.domainOpens_subset_domain hx)).symm
    refine ⟨r - W1p.const c, Submodule.sub_mem _ (hmem _) hc, ?_⟩
    rw [map_sub, W1p.value_const, ← Measure.starProjection_meanZeroL2_eq_sub_const_average
      (𝕜 := ℝ) (W1p.value r)]
    refine ⟨Measure.mem_meanZeroL2_iff.mp (Z.starProjection_apply_mem _), ?_⟩
    have hz : Z.starProjection (Wkp.value (s + 1) p) = Wkp.value (s + 1) p :=
      Submodule.starProjection_eq_self_iff.mpr (Measure.mem_meanZeroL2_iff.mpr hp)
    have hl := Z.norm_starProjection_apply_le (Wkp.value (s + 1) p - W1p.value r)
    rw [map_sub, hz] at hl
    refine hl.trans ?_
    let e := Wkp.firstOrder s p - r
    simpa only [e, map_sub, Wkp.value_firstOrder] using
      M.norm_le_mul_meshSize_pow_of_sum_le (by norm_num) hC p (W1p.value e)
        (fun i ↦ W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) e))
        (fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) e) (herr s hs p).1

end TauCeti
