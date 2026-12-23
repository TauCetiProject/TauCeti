/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Convex.Topology
import TauCeti.Geometry.Euclidean.Altitude
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Residual.Bubble
import TauCeti.NumericalAnalysis.FiniteElement.Residual.Representation
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Local efficiency of the residual error indicator

Let `u` be a weak solution of `-div (A ∇u) = f` on the domain of a shape-regular simplicial mesh of
dimension `d ≥ 2`, with a bounded coefficient `A` that is constant on each cell, and let `u_h` be
any function in `H¹` that is a polynomial of degree at most `k` on each cell. The residual
indicator of `u_h` is then bounded by the error on the facet patch `ω_K` of the cell, up to data
oscillation:

`η_K² ≤ C ∑_{K' ∈ ω_K} (‖∇(u - u_h)‖²_{L²(K')} + |K'|^(2/d) osc_{k-1}(f, K')²)`.

So the indicator is large only where the error or the oscillation of the data is large.

The proof is Verfürth's. The residual representation of the error is tested with bubble functions.
The bubble function of a cell isolates the residual in that cell, and an inverse estimate bounds its
gradient. The bubble function of an interior facet isolates the flux jump there, up to the residuals
of the two adjacent cells, which are already bounded.

The hypothesis `d ≥ 2` is needed. In dimension one the two cells at a node may have very different
lengths although every interval is shape-regular. On the cells `[-1, 0]` and `[0, ε]` with `A = 1`,
`f = 0` and `u = 0`, let `u_h` be the hat function with `u_h(0) = 1`. The jump of `u_h'` at `0` is
`1 + 1/ε`, so the squared indicator of `[-1, 0]` is `(1 + 1/ε)²`, but `∫ |u_h'|² = 1 + 1/ε`. For
`d ≥ 2` neighbouring cells share an edge and hence have comparable diameters.

## Main results

* `TauCeti.SimplicialMesh.exists_residualIndicatorSq_le`: local efficiency for functions in `H¹`
  that satisfy the weak equation, without boundary conditions and without ellipticity;
* `TauCeti.SimplicialMesh.exists_residual_efficiency`: local efficiency for the weak solution of the
  Dirichlet problem of a uniformly elliptic operator.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Theorem 34.19.
* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Theorem 1.5.
-/

public section

open MeasureTheory MvPolynomial Set TopologicalSpace TauCeti.PDE
open scoped Gradient RealInnerProductSpace Matrix

namespace TauCeti.SimplicialMesh

variable {d : ℕ}

/-! ### Auxiliary estimates -/

/-- Cauchy–Schwarz for a function dominated by a square-integrable one. -/
private theorem abs_setIntegral_le_mul_sqrt {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) {g : α → G}
    (hg : MemLp g 2 (μ.restrict s)) {φ : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ.restrict s, |φ x| ≤ c * ‖g x‖) :
    |∫ x in s, φ x ∂μ| ≤ c * (√(μ.real s) * √(∫ x in s, ‖g x‖ ^ 2 ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : Integrable g (μ.restrict s) := hg.integrable one_le_two
  calc |∫ x in s, φ x ∂μ| ≤ ∫ x in s, c * ‖g x‖ ∂μ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le (hint.norm.const_mul c) h)
    _ = c * ∫ x in s, ‖g x‖ ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_norm_le_sqrt_mul_sqrt hs subset_rfl
        ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)) hc

/-- If `s² ≤ s t` with `s ≥ 0`, then `s² ≤ t²`. -/
private theorem sq_le_sq_of_sq_le_mul {s t : ℝ} (hs : 0 ≤ s) (h : s ^ 2 ≤ s * t) :
    s ^ 2 ≤ t ^ 2 := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using sq_nonneg t
  · exact pow_le_pow_left₀ hs.le (le_of_mul_le_mul_left (by rwa [← sq]) hs) 2

/-- A continuous function attains the maximum of its absolute value on a closed simplex. -/
private theorem exists_forall_abs_le {n : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) n) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) :
    ∃ x ∈ K.closedInterior, ∀ y ∈ K.closedInterior, |g y| ≤ |g x| :=
  K.isCompact_closedInterior.exists_isMaxOn ⟨_, K.point_mem_closedInterior 0⟩
    hg.abs.continuousOn

/-- The square integral of a function over a set is at most its maximum times the measure. -/
private theorem setIntegral_sq_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hμ : μ s ≠ ⊤) {g : α → ℝ} {b : ℝ}
    (hg : IntegrableOn (fun x ↦ g x ^ 2) s μ) (h : ∀ x ∈ s, |g x| ≤ b) :
    ∫ x in s, g x ^ 2 ∂μ ≤ b ^ 2 * μ.real s := by
  calc _ ≤ ∫ _ in s, b ^ 2 ∂μ := setIntegral_mono_on hg (integrableOn_const hμ) hs fun x hx ↦
        sq_le_sq' (by linarith [abs_le.1 (h x hx)]) (abs_le.1 (h x hx)).2
    _ = _ := by simp [mul_comm]

/-- An integral over a closed simplex against a function vanishing there is zero. -/
private theorem setIntegral_mul_eq_zero {n : ℕ} {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) n}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : EqOn v 0 K.closedInterior) :
    ∫ x in K.closedInterior, g x * v x ∂μ = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hv hx]

variable [NeZero d]

/-! ### Testing the residual -/

/-- The data of the local efficiency estimate. -/
private structure Setting (σ Lam : ℝ) (k : ℕ) (M : SimplicialMesh d)
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
    (u uh : W1p volume M.domainOpens 2) : Prop where
  two_le : 2 ≤ d
  shape : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball
  bound : ∀ i, ∀ η ξ : EuclideanSpace ℝ (Fin d), |η ⬝ᵥ (D i *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖
  coeff : ∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i
  weak : ∀ w : W1p0 volume M.domainOpens 2,
    energyFormH1 a 0 0 u (w : W1p volume M.domainOpens 2) = dirichletForcing f w
  degree : ∀ i, (q i).totalDegree ≤ k
  value : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
    polynomialEvalₗ (Fin d) (q i)

/-- The residual `f + div (D ∇q)` of a cell. -/
private noncomputable def cellResidual {M : SimplicialMesh d}
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x

variable {σ Lam : ℝ} {k : ℕ} {M : SimplicialMesh d}
  {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ} {q : Fin M.numCells → MvPolynomial (Fin d) ℝ}
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
  {u uh : W1p volume M.domainOpens 2}

omit [NeZero d] in
private theorem memLp_two_of_continuous (i : Fin M.numCells) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) : MemLp g 2 (volume.restrict (M.cell i).closedInterior) := by
  simpa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    (M.cell i).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior hg.continuousOn 2

omit [NeZero d] in
private theorem memLp_two_load (f : Lp ℝ 2 (volume.restrict
    (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) (i : Fin M.numCells) :
    MemLp f 2 (volume.restrict (M.cell i).closedInterior) :=
  (Lp.memLp f).mono_measure (M.restrict_closedInterior_le_restrict_domainOpens i)

omit [NeZero d] in
private theorem memLp_two_lagrange {m : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ M.lagrangeSpace m) (i : Fin M.numCells) :
    MemLp v 2 (volume.restrict (M.cell i).closedInterior) := by
  simpa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    (M.cell i).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      ((M.continuousOn_of_mem_lagrangeSpace m hv).mono (M.closedInterior_subset_domain i)) 2

omit [NeZero d] in
/-- Cauchy–Schwarz on a cell against a bounded function. -/
private theorem abs_setIntegral_mul_le (i : Fin M.numCells) {g v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 (volume.restrict (M.cell i).closedInterior)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ (M.cell i).closedInterior, |v x| ≤ B) :
    |∫ x in (M.cell i).closedInterior, g x * v x| ≤
      B * (√(volume.real (M.cell i).closedInterior) *
        √(∫ x in (M.cell i).closedInterior, g x ^ 2)) := by
  have h := abs_setIntegral_le_mul_sqrt (φ := fun x ↦ g x * v x)
    (M.cell i).isCompact_closedInterior.measure_lt_top.ne hg hB0 ?_
  · simpa only [Real.norm_eq_abs, sq_abs] using h
  · filter_upwards [ae_restrict_mem (M.cell i).isClosed_closedInterior.measurableSet] with x hx
    rw [abs_mul, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg _)

omit [NeZero d] in
private theorem memLp_two_cellResidual (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells) :
    MemLp (cellResidual D q f i) 2 (volume.restrict (M.cell i).closedInterior) :=
  (memLp_two_load f i).add
    (memLp_two_of_continuous i (contDiff_polynomialEvalₗ (n := 0) _).continuous)

/-- **Testing the residual.** Against a Lagrange function `v` that vanishes on the frontier and
outside the cells of `S`, the residual is bounded by the energy of the error on these cells. -/
private theorem Setting.abs_residual_le (H : Setting σ Lam k M D q a f u uh) {m : ℕ} {C B : ℝ}
    (hC : ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) m, ∀ B : ℝ,
        (∀ x ∈ K.closedInterior, |v x| ≤ B) →
        ∀ x ∈ K.closedInterior, ‖∇ v x‖ ≤ C * (K.cellDiam⁻¹ * B))
    (hLam : 0 ≤ Lam) (hC0 : 0 ≤ C) (hB0 : 0 ≤ B)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace m)
    (hv0 : EqOn v 0 (frontier M.domain)) (S : Finset (Fin M.numCells))
    (hS : ∀ j ∉ S, EqOn v 0 (M.cell j).closedInterior)
    (hB : ∀ j, ∀ x ∈ (M.cell j).closedInterior, |v x| ≤ B) :
    |(∑ j ∈ S, ∫ x in (M.cell j).closedInterior, cellResidual D q f j x * v x) -
        2⁻¹ * ∑ i, ∑ b, ∫ x in ((M.cell i).faceOpposite b).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b) x * v x ∂μHE[d - 1]| ≤
      ∑ j ∈ S, Lam * (C * ((M.cell j).cellDiam⁻¹ * B)) *
        (√(volume.real (M.cell j).closedInterior) *
          √(∫ x in (M.cell j).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2)) := by
  obtain ⟨w, hw, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace (p := 2) (by simp) hv hv0
  have hrep := M.energyFormH1_sub_eq_sum_residual H.two_le H.coeff H.weak H.value hv hv0 hw
  have hcell (j : Fin M.numCells) : ∃ g ∈ polynomialsDegLE (Fin d) m,
      EqOn v g (M.cell j).closedInterior ∧
      W1p.gradient (w : W1p volume M.domainOpens 2) =ᵐ[
        volume.restrict (M.cell j).closedInterior] ∇ g := by
    obtain ⟨g, hg, hvg⟩ := (M.mem_lagrangeSpace_iff.1 hv).2 j
    refine ⟨g, hg, hvg, M.gradient_ae_eq_of_value_ae_eq j
      (contDiff_of_mem_polynomialsDegLE hg) ?_⟩
    filter_upwards [M.ae_restrict_closedInterior hw j,
      ae_restrict_mem (M.cell j).isClosed_closedInterior.measurableSet] with x hx hxK
    exact hx.trans (hvg hxK)
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_] at hrep
  swap
  · exact setIntegral_mul_eq_zero _ (hS j hj)
  refine (congrArg abs hrep.symm).trans_le ?_
  rw [M.energyFormH1_eq_sum_setIntegral H.coeff,
    ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    obtain ⟨g, hg, hvg, hgw⟩ := hcell j
    have hh := (M.cell j).cellDiam_pos
    refine abs_setIntegral_le_mul_sqrt (M.cell j).isCompact_closedInterior.measure_lt_top.ne
      ((Lp.memLp (W1p.gradient (u - uh))).mono_measure
        (M.restrict_closedInterior_le_restrict_domainOpens j)) (by positivity) ?_
    filter_upwards [hgw, ae_restrict_mem (M.cell j).isClosed_closedInterior.measurableSet]
      with x hx hxK
    refine (H.bound j _ _).trans ?_
    rw [hx]
    gcongr
    exact hC _ (H.shape j) g hg B (fun y hy ↦ hvg hy ▸ hB j y hy) x hxK
  · obtain ⟨g, hg, hvg, hgw⟩ := hcell j
    have hg0 : ∀ y ∈ (M.cell j).closedInterior, |g y| ≤ 0 := fun y hy ↦ by
      simp [← hvg hy, hS j hj hy]
    refine (integral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
    filter_upwards [hgw, ae_restrict_mem (M.cell j).isClosed_closedInterior.measurableSet]
      with x hx hxK
    have h0 : ∇ g x = 0 := norm_le_zero_iff.1 (by simpa using hC _ (H.shape j) g hg 0 hg0 x hxK)
    rw [hx, h0]
    simp

/-! ### The interior residual -/

/-- A cell whose vertices are vertices of the cell `j` is the cell `j`. -/
private theorem eq_of_range_points_subset {i j : Fin M.numCells}
    (h : range (M.cell i).points ⊆ range (M.cell j).points) : i = j := by
  by_contra hij
  have hv : M.cellVertices i = M.cellVertices j :=
    Finset.eq_of_subset_of_card_le (by rwa [← Finset.coe_subset, coe_cellVertices,
      coe_cellVertices]) (by simp)
  have hr : range (M.cell i).points = range (M.cell j).points := by
    rw [← coe_cellVertices, hv, coe_cellVertices]
  have hK : (M.cell i).closedInterior = (M.cell j).closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior, hr,
      Affine.Simplex.convexHull_eq_closedInterior]
  have hd : Disjoint (M.cell i).interior (M.cell j).interior := M.disjoint_interior hij
  rw [← (M.cell i).coe_cellOpen_eq_interior (M.affineSpan_cell_eq_top i),
    ← (M.cell j).coe_cellOpen_eq_interior (M.affineSpan_cell_eq_top j),
    Affine.Simplex.coe_cellOpen, Affine.Simplex.coe_cellOpen, hK, disjoint_self] at hd
  exact ((M.cell j).interior_closedInterior_nonempty finrank_euclideanSpace_fin).ne_empty hd

/-- A function vanishing on the boundary facets vanishes on the frontier of the mesh domain. -/
private theorem eqOn_zero_frontier {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ i b, M.IsBoundaryFacet i b → EqOn v 0 ((M.cell i).faceOpposite b).closedInterior) :
    EqOn v 0 (frontier M.domain) := fun x hx ↦ by
  simp only [frontier_domain_eq_iUnion, mem_iUnion] at hx
  obtain ⟨i, b, hb, hx⟩ := hx
  exact h i b hb hx

/-- A function vanishing on every face that does not contain the cell `i` vanishes on all other
cells and on all facets. -/
private theorem eqOn_zero_of_cell_bubble {i : Fin M.numCells} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv0 : ∀ j, ∀ t ⊆ range (M.cell j).points, ¬range (M.cell i).points ⊆ t →
      EqOn v 0 (convexHull ℝ t)) :
    (∀ j ∉ ({i} : Finset (Fin M.numCells)), EqOn v 0 (M.cell j).closedInterior) ∧
      ∀ j b, EqOn v 0 ((M.cell j).faceOpposite b).closedInterior := by
  refine ⟨fun j hj ↦ ?_, fun j b ↦ ?_⟩
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact hv0 j _ subset_rfl fun h ↦ hj (by simp [eq_of_range_points_subset h])
  · rw [← Affine.Simplex.convexHull_eq_closedInterior, Affine.Simplex.range_faceOpposite_points]
    refine hv0 j _ (image_subset_range _ _) fun h ↦ ?_
    obtain rfl := eq_of_range_points_subset (h.trans (image_subset_range _ _))
    obtain ⟨c, hc, hcb⟩ := h ⟨b, rfl⟩
    exact hc ((M.cell i).independent.injective hcb)

omit [NeZero d] in
/-- The divergence of the flux of a polynomial of degree at most `k` has degree at most `k - 1`. -/
private theorem polynomialEvalₗ_polyDivergence_polyFlux_mem (B : Matrix (Fin d) (Fin d) ℝ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ k) :
    polynomialEvalₗ (Fin d) (polyDivergence (polyFlux B p)) ∈ polynomialsDegLE (Fin d) (k - 1) := by
  rw [polynomialEvalₗ_mem_polynomialsDegLE_iff, ← mem_restrictTotalDegree]
  refine map_polyDivergence_polyFieldsTotalDegreeLE _ ⟨_, map_polyFlux_restrictTotalDegree B _
    ⟨p, (mem_restrictTotalDegree _ _ _).2 (by omega), rfl⟩, rfl⟩

/-- Testing the residual of a cell with the bubble function of the cell. -/
private theorem exists_setting_test_cell (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C κ : ℝ, ∀ {M : SimplicialMesh d} {D q a f}
      {u uh : W1p volume M.domainOpens 2}, Setting σ Lam k M D q a f u uh →
      ∀ i, ∀ p ∈ polynomialsDegLE (Fin d) (k - 1), ∃ b : ℝ, 0 ≤ b ∧
        (∀ x ∈ (M.cell i).closedInterior,
          |p x + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x| ≤ b) ∧
        b ^ 2 * volume.real (M.cell i).closedInterior ≤
          (b * √(volume.real (M.cell i).closedInterior)) * (C ^ 2 * (κ * (M.cell i).cellDiam⁻¹ *
            √(∫ x in (M.cell i).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2) +
              √(∫ x in (M.cell i).closedInterior, (f x - p x) ^ 2))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_mem_lagrangeSpace_bubble d (k - 1) d
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_gradient_le d (d + 1 + (k - 1)) σ
  refine ⟨C₁, Lam * C₂, fun {M D q a f u uh} H i p hp ↦ ?_⟩
  set K := M.cell i
  set r := p + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i)))
  have hr : r ∈ polynomialsDegLE (Fin d) (k - 1) :=
    add_mem hp (polynomialEvalₗ_polyDivergence_polyFlux_mem _ (H.degree i))
  obtain ⟨x₀, hx₀, hmax⟩ := exists_forall_abs_le K
    (contDiff_of_mem_polynomialsDegLE (n := 0) hr).continuous
  have hcard : (Finset.univ : Finset (Fin (d + 1))).card = d + 1 := by simp
  have hface : (K.face hcard).closedInterior = K.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior, Affine.Simplex.range_face_points,
      Finset.coe_univ, image_univ, Affine.Simplex.convexHull_eq_closedInterior]
  obtain ⟨v, hv, hvr, hv0, hvB⟩ := hC₁ M i Finset.univ hcard r hr
  rw [hface, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hvr
  rw [hface] at hvB
  replace hvB := hvB _ hmax
  rw [Finset.coe_univ, image_univ] at hv0
  obtain ⟨hcell, hfacet⟩ := eqOn_zero_of_cell_bubble hv0
  have hfr : EqOn v 0 (frontier M.domain) := eqOn_zero_frontier fun j b _ ↦ hfacet j b
  have htest := H.abs_residual_le hC₂ hLam hC₂0 (mul_nonneg hC₁0 (abs_nonneg (r x₀))) hv hfr {i}
    hcell hvB
  have hzero (j b) : ∫ x in ((M.cell j).faceOpposite b).closedInterior,
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q j b) x * v x ∂μHE[d - 1] = 0 :=
    setIntegral_mul_eq_zero _ (hfacet j b)
  simp only [hzero, Finset.sum_const_zero, mul_zero, sub_zero, Finset.sum_singleton] at htest
  -- The oscillation part of the residual is bounded by Cauchy–Schwarz.
  have hpc : Continuous p := (contDiff_of_mem_polynomialsDegLE (n := 0) hp).continuous
  have hfp : MemLp (fun x ↦ f x - p x) 2 (volume.restrict K.closedInterior) :=
    (memLp_two_load f i).sub (memLp_two_of_continuous i hpc)
  have hosc := abs_setIntegral_mul_le i hfp (mul_nonneg hC₁0 (abs_nonneg (r x₀))) (hvB i)
  have hvK : MemLp v 2 (volume.restrict K.closedInterior) := memLp_two_lagrange hv i
  have hsplit : ∫ x in K.closedInterior, v x * r x =
      (∫ x in K.closedInterior, cellResidual D q f i x * v x) -
        ∫ x in K.closedInterior, (f x - p x) * v x := by
    refine Eq.trans ?_ (integral_sub ((memLp_two_cellResidual (f := f) D q i).integrable_mul hvK)
      (hfp.integrable_mul hvK))
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [cellResidual, r, Pi.add_apply]
    ring
  refine ⟨|r x₀|, abs_nonneg _, hmax, ?_⟩
  rw [sq_abs]
  refine (hvr x₀ hx₀).trans ?_
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub ((le_abs_self _).trans htest)
    (neg_le_of_abs_le hosc)) hC₁0).trans_eq ?_
  ring

/-- The arithmetic of the bound of the interior residual. -/
private theorem interior_arith {C κ h b V N O ρ : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (hV : 0 ≤ V)
    (hN : 0 ≤ N) (hO : 0 ≤ O)
    (hkey : b ^ 2 * V ≤ (b * √V) * (C ^ 2 * (κ * h⁻¹ * √N + √O)))
    (hρ : ρ ≤ 2 * (b ^ 2 * V) + 2 * O) :
    h ^ 2 * ρ ≤ (4 * C ^ 4 * κ ^ 2 + 4 * C ^ 4 + 2) * (N + h ^ 2 * O) := by
  have hs := sq_le_sq_of_sq_le_mul (s := b * √V) (by positivity) (by
    rwa [mul_pow, Real.sq_sqrt hV])
  rw [mul_pow b, Real.sq_sqrt hV] at hs
  have ht : h ^ 2 * (C ^ 2 * (κ * h⁻¹ * √N + √O)) ^ 2 ≤
      2 * C ^ 4 * (κ ^ 2 * N + h ^ 2 * O) := by
    have h1 : h ^ 2 * (C ^ 2 * (κ * h⁻¹ * √N + √O)) ^ 2 =
        C ^ 4 * (κ * √N + h * √O) ^ 2 := by field_simp
    have h2 := add_sq_le (a := κ * √N) (b := h * √O)
    rw [mul_pow, mul_pow, Real.sq_sqrt hN, Real.sq_sqrt hO] at h2
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C ^ 4)]
  have h3 := mul_le_mul_of_nonneg_left hρ (sq_nonneg h)
  have h4 := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
  have e1 : 0 ≤ C ^ 4 * κ ^ 2 * (h ^ 2 * O) := by positivity
  have e2 : 0 ≤ C ^ 4 * N := by positivity
  nlinarith

/-- **The interior residual.** On a cell the residual is bounded by the energy norm of the error
and by the distance of the load to any polynomial of degree at most `k - 1`. -/
private theorem exists_setting_cellResidual_le (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : SimplicialMesh d} {D q a f} {u uh : W1p volume M.domainOpens 2},
      Setting σ Lam k M D q a f u uh → ∀ i, ∀ p ∈ polynomialsDegLE (Fin d) (k - 1),
        (M.cell i).cellDiam ^ 2 * ∫ x in (M.cell i).closedInterior, cellResidual D q f i x ^ 2 ≤
          C * ((∫ x in (M.cell i).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2) +
            (M.cell i).cellDiam ^ 2 * ∫ x in (M.cell i).closedInterior, (f x - p x) ^ 2) := by
  obtain ⟨C, κ, hC⟩ := exists_setting_test_cell d k σ hLam
  refine ⟨4 * C ^ 4 * κ ^ 2 + 4 * C ^ 4 + 2, by positivity,
    fun {M D q a f u uh} H i p hp ↦ ?_⟩
  obtain ⟨b, hb, hmax, hkey⟩ := hC H i p hp
  refine interior_arith (M.cell i).cellDiam_pos hb measureReal_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _) hkey ?_
  set K := M.cell i
  have hpc : Continuous p := (contDiff_of_mem_polynomialsDegLE (n := 0) hp).continuous
  have hfp : MemLp (fun x ↦ f x - p x) 2 (volume.restrict K.closedInterior) :=
    (memLp_two_load f i).sub (memLp_two_of_continuous i hpc)
  have hr2 : Integrable (fun x ↦ (p x + polynomialEvalₗ (Fin d)
      (polyDivergence (polyFlux (D i) (q i))) x) ^ 2) (volume.restrict K.closedInterior) :=
    (memLp_two_of_continuous i (hpc.add (contDiff_polynomialEvalₗ (n := 0)
    (polyDivergence (polyFlux (D i) (q i)))).continuous)).integrable_sq
  have hR : MemLp (cellResidual D q f i) 2 (volume.restrict K.closedInterior) :=
    memLp_two_cellResidual D q i
  calc _ ≤ ∫ x in K.closedInterior, (2 * (p x +
          polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x) ^ 2 +
            2 * (f x - p x) ^ 2) :=
        integral_mono hR.integrable_sq ((hr2.const_mul 2).add (hfp.integrable_sq.const_mul 2))
          fun x ↦ by
            have := add_sq_le (b := f x - p x)
              (a := p x + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x)
            simp only [cellResidual]
            rw [show ∀ s t w : ℝ, s + t = w + t + (s - w) by intros; ring]
            linarith
    _ = 2 * (∫ x in K.closedInterior, (p x +
          polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x) ^ 2) +
            2 * ∫ x in K.closedInterior, (f x - p x) ^ 2 := by
        rw [integral_add (hr2.const_mul 2) (hfp.integrable_sq.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        gcongr
        exact setIntegral_sq_le_of_abs_le K.isClosed_closedInterior.measurableSet
          K.isCompact_closedInterior.measure_lt_top.ne hr2 hmax

/-! ### The flux jumps -/

/-- A facet whose vertices belong to another facet is this facet or its partner. -/
private theorem eq_or_neighborFacet_eq_of_subset {i j : Fin M.numCells} {b c : Fin (d + 1)}
    (h : range ((M.cell i).faceOpposite b).points ⊆ range ((M.cell j).faceOpposite c).points) :
    (j, c) = (i, b) ∨ M.neighborFacet i b = some (j, c) := by
  have hsame {l : Fin M.numCells} {b c : Fin (d + 1)}
      (h : range ((M.cell l).faceOpposite b).points ⊆
        range ((M.cell l).faceOpposite c).points) : c = b := by
    simp only [Affine.Simplex.range_faceOpposite_points] at h
    by_contra hcb
    obtain ⟨e, he, hec⟩ := h ⟨c, hcb, rfl⟩
    exact he ((M.cell l).independent.injective hec)
  by_cases hj : j = i
  · subst hj
    exact Or.inl (by rw [hsame h])
  · obtain ⟨e, he⟩ := Affine.Simplex.exists_range_faceOpposite_points_eq_of_subset (h.trans (by
      rw [Affine.Simplex.range_faceOpposite_points]
      exact image_subset_range _ _))
    obtain rfl := hsame (he.trans_subset h)
    exact Or.inr (M.neighborFacet_eq_some_iff.2 ⟨hj, he⟩)

/-- The two orientations of an interior facet contribute equally to the tested jumps. -/
private theorem setIntegral_normalFluxJump_eq (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) {i j : Fin M.numCells} {b c : Fin (d + 1)}
    (h : M.neighborFacet i b = some (j, c)) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in ((M.cell j).faceOpposite c).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q j c) x * v x ∂μHE[d - 1] =
      ∫ x in ((M.cell i).faceOpposite b).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b) x * v x ∂μHE[d - 1] := by
  have h₁ : M.neighbor i b = some j := by rw [neighbor_def, h, Option.map_some]
  have h₂ : M.neighbor j c = some i := by
    rw [neighbor_def, M.neighborFacet_eq_some_symm h, Option.map_some]
  simp only [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h,
    polynomialEvalₗ_normalFluxJump D q h₁, polynomialEvalₗ_normalFluxJump D q h₂,
    M.facetNormal_eq_neg_of_neighborFacet_eq_some h]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [normalComp_def, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- If `v` vanishes on every facet other than `(i, b)` and its partner, testing the jumps with `v`
leaves the integral over this facet. -/
private theorem sum_setIntegral_normalFluxJump_eq (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) {i j : Fin M.numCells} {b c : Fin (d + 1)}
    (h : M.neighborFacet i b = some (j, c)) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ∀ l e, (l, e) ≠ (i, b) → (l, e) ≠ (j, c) →
      EqOn v 0 ((M.cell l).faceOpposite e).closedInterior) :
    2⁻¹ * ∑ l, ∑ e, ∫ x in ((M.cell l).faceOpposite e).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q l e) x * v x ∂μHE[d - 1] =
      ∫ x in ((M.cell i).faceOpposite b).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b) x * v x ∂μHE[d - 1] := by
  rw [← Fintype.sum_prod_type' (f := fun l e ↦ ∫ x in ((M.cell l).faceOpposite e).closedInterior,
    polynomialEvalₗ (Fin d) (M.normalFluxJump D q l e) x * v x ∂μHE[d - 1]),
    Fintype.sum_eq_add (i, b) (j, c) (fun he ↦ M.ne_of_neighborFacet_eq_some h
      (congrArg Prod.fst he).symm) fun p hp ↦ setIntegral_mul_eq_zero _ (hv p.1 p.2 hp.1 hp.2)]
  simp only [setIntegral_normalFluxJump_eq D q h]
  ring

omit [NeZero d] in
/-- The volume of a cell is at most its diameter times the measure of a facet. -/
private theorem measureReal_le_cellDiam_mul [NeZero d] (hd : 2 ≤ d)
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (b : Fin (d + 1)) :
    volume.real K.closedInterior ≤
      K.cellDiam * μHE[d - 1].real (K.faceOpposite b).closedInterior := by
  have h := K.natCast_mul_measureReal_closedInterior finrank_euclideanSpace_fin hd b
  obtain ⟨c, hc⟩ := exists_ne b
  have hh : K.height b ≤ K.cellDiam := (K.height_le_dist hc.symm).trans
    (K.dist_le_cellDiam (K.point_mem_closedInterior _) (K.point_mem_closedInterior _))
  calc volume.real K.closedInterior ≤ d * volume.real K.closedInterior :=
        le_mul_of_one_le_left measureReal_nonneg (by exact_mod_cast one_le_two.trans hd)
    _ ≤ _ := by rw [h]; gcongr

/-- If a simplex shares a facet with a shape-regular simplex, its diameter is at least that of the
latter up to the shape constant. -/
private theorem cellDiam_le_abs_mul_of_facet_subset (hd : 2 ≤ d)
    {K K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {b : Fin (d + 1)}
    (hK : K.cellDiam ≤ σ * K.cellInball)
    (h : (K.faceOpposite b).closedInterior ⊆ K'.closedInterior) :
    K.cellDiam ≤ |σ| * K'.cellDiam := by
  have hcard : 1 < (({b}ᶜ : Finset (Fin (d + 1)))).card := by simp [Finset.card_compl]; omega
  obtain ⟨c, hc, e, he, hce⟩ := Finset.one_lt_card.1 hcard
  have hmem {c : Fin (d + 1)} (hc : c ∈ ({b}ᶜ : Finset (Fin (d + 1)))) :
      K.points c ∈ K'.closedInterior :=
    h (K.point_mem_closedInterior_faceOpposite_iff.2 (by simpa using hc))
  exact (K.cellDiam_le_mul_cellDiam hK hce (hmem hc) (hmem he)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self σ) K'.cellDiam_nonneg)

omit [NeZero d] in
/-- Closed simplices have finite Hausdorff measure in their dimension. -/
private theorem euclideanHausdorffMeasure_closedInterior_ne_top {n : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) n) : μHE[n] K.closedInterior ≠ ⊤ := by
  have h := (memLp_one_iff_integrable.1
    (K.memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      (f := fun _ ↦ (1 : ℝ)) continuousOn_const 1))
  rw [integrable_const_iff_isFiniteMeasure one_ne_zero, isFiniteMeasure_restrict] at h
  exact h

/-- A function vanishing on every face that does not contain the interior facet `(i, b)` vanishes on
all cells and facets other than those containing it, and on the frontier. -/
private theorem eqOn_zero_of_facet_bubble {i j : Fin M.numCells} {b c : Fin (d + 1)}
    (h : M.neighborFacet i b = some (j, c)) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv0 : ∀ l, ∀ t ⊆ range (M.cell l).points, ¬range ((M.cell i).faceOpposite b).points ⊆ t →
      EqOn v 0 (convexHull ℝ t)) :
    (∀ l ∉ ({i, j} : Finset (Fin M.numCells)), EqOn v 0 (M.cell l).closedInterior) ∧
      (∀ l e, (l, e) ≠ (i, b) → (l, e) ≠ (j, c) →
        EqOn v 0 ((M.cell l).faceOpposite e).closedInterior) ∧
      EqOn v 0 (frontier M.domain) := by
  have hfacet (l e) (h₁ : (l, e) ≠ (i, b)) (h₂ : (l, e) ≠ (j, c)) :
      EqOn v 0 ((M.cell l).faceOpposite e).closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    refine hv0 l _ (by simp) fun hsub ↦ ?_
    rcases eq_or_neighborFacet_eq_of_subset hsub with h₃ | h₃
    · exact h₁ h₃
    · exact h₂ (Option.some_injective _ (h₃.symm.trans h))
  refine ⟨fun l hl ↦ ?_, hfacet, eqOn_zero_frontier fun l e he ↦ ?_⟩
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    refine hv0 l _ subset_rfl fun hsub ↦ hl ?_
    by_cases hli : l = i
    · simp [hli]
    · have h₁ := M.neighbor_eq_some_iff.2 ⟨hli, hsub⟩
      rw [neighbor_def, h, Option.map_some, Option.some_inj] at h₁
      simp [← h₁]
  · have hne := M.neighborFacet_eq_none_iff.2 he
    refine hfacet l e (fun h' ↦ ?_) (fun h' ↦ ?_) <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    · simp [h] at hne
    · simp [M.neighborFacet_eq_some_symm h] at hne

/-- Testing the residual with the bubble function of an interior facet. -/
private theorem exists_setting_test_facet (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C κ : ℝ, 0 ≤ κ ∧ ∀ {M : SimplicialMesh d} {D q a f}
      {u uh : W1p volume M.domainOpens 2}, Setting σ Lam k M D q a f u uh →
      ∀ {i b j c}, M.neighborFacet i b = some (j, c) → ∃ B : ℝ, 0 ≤ B ∧
        (∀ x ∈ ((M.cell i).faceOpposite b).closedInterior,
          |polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b) x| ≤ B) ∧
        B ^ 2 * μHE[d - 1].real ((M.cell i).faceOpposite b).closedInterior ≤
          ∑ l ∈ {i, j}, C ^ 2 * (B * √(volume.real (M.cell l).closedInterior) *
            (√(∫ x in (M.cell l).closedInterior, cellResidual D q f l x ^ 2) +
              κ * (M.cell l).cellDiam⁻¹ *
                √(∫ x in (M.cell l).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_mem_lagrangeSpace_bubble d k (d - 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_gradient_le d (d - 1 + 1 + k) σ
  refine ⟨C₁, Lam * C₂, mul_nonneg hLam hC₂0, fun {M D q a f u uh} H {i b j c} h ↦ ?_⟩
  set J := polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b)
  have hJ : J ∈ polynomialsDegLE (Fin d) k := (polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).2
    (M.totalDegree_normalFluxJump_le D q H.degree i b)
  obtain ⟨x₀, hx₀, hmax⟩ := exists_forall_abs_le ((M.cell i).faceOpposite b)
    (contDiff_of_mem_polynomialsDegLE (n := 0) hJ).continuous
  obtain ⟨v, hv, hvJ, hv0, hvB⟩ := hC₁ M i {b}ᶜ
    (by simp [Finset.card_compl, Nat.sub_add_cancel (NeZero.one_le (n := d))]) J hJ
  replace hvJ := hvJ x₀ hx₀
  replace hvB := hvB _ hmax
  have himage : (M.cell i).points '' (({b}ᶜ : Finset (Fin (d + 1))) : Set (Fin (d + 1))) =
      range ((M.cell i).faceOpposite b).points := by simp
  rw [himage] at hv0
  obtain ⟨hcell, hfacet, hfr⟩ := eqOn_zero_of_facet_bubble h hv0
  have htest := H.abs_residual_le hC₂ hLam hC₂0 (mul_nonneg hC₁0 (abs_nonneg (J x₀))) hv hfr {i, j}
    hcell hvB
  rw [sum_setIntegral_normalFluxJump_eq D q h hfacet] at htest
  have hres := (Finset.sum_le_sum fun l (_ : l ∈ ({i, j} : Finset _)) ↦
    (le_abs_self _).trans (abs_setIntegral_mul_le l (memLp_two_cellResidual (f := f) D q l)
      (mul_nonneg hC₁0 (abs_nonneg (J x₀))) (hvB l)))
  refine ⟨|J x₀|, abs_nonneg _, hmax, ?_⟩
  rw [sq_abs]
  refine hvJ.trans ?_
  have hint : ∫ y in ((M.cell i).faceOpposite b).closedInterior, v y * J y ∂μHE[d - 1] ≤ _ :=
    ((integral_congr_ae (ae_of_all _ fun y ↦ mul_comm (v y) (J y))).trans_le
      (sub_le_iff_le_add.1 ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le htest))))
      |>.trans (add_le_add_right hres _)
  refine (mul_le_mul_of_nonneg_left hint hC₁0).trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The arithmetic of one cell adjacent to a facet: `hᵢ h (√ρ + κ h⁻¹ √N)²` is bounded by the
scaled residual and the energy. -/
private theorem facet_term_arith {σ κ hᵢ h N ρ : ℝ} (hh : 0 < h) (hle : hᵢ ≤ σ * h) (hσ : 0 ≤ σ)
    (hN : 0 ≤ N) (hρ : 0 ≤ ρ) :
    hᵢ * (√h * (√ρ + κ * h⁻¹ * √N)) ^ 2 ≤ 2 * σ * (1 + κ ^ 2) * (h ^ 2 * ρ + N) := by
  have h1 : h * (√h * (√ρ + κ * h⁻¹ * √N)) ^ 2 = (h * √ρ + κ * √N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    field_simp
  have h2 := add_sq_le (a := h * √ρ) (b := κ * √N)
  rw [mul_pow, mul_pow, Real.sq_sqrt hN, Real.sq_sqrt hρ] at h2
  have h3 : 0 ≤ κ ^ 2 * (h ^ 2 * ρ) := by positivity
  calc _ ≤ σ * h * (√h * (√ρ + κ * h⁻¹ * √N)) ^ 2 := by gcongr
    _ = σ * (h * √ρ + κ * √N) ^ 2 := by rw [mul_assoc, h1]
    _ ≤ σ * (2 * (1 + κ ^ 2) * (h ^ 2 * ρ + N)) := by gcongr; nlinarith
    _ = _ := by ring

/-- Both cells adjacent to an interior facet have diameter comparable to that of the first, and
volume at most their diameter times the measure of the facet. -/
private theorem Setting.adjacent (H : Setting σ Lam k M D q a f u uh) {i j : Fin M.numCells}
    {b c : Fin (d + 1)} (h : M.neighborFacet i b = some (j, c)) (l : Fin M.numCells)
    (hl : l ∈ ({i, j} : Finset (Fin M.numCells))) :
    (M.cell i).cellDiam ≤ |σ| * (M.cell l).cellDiam ∧
      √(volume.real (M.cell l).closedInterior) ≤
        √(M.cell l).cellDiam * √(μHE[d - 1].real ((M.cell i).faceOpposite b).closedInterior) := by
  obtain ⟨e, he⟩ : ∃ e, ((M.cell l).faceOpposite e).closedInterior =
      ((M.cell i).faceOpposite b).closedInterior := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨b, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨c, M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h⟩
  refine ⟨cellDiam_le_abs_mul_of_facet_subset (b := b) H.two_le (H.shape i) ?_, ?_⟩
  · rw [← he]
    exact (M.cell l).closedInterior_faceOpposite_subset_closedInterior e
  · rw [← Real.sqrt_mul (M.cell l).cellDiam_nonneg, ← he]
    exact Real.sqrt_le_sqrt (measureReal_le_cellDiam_mul H.two_le _ e)

/-- The bound of the jump over an interior facet by the two adjacent cells. -/
private theorem exists_setting_normalFluxJump_le_pair (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : SimplicialMesh d} {D q a f} {u uh : W1p volume M.domainOpens 2},
      Setting σ Lam k M D q a f u uh → ∀ {i b j c}, M.neighborFacet i b = some (j, c) →
        (M.cell i).cellDiam * ∫ x in ((M.cell i).faceOpposite b).closedInterior,
            polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b) x ^ 2 ∂μHE[d - 1] ≤
          C * ∑ l ∈ {i, j}, ((M.cell l).cellDiam ^ 2 *
              (∫ x in (M.cell l).closedInterior, cellResidual D q f l x ^ 2) +
            ∫ x in (M.cell l).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2) := by
  obtain ⟨C, κ, hκ0, hC⟩ := exists_setting_test_facet d k σ hLam
  refine ⟨C ^ 4 * 2 * (2 * |σ| * (1 + κ ^ 2)), by positivity,
    fun {M D q a f u uh} H {i b j c} h ↦ ?_⟩
  set ρ := fun l ↦ ∫ x in (M.cell l).closedInterior, cellResidual D q f l x ^ 2
  set N := fun l ↦ ∫ x in (M.cell l).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2
  have hij : i ≠ j := (M.ne_of_neighborFacet_eq_some h).symm
  obtain ⟨B, hB0, hmax, hB⟩ := hC H h
  set F := (M.cell i).faceOpposite b
  set μ := μHE[d - 1].real F.closedInterior
  set T := fun l ↦ √(M.cell l).cellDiam * (√(ρ l) + κ * (M.cell l).cellDiam⁻¹ * √(N l))
  have hJ := setIntegral_sq_le_of_abs_le F.isClosed_closedInterior.measurableSet
    (euclideanHausdorffMeasure_closedInterior_ne_top F)
    (F.memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      (contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn 2).integrable_sq hmax
  have hs : (B * √μ) ^ 2 ≤ (B * √μ) * (C ^ 2 * (T i + T j)) := by
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
    refine hB.trans ((Finset.sum_le_sum fun l hl ↦ ?_).trans_eq
      (b := ∑ l ∈ {i, j}, B * √μ * (C ^ 2 * T l)) ?_)
    · have := (M.cell l).cellDiam_nonneg
      calc _ ≤ C ^ 2 * (B * (√(M.cell l).cellDiam * √μ) *
            (√(ρ l) + κ * (M.cell l).cellDiam⁻¹ * √(N l))) := by
              gcongr; exact (H.adjacent h l hl).2
        _ = _ := by simp only [T]; ring
    · rw [Finset.sum_pair hij]; ring
  have hs' := sq_le_sq_of_sq_le_mul (by positivity) hs
  rw [mul_pow B, Real.sq_sqrt measureReal_nonneg] at hs'
  have hT (l) (hl : l ∈ ({i, j} : Finset _)) : (M.cell i).cellDiam * T l ^ 2 ≤ _ :=
    facet_term_arith (M.cell l).cellDiam_pos (H.adjacent h l hl).1 (abs_nonneg σ)
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc _ ≤ (M.cell i).cellDiam * (C ^ 2 * (T i + T j)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hJ.trans hs') (M.cell i).cellDiam_nonneg
    _ ≤ C ^ 4 * 2 * ∑ l ∈ {i, j}, (M.cell i).cellDiam * T l ^ 2 := by
        rw [Finset.sum_pair hij]
        have h0 : 0 ≤ C ^ 4 * (M.cell i).cellDiam :=
          mul_nonneg (by positivity) (M.cell i).cellDiam_nonneg
        nlinarith [mul_le_mul_of_nonneg_left (add_sq_le (a := T i) (b := T j)) h0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hT) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-! ### Local efficiency -/

/-- The interior bound with the data oscillation. -/
private theorem exists_setting_cellResidual_le_dataOsc (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ)
    {Lam : ℝ} (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : SimplicialMesh d} {D q a f} {u uh : W1p volume M.domainOpens 2},
      Setting σ Lam k M D q a f u uh → ∀ i,
        (M.cell i).cellDiam ^ 2 * ∫ x in (M.cell i).closedInterior, cellResidual D q f i x ^ 2 ≤
          C * ((∫ x in (M.cell i).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2) +
            (M.cell i).cellDiam ^ 2 * dataOsc (k - 1) (M.cell i) f) := by
  obtain ⟨C, hC0, hC⟩ := exists_setting_cellResidual_le d k σ hLam
  refine ⟨C, hC0, fun {M D q a f u uh} H i ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hc : 0 ≤ C * (M.cell i).cellDiam ^ 2 := by positivity
  obtain ⟨p, hp, hlt⟩ := exists_setIntegral_sub_sq_lt_dataOsc_add (l := k - 1) (M.cell i) f
    (by positivity : 0 < ε / (C * (M.cell i).cellDiam ^ 2 + 1))
  have h1 := mul_le_mul_of_nonneg_left hlt.le hc
  have h2 : C * (M.cell i).cellDiam ^ 2 * (ε / (C * (M.cell i).cellDiam ^ 2 + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith [hC H i p hp]

/-- **The flux jumps.** On a facet the jump of the normal flux is bounded by the energy norm of the
error and the data oscillation on the facet patch. -/
private theorem exists_setting_normalFluxJump_le (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : SimplicialMesh d} {D q a f} {u uh : W1p volume M.domainOpens 2},
      Setting σ Lam k M D q a f u uh → ∀ i b,
        (M.cell i).cellDiam * ∫ x in ((M.cell i).faceOpposite b).closedInterior,
            polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b) x ^ 2 ∂μHE[d - 1] ≤
          C * ∑ l ∈ M.facetPatch i,
            ((∫ x in (M.cell l).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2) +
              (M.cell l).cellDiam ^ 2 * dataOsc (k - 1) (M.cell l) f) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_setting_cellResidual_le_dataOsc d k σ hLam
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_setting_normalFluxJump_le_pair d k σ hLam
  refine ⟨C₂ * (C₁ + 1), by positivity, fun {M D q a f u uh} H i b ↦ ?_⟩
  have hO (l) : 0 ≤ (M.cell l).cellDiam ^ 2 * dataOsc (k - 1) (M.cell l) f :=
    mul_nonneg (sq_nonneg _) (dataOsc_nonneg _ _)
  have hterm (l) : 0 ≤ (∫ x in (M.cell l).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2) +
      (M.cell l).cellDiam ^ 2 * dataOsc (k - 1) (M.cell l) f :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (hO l)
  cases h : M.neighborFacet i b with
  | none =>
    rw [normalFluxJump_eq_zero D q (M.neighborFacet_eq_none_iff.1 h)]
    simp only [map_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ hterm l)
  | some p =>
    have hsub : ({i, p.1} : Finset _) ⊆ M.facetPatch i :=
      Finset.insert_subset (M.self_mem_facetPatch i) (Finset.singleton_subset_iff.2
        (M.mem_facetPatch.2 (Or.inr ⟨b, by rw [neighbor_def, h, Option.map_some]⟩)))
    refine (hC₂ H h).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂0
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun l _ _ ↦ mul_nonneg (by positivity) (hterm l))
    linarith [hC₁ H l, hO l]

/-- **Local efficiency of the residual error indicator.** For `d ≥ 2`, a degree `k`, a shape
constant `σ` and a bound `Lam` there is `C ≥ 0` such that the following holds on every mesh of
dimension `d` with `h_K ≤ σ ρ_K`. Let `a` equal on each open cell a constant matrix `D i` bounded
by `Lam`, let `u ∈ H¹(Ω)` satisfy `∫_Ω (a ∇u) · ∇w = ∫_Ω f w` for all `w ∈ H¹₀(Ω)`, and let
`u_h ∈ H¹(Ω)` equal a polynomial `q i` of degree at most `k` on each cell. Then the squared
indicator of every cell is at most `C` times the sum over its facet patch of
`‖∇(u - u_h)‖²_{L²(K)}` and `|K|^(2/d)` times the data oscillation of `f` of degree `k - 1`.
Neither boundary values nor ellipticity are used, and `u_h` need not be a Galerkin solution. For
`k = 0` the oscillation is that of degree `0`. -/
theorem exists_residualIndicatorSq_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
        (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, ∀ η ξ : EuclideanSpace ℝ (Fin d), |η ⬝ᵥ (D i *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) →
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i) →
      ∀ (f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : W1p volume M.domainOpens 2) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ),
      (∀ w : W1p0 volume M.domainOpens 2,
        energyFormH1 a 0 0 u (w : W1p volume M.domainOpens 2) = dirichletForcing f w) →
      (∀ i, (q i).totalDegree ≤ k) →
      (∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
        polynomialEvalₗ (Fin d) (q i)) →
      ∀ i, M.residualIndicatorSq D q f i ≤ C * ∑ j ∈ M.facetPatch i,
        ((∫ x in (M.cell j).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2) +
          (M.cell j).cellSize ^ 2 * dataOsc (k - 1) (M.cell j) f) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := Affine.Simplex.exists_cellSize_le_and_cellDiam_le d σ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_setting_cellResidual_le_dataOsc d k σ (abs_nonneg Lam)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_setting_normalFluxJump_le d k σ (abs_nonneg Lam)
  refine ⟨(C₀ ^ 2 * C₁ + (d + 1) * (C₀ * C₂)) * (1 + C₀ ^ 2), by positivity,
    fun M hσ D a hD ha f u uh q hu hq huh i ↦ ?_⟩
  have H : Setting σ |Lam| k M D q a f u uh := ⟨hd, hσ,
    fun i η ξ ↦ (hD i η ξ).trans (by gcongr; exact le_abs_self Lam), ha, hu, hq, huh⟩
  set N := fun l ↦ ∫ x in (M.cell l).closedInterior, ‖W1p.gradient (u - uh) x‖ ^ 2
  set O := fun l ↦ dataOsc (k - 1) (M.cell l) f
  have hN (l) : 0 ≤ N l := integral_nonneg fun _ ↦ sq_nonneg _
  have hO (l) : 0 ≤ O l := dataOsc_nonneg _ _
  set E := ∑ l ∈ M.facetPatch i, (N l + (M.cell l).cellDiam ^ 2 * O l)
  have hs := (hC₀ _ (hσ i)).1
  have hint : (M.cell i).cellSize ^ 2 * ∫ x in (M.cell i).closedInterior,
      cellResidual D q f i x ^ 2 ≤ C₀ ^ 2 * (C₁ * E) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (M.cell i).cellSize_nonneg hs 2)
      (integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC₁ H i).trans (mul_le_mul_of_nonneg_left ?_ hC₁0))
      (sq_nonneg _)
    exact Finset.single_le_sum (f := fun l ↦ N l + (M.cell l).cellDiam ^ 2 * O l)
      (fun l _ ↦ add_nonneg (hN l) (mul_nonneg (sq_nonneg _) (hO l))) (M.self_mem_facetPatch i)
  have hjump (b) : (M.cell i).cellSize * ∫ x in ((M.cell i).faceOpposite b).closedInterior,
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q i b) x ^ 2 ∂μHE[d - 1] ≤ C₀ * (C₂ * E) := by
    refine (mul_le_mul_of_nonneg_right hs (integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC₂ H i b) hC₀0
  have hEs : E ≤ (1 + C₀ ^ 2) * ∑ l ∈ M.facetPatch i, (N l + (M.cell l).cellSize ^ 2 * O l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (M.cell l).cellDiam_nonneg (hC₀ _ (hσ l)).2 2) (hO l)
    linarith [mul_nonneg (sq_nonneg C₀) (hN l), mul_nonneg (sq_nonneg (M.cell l).cellSize) (hO l)]
  rw [residualIndicatorSq_def, Finset.mul_sum]
  refine (add_le_add hint (Finset.sum_le_sum fun b _ ↦ hjump b)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Eq.trans_le ?_ ((mul_le_mul_of_nonneg_left hEs (by positivity :
    0 ≤ C₀ ^ 2 * C₁ + (d + 1) * (C₀ * C₂))).trans_eq (mul_assoc _ _ _).symm)
  push_cast
  ring

/-- **Local efficiency for the Dirichlet problem.** The bound of
`TauCeti.SimplicialMesh.exists_residualIndicatorSq_le` for the weak solution `u ∈ H¹₀(Ω)` of
`-div (a ∇u) = f` with a uniformly elliptic coefficient `a` that is constant on each cell, and for
any `u_h ∈ H¹₀(Ω)` that is a polynomial of degree at most `k` on each cell. The constant depends
only on `d`, `k`, `σ` and the upper bound `Lam` of the coefficient. -/
theorem exists_residual_efficiency (d : ℕ) [NeZero d] (hd : 2 ≤ d) (k : ℕ) (σ lam Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ),
      UniformlyEllipticOn (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) a lam Lam →
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i) →
      ∀ (f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : W1p0 volume M.domainOpens 2) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ),
      IsWeakSolutionDirichlet a 0 0 f u →
      (∀ i, (q i).totalDegree ≤ k) →
      (∀ i, W1p.value (uh : W1p volume M.domainOpens 2) =ᵐ[
        volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) →
      ∀ i, M.residualIndicatorSq D q f i ≤ C * ∑ j ∈ M.facetPatch i,
        ((∫ x in (M.cell j).closedInterior,
            ‖W1p.gradient ((u : W1p volume M.domainOpens 2) -
              (uh : W1p volume M.domainOpens 2)) x‖ ^ 2) +
          (M.cell j).cellSize ^ 2 * dataOsc (k - 1) (M.cell j) f) := by
  obtain ⟨C, hC0, hC⟩ := exists_residualIndicatorSq_le d hd k σ Lam
  refine ⟨C, hC0, fun M hσ a D hell ha f u uh q hu hq huh ↦
    hC M hσ D a (fun i η ξ ↦ ?_) ha f u uh q hu.energyFormH1_eq_dirichletForcing hq huh⟩
  obtain ⟨x, hx⟩ := (M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i)
  rw [← ha i x hx]
  exact ((uniformlyEllipticOn_iff.1 hell).2.2 (M.cellOpen_le_domainOpens i hx)).2 η ξ

end TauCeti.SimplicialMesh
