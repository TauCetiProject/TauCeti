/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.Lions
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.FamilyTrace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# Stability of the Taylor–Hood element

The Taylor–Hood element for the Stokes problem approximates each velocity component by continuous
piecewise quadratic functions vanishing on the boundary, and the pressure by continuous piecewise
affine functions. This file proves its stability first with respect to the mesh-weighted seminorm
`|q|_h² = ∑_K h_K² ‖∇q‖²_{L²(K)}` of the pressure: on meshes with `h_K ≤ σ ρ_K`, every pressure `q`
has a velocity `v` with `‖∇v‖_{L²} ≤ |q|_h` and `β |q|_h² ≤ ∫ (div v) q`, where `β > 0` depends only
on `σ` and on the dimension.

If the mesh also has connected stars, this gives a Fortin operator: every velocity `u` in `H¹₀` has
a quadratic velocity `v` with the same divergence tested against every pressure and with
`∑ₗ ‖∇vₗ‖² ≤ C ∑ₗ ‖∇uₗ‖²`, where `C` depends only on `σ` and on the dimension.

The mesh is assumed to have enough internal edges: on every cell the edges not contained in the
boundary span the space (`TauCeti.SimplicialMesh.internalEdgeVectors`). This holds as soon as every
cell has a vertex in the interior. It fails on a mesh with a single triangle, where the only
quadratic function vanishing on the boundary is zero.

The velocity is explicit. On a cell with vertices `pₐ` and barycentric coordinates `λₐ` it is a
multiple of `-∑ (q(pₐ) - q(p_b)) λₐ λ_b (pₐ - p_b)`, summed over the ordered pairs `(a, b)` whose
edge is not contained in the boundary. The coefficients depend only on the endpoints, so the cell
polynomials glue, and on a boundary facet every term vanishes. As `∇q` is constant on each cell,
integration by parts turns `∫ (div v) q` into a sum over cells of
`∑ (∇q · (pₐ - p_b))² ∫_K λₐ λ_b`, which controls `h_K² ‖∇q‖²_{L²(K)}` because the edges span.

For the Fortin operator, let `e = u - I u` be the error of quadratic Scott–Zhang interpolation.
Integration by parts and `∑_K h_K⁻² ‖e‖²_{L²(K)} ≤ C ‖∇u‖²` give `|∫ (div e) q| ≤ C ‖∇u‖ |q|_h`.
By the stability with respect to `|q|_h` and Lions' representation theorem
(`LinearMap.exists_forall_apply_eq_and_norm_le_of_coercive`) in the finite-dimensional space of
velocity gradients, some quadratic velocity `w` with `‖∇w‖ ≤ C ‖∇u‖` has the same divergence as `e`
against every pressure, and `v = I u + w`.

## Main results

* `TauCeti.SimplicialMesh.exists_taylorHood_lift_cellwise`: the velocity `v`, with
  `‖∇v‖_{L²(K)} ≤ h_K ‖∇q‖_{L²(K)}` on every cell.
* `TauCeti.SimplicialMesh.exists_taylorHood_lift`: the same with the bound on the whole domain.
* `TauCeti.SimplicialMesh.exists_taylorHood_fortin`: the Fortin operator, bounded uniformly in the
  mesh.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemmas 54.8 and 54.9.
* M. Bercovier and O. Pironneau, *Error estimates for finite element method solution of the Stokes
  problem in the primitive variables*, Numer. Math. 33 (1979), 211–224.
* R. Verfürth, *Error estimates for a mixed finite element approximation of the Stokes equations*,
  RAIRO Anal. Numér. 18 (1984), 175–182.
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace Affine
open scoped ENNReal Gradient InnerProductSpace

namespace TauCeti

variable {d : ℕ}

/-- The function `∑ ⟪g, pₐ - p_b⟫² λₐ λ_b`, over a set of edges of a cell. -/
private def edgeForm (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hK : affineSpan ℝ (range K.points) = ⊤) (s : Finset (Fin (d + 1) × Fin (d + 1)))
    (g x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e ∈ s, ⟪g, K.points e.1 - K.points e.2⟫_ℝ ^ 2 *
    ((K.affineBasis hK).coord e.1 x * (K.affineBasis hK).coord e.2 x)

/-- On a cell with `h_K ≤ σ ρ_K`, the integral of `∑ ⟪g, pₐ - p_b⟫² λₐ λ_b` over a spanning set of
edges controls `h_K² ‖g‖² |K|`. -/
private theorem exists_mul_le_setIntegral_edgeForm [NeZero d] (σ : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      (hK : affineSpan ℝ (range K.points) = ⊤), K.cellDiam ≤ σ * K.cellInball →
      ∀ s : Finset (Fin (d + 1) × Fin (d + 1)),
      Submodule.span ℝ ((fun e : Fin (d + 1) × Fin (d + 1) ↦
        K.points e.1 - K.points e.2) '' s) = ⊤ →
      ∀ g : EuclideanSpace ℝ (Fin d),
        β * (K.cellDiam ^ 2 * (‖g‖ ^ 2 * volume.real K.closedInterior)) ≤
          ∫ x in K.closedInterior, edgeForm K hK s g x := by
  obtain ⟨C, hC, hCs⟩ := Simplex.exists_sq_cellDiam_mul_sq_opNorm_le_mul_sum_sq (n := d) ℝ σ
  obtain ⟨m, hm, hms⟩ := Simplex.exists_mul_volume_le_setIntegral_coord_mul_coord d
  refine ⟨m / C, by positivity, fun K hK hσ s hs g ↦ ?_⟩
  have hint (e : Fin (d + 1) × Fin (d + 1)) : IntegrableOn (fun x ↦
      ⟪g, K.points e.1 - K.points e.2⟫_ℝ ^ 2 *
        ((K.affineBasis hK).coord e.1 x * (K.affineBasis hK).coord e.2 x))
      K.closedInterior volume :=
    (continuous_const.mul ((AffineMap.continuous_of_finiteDimensional _).mul
      (AffineMap.continuous_of_finiteDimensional _))).continuousOn.integrableOn_compact
        K.isCompact_closedInterior
  have h := hCs K hσ s hs (innerSL ℝ g)
  simp only [innerSL_apply_norm, innerSL_apply_apply, Real.norm_eq_abs, sq_abs] at h
  simp only [edgeForm]
  rw [integral_finsetSum _ fun e _ ↦ hint e]
  simp only [integral_const_mul]
  calc _ = m * volume.real K.closedInterior / C * (K.cellDiam ^ 2 * ‖g‖ ^ 2) := by ring
    _ ≤ m * volume.real K.closedInterior / C *
        (C * ∑ e ∈ s, ⟪g, K.points e.1 - K.points e.2⟫_ℝ ^ 2) := by gcongr
    _ = ∑ e ∈ s, ⟪g, K.points e.1 - K.points e.2⟫_ℝ ^ 2 *
        (m * volume.real K.closedInterior) := by rw [← Finset.sum_mul]; field_simp
    _ ≤ _ := Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (hms K hK e.1 e.2) (sq_nonneg _)

namespace SimplicialMesh

variable (M : SimplicialMesh d)

open scoped Classical in
/-- The ordered pairs of vertices of a cell whose edge is not contained in the boundary. -/
private def internalEdgePairs (i : Fin M.numCells) : Finset (Fin (d + 1) × Fin (d + 1)) :=
  {e | ¬segment ℝ ((M.cell i).points e.1) ((M.cell i).points e.2) ⊆ frontier M.domain}

private theorem image_internalEdgePairs (i : Fin M.numCells) :
    (fun e : Fin (d + 1) × Fin (d + 1) ↦ (M.cell i).points e.1 - (M.cell i).points e.2) ''
      M.internalEdgePairs i = M.internalEdgeVectors i := by
  ext w
  simp [internalEdgePairs]

/-- The coefficient `-t (Q(y) - Q(z)) (y - z)ₗ` of the `l`-th velocity component on the edge
`[y, z]`, set to zero on the edges contained in the boundary. -/
private def edgeCoeff (t : ℝ) (Q : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d)
    (y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  open scoped Classical in
  if segment ℝ y z ⊆ frontier M.domain then 0 else -(t * ((Q y - Q z) * (y - z) l))

/-- Where `Q` is affine with gradient `g`, the coefficient is at most `t ‖g‖ ‖y - z‖²`. -/
private theorem abs_edgeCoeff_le {t : ℝ} (ht : 0 ≤ t) {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {g y z : EuclideanSpace ℝ (Fin d)} (h : Q y - Q z = ⟪g, y - z⟫_ℝ) (l : Fin d) :
    |M.edgeCoeff t Q l y z| ≤ t * (‖g‖ * ‖y - z‖ ^ 2) := by
  rw [edgeCoeff]
  split_ifs
  · rw [abs_zero]
    positivity
  · rw [h, abs_neg, abs_mul, abs_of_nonneg ht, abs_mul, pow_two, ← mul_assoc ‖g‖]
    gcongr
    · exact abs_real_inner_le_norm _ _
    · exact PiLp.norm_apply_le (y - z) l

/-- Where `Q` is affine with gradient `g`, pairing the coefficients with `g` gives a negative
square. -/
private theorem sum_mul_edgeCoeff (t : ℝ) {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {g y z : EuclideanSpace ℝ (Fin d)} (h : Q y - Q z = ⟪g, y - z⟫_ℝ) :
    open scoped Classical in ∑ l, g l * M.edgeCoeff t Q l y z =
      if segment ℝ y z ⊆ frontier M.domain then 0 else -(t * ⟪g, y - z⟫_ℝ ^ 2) := by
  simp only [edgeCoeff]
  split_ifs
  · simp
  · have hg : ⟪g, y - z⟫_ℝ = ∑ l, g l * (y - z) l := by
      simp [PiLp.inner_apply, mul_comm]
    rw [h, pow_two]
    nth_rw 3 [hg]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The velocity attached to a function `Q`. On a cell on which `Q` is affine with gradient `g`, its
product with `g` is `-t ∑ ⟪g, pₐ - p_b⟫² λₐ λ_b`, over the edges not contained in the boundary, and
its gradient is at most a multiple of `h_K ‖g‖` if `h_K ≤ σ ρ_K`. -/
private theorem exists_edgeField [NeZero d] {σ t : ℝ} (ht : 0 ≤ t)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ v : Fin d → W1p0 volume M.domainOpens 2,
      (∀ l, v l ∈ M.lagrangeSubmoduleW1p0 2 M.domainOpens 2) ∧
      ∀ i, ∀ g : EuclideanSpace ℝ (Fin d),
        (∀ x ∈ (M.cell i).closedInterior, ∀ y ∈ (M.cell i).closedInterior,
          Q x - Q y = ⟪g, x - y⟫_ℝ) →
        ((M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
          ∀ l, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
            ‖W1p.gradient (v l : W1p volume M.domainOpens 2) x‖ ≤
              2 * (d + 1) ^ 2 * σ * t * ((M.cell i).cellDiam * ‖g‖)) ∧
        ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
          ∑ l, g l * W1p.value (v l : W1p volume M.domainOpens 2) x =
            -(t * edgeForm (M.cell i) (M.affineSpan_cell_eq_top i)
              (M.internalEdgePairs i) g x) := by
  choose f hf hfG using fun l ↦ M.exists_mem_lagrangeSpace_two_eq_sum (M.edgeCoeff t Q l)
  choose v hv hv' using fun l ↦ M.exists_W1p0_of_mem_lagrangeSpace (p := 2) (by simp) (hf l)
    (M.eqOn_zero_frontier_of_eq_sum (fun y z h ↦ by simp [edgeCoeff, h]) (hfG l))
  refine ⟨v, fun l ↦ M.mem_lagrangeSubmoduleW1p0_iff.2 <|
    M.mem_lagrangeSubmoduleW1p_iff.2 ⟨f l, hf l, hv l⟩, fun i g hg ↦ ?_⟩
  have hgp (a b : Fin (d + 1)) := hg _ ((M.cell i).point_mem_closedInterior a) _
    ((M.cell i).point_mem_closedInterior b)
  have hint := (M.cell i).convex_closedInterior.ae_restrict_mem_interior volume
  refine ⟨fun hσ l ↦ ?_, ?_⟩
  · refine (hint.and (M.ae_restrict_domainOpens_iff.1 (hv' l) i)).mono fun x hx ↦ ?_
    rw [hx.2]
    have hc (a b : Fin (d + 1)) :
        |M.edgeCoeff t Q l ((M.cell i).points a) ((M.cell i).points b)| ≤
          t * (‖g‖ * (M.cell i).cellDiam ^ 2) := by
      refine (M.abs_edgeCoeff_le ht (hgp a b) l).trans ?_
      rw [← dist_eq_norm]
      gcongr
      exact (M.cell i).dist_le_cellDiam ((M.cell i).point_mem_closedInterior a)
        ((M.cell i).point_mem_closedInterior b)
    refine ((M.cell i).norm_gradient_le_of_eqOn_sum_coord_mul_coord (M.affineSpan_cell_eq_top i) hc
      (hfG l i) hx.1).trans ?_
    have h := (mul_inv_le_iff₀ (M.cell i).cellInball_pos).2 hσ
    have hd := (M.cell i).cellDiam_nonneg
    calc _ = 2 * (d + 1) ^ 2 * t * ((M.cell i).cellDiam * ‖g‖) *
          ((M.cell i).cellDiam * (M.cell i).cellInball⁻¹) := by ring
      _ ≤ 2 * (d + 1) ^ 2 * t * ((M.cell i).cellDiam * ‖g‖) * σ := by gcongr
      _ = _ := by ring
  · refine (hint.and (ae_all_iff.2 fun l ↦ M.ae_restrict_domainOpens_iff.1 (hv l) i)).mono
      fun x hx ↦ ?_
    simp only [fun l ↦ (hx.2 l).trans (hfG l i x (interior_subset hx.1)), Finset.mul_sum,
      edgeForm, internalEdgePairs]
    rw [Finset.sum_comm, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [M.sum_mul_edgeCoeff t (hgp a b)]
    split_ifs
    · simp
    · simp [mul_assoc]

/-- Pointwise bounds on the gradients of the velocity components on a cell give the bound on the
integral of the sum of their squares. -/
private theorem sum_setIntegral_sq_norm_gradient_le {v : Fin d → W1p volume M.domainOpens 2}
    {i : Fin M.numCells} {b c : ℝ} (hc : d * c ^ 2 ≤ 1)
    (hv : ∀ l, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
      ‖W1p.gradient (v l) x‖ ≤ c * b) :
    ∑ l, ∫ x in (M.cell i).closedInterior, ‖W1p.gradient (v l) x‖ ^ 2 ≤
      b ^ 2 * volume.real (M.cell i).closedInterior := by
  have hl (l : Fin d) : ∫ x in (M.cell i).closedInterior, ‖W1p.gradient (v l) x‖ ^ 2 ≤
      c ^ 2 * (b ^ 2 * volume.real (M.cell i).closedInterior) := by
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrableOn_const
      (M.cell i).isCompact_closedInterior.measure_lt_top.ne) ((hv l).mono
      fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
    ring
  refine (Finset.sum_le_sum fun l _ ↦ hl l).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hc

/-- The lower bound for `∫ (div v) q`, from the values of `∇q · v` on the cells. -/
private theorem mul_sum_le_setIntegral_div_mul_value [NeZero d] {β t : ℝ} (ht : 0 ≤ t)
    {q : W1p volume M.domainOpens 2} {v : Fin d → W1p0 volume M.domainOpens 2}
    {g : Fin M.numCells → EuclideanSpace ℝ (Fin d)}
    (hβ : ∀ i, β * ((M.cell i).cellDiam ^ 2 *
        (‖g i‖ ^ 2 * volume.real (M.cell i).closedInterior)) ≤
      ∫ x in (M.cell i).closedInterior,
        edgeForm (M.cell i) (M.affineSpan_cell_eq_top i) (M.internalEdgePairs i) (g i) x)
    (hq : ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior, W1p.gradient q x = g i)
    (hv : ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
      ∑ l, g i l * W1p.value (v l : W1p volume M.domainOpens 2) x =
        -(t * edgeForm (M.cell i) (M.affineSpan_cell_eq_top i) (M.internalEdgePairs i) (g i) x)) :
    t * β * ∑ i, (M.cell i).cellDiam ^ 2 *
        (‖g i‖ ^ 2 * volume.real (M.cell i).closedInterior) ≤
      ∫ x in M.domainOpens,
        (∑ l, W1p.gradient (v l : W1p volume M.domainOpens 2) x l) * W1p.value q x := by
  rw [W1p.setIntegral_sum_gradient_mul_value_eq_neg, M.setIntegral_domainOpens_eq_sum
    (W1p.integrable_sum_gradient_mul_value q fun l ↦ (v l : W1p volume M.domainOpens 2)),
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
      ∑ l, W1p.gradient q x l * W1p.value (v l : W1p volume M.domainOpens 2) x =
        -(t * edgeForm (M.cell i) (M.affineSpan_cell_eq_top i) (M.internalEdgePairs i) (g i) x) :=
    ((hv i).and (hq i)).mono fun x hx ↦ by rw [hx.2]; exact hx.1
  rw [integral_congr_ae h, integral_neg, neg_neg, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hβ i) ht

/-- **Taylor–Hood velocities control pressure gradients, cell by cell.** For every real `σ` there is
`β > 0` such that on every mesh of `ℝᵈ`, `d ≥ 1`, whose cells satisfy `h_K ≤ σ ρ_K` and have
internal edges spanning the space, every continuous piecewise affine pressure `q` has a continuous
piecewise quadratic velocity `v`, zero on the boundary, with

* `∑ₗ ‖∇vₗ‖²_{L²(K)} ≤ h_K² ‖∇q‖²_{L²(K)}` on every cell `K`;
* `β ∑_K h_K² ‖∇q‖²_{L²(K)} ≤ ∫ (div v) q`.

Ern–Guermond II, Lemma 54.8. -/
theorem exists_taylorHood_lift_cellwise [NeZero d] (σ : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i, Submodule.span ℝ (M.internalEdgeVectors i) = ⊤) →
      ∀ q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2,
        ∃ v : Fin d → W1p0 volume M.domainOpens 2,
          (∀ l, v l ∈ M.lagrangeSubmoduleW1p0 2 M.domainOpens 2) ∧
          (∀ i, ∑ l, ∫ x in (M.cell i).closedInterior,
              ‖W1p.gradient (v l : W1p volume M.domainOpens 2) x‖ ^ 2 ≤
            (M.cell i).cellDiam ^ 2 *
              ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2) ∧
          β * ∑ i, (M.cell i).cellDiam ^ 2 *
              ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2 ≤
            ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (v l : W1p volume M.domainOpens 2) x l) * W1p.value q x := by
  obtain ⟨β, hβ, hβK⟩ := exists_mul_le_setIntegral_edgeForm (d := d) σ
  -- the velocity is scaled by a factor `t` making the constant in its gradient bound at most one
  obtain ⟨t, ht, htσ⟩ : ∃ t : ℝ, 0 < t ∧ d * (2 * (d + 1) ^ 2 * σ * t) ^ 2 ≤ 1 := by
    let A := (d : ℝ) * (2 * (d + 1) ^ 2 * σ) ^ 2
    have hA : 0 ≤ A := by positivity
    have h1 : (A + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨(A + 1)⁻¹, by positivity, ?_⟩
    calc _ = A * (A + 1)⁻¹ * (A + 1)⁻¹ := by ring
      _ ≤ (A + 1) * (A + 1)⁻¹ * 1 := by gcongr; linarith
      _ = 1 := by rw [mul_one]; exact mul_inv_cancel₀ (by positivity)
  refine ⟨t * β, by positivity, fun M hσ hE q hq ↦ ?_⟩
  obtain ⟨Q, hQ, hqQ⟩ := M.mem_lagrangeSubmoduleW1p_iff.1 hq
  choose g hgq hgQ using M.exists_gradient_ae_eq_const_of_mem_lagrangeSpace_one hQ hqQ
  obtain ⟨v, hv, hcell⟩ := M.exists_edgeField (σ := σ) ht.le Q
  have hq2 (i : Fin M.numCells) : ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2 =
      ‖g i‖ ^ 2 * volume.real (M.cell i).closedInterior := by
    rw [integral_congr_ae ((hgq i).mono fun x hx ↦ by rw [hx]), setIntegral_const, smul_eq_mul,
      mul_comm]
  simp only [hq2]
  refine ⟨v, hv, fun i ↦ ?_, M.mul_sum_le_setIntegral_div_mul_value ht.le (fun i ↦ ?_) hgq
    fun i ↦ (hcell i (g i) (hgQ i)).2⟩
  · rw [← mul_assoc, ← mul_pow]
    exact M.sum_setIntegral_sq_norm_gradient_le htσ ((hcell i (g i) (hgQ i)).1 (hσ i))
  · exact hβK _ (M.affineSpan_cell_eq_top i) (hσ i) _
      ((congrArg _ (M.image_internalEdgePairs i)).trans (hE i)) (g i)

/-- **Weighted inf-sup condition for the Taylor–Hood element.** For every real `σ` there is `β > 0`
such that on every mesh of `ℝᵈ`, `d ≥ 1`, whose cells satisfy `h_K ≤ σ ρ_K` and have internal edges
spanning the space, every continuous piecewise affine pressure `q` has a continuous piecewise
quadratic velocity `v`, zero on the boundary, with `∑ₗ ‖∇vₗ‖² ≤ |q|_h²` and
`β |q|_h² ≤ ∫ (div v) q`, for the seminorm `|q|_h² = ∑_K h_K² ‖∇q‖²_{L²(K)}`.
Ern–Guermond II, Lemma 54.8. -/
theorem exists_taylorHood_lift [NeZero d] (σ : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i, Submodule.span ℝ (M.internalEdgeVectors i) = ⊤) →
      ∀ q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2,
        ∃ v : Fin d → W1p0 volume M.domainOpens 2,
          (∀ l, v l ∈ M.lagrangeSubmoduleW1p0 2 M.domainOpens 2) ∧
          ∑ l, ‖W1p.gradient (v l : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            ∑ i, (M.cell i).cellDiam ^ 2 *
              ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2 ∧
          β * ∑ i, (M.cell i).cellDiam ^ 2 *
              ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2 ≤
            ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (v l : W1p volume M.domainOpens 2) x l) * W1p.value q x := by
  obtain ⟨β, hβ, h⟩ := exists_taylorHood_lift_cellwise (d := d) σ
  refine ⟨β, hβ, fun M hσ hE q hq ↦ ?_⟩
  obtain ⟨v, hv, hcell, hb⟩ := h M hσ hE q hq
  refine ⟨v, hv, ?_, hb⟩
  have hl (l : Fin d) : ‖W1p.gradient (v l : W1p volume M.domainOpens 2)‖ ^ 2 =
      ∑ i, ∫ x in (M.cell i).closedInterior,
        ‖W1p.gradient (v l : W1p volume M.domainOpens 2) x‖ ^ 2 := by
    rw [Lp.norm_sq_eq_integral_of_ae_eq .rfl]
    exact M.setIntegral_domainOpens_eq_sum ((Lp.memLp _).integrable_norm_pow two_ne_zero)
  simp only [hl]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ ↦ hcell i

/-! ### The Fortin operator -/

/-- The gradients of the components of a velocity, as an element of a Hilbert space. -/
private def velocityGradient : (Fin d → W1p0 volume M.domainOpens 2) →ₗ[ℝ]
    PiLp 2 fun _ : Fin d ↦ Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.pi fun l ↦
    W1p.gradient.toLinearMap ∘ₗ (W1p0 volume M.domainOpens 2).subtype ∘ₗ LinearMap.proj l

/-- The divergence functionals of the pressures, on families of vector fields: the pairing of the
value of the pressure with the trace of the family. -/
private def pressureFunctional : W1p volume M.domainOpens 2 →ₗ[ℝ]
    StrongDual ℝ (PiLp 2 fun _ : Fin d ↦ Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :=
  (Lp.familyTraceL.precomp ℝ ∘L (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ 2 2 ∘L
    W1p.value).toLinearMap

private theorem pressureFunctional_velocityGradient (q : W1p volume M.domainOpens 2)
    (v : Fin d → W1p0 volume M.domainOpens 2) :
    M.pressureFunctional q (M.velocityGradient v) = ∫ x in M.domainOpens,
      (∑ l, W1p.gradient (v l : W1p volume M.domainOpens 2) x l) * W1p.value q x := by
  refine (ContinuousLinearMap.lpPairing_mul_eq_integral _ _).trans (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_familyTraceL (M.velocityGradient v)] with x hx
  exact (congrArg (W1p.value q x * ·) hx).trans (mul_comm _ _)

/-- `TauCeti.SimplicialMesh.abs_setIntegral_div_mul_value_le` for `p = 2`, with the mesh-weighted
seminorm written as in the stability estimate. -/
private theorem abs_setIntegral_div_mul_value_le_sqrt (q : W1p volume M.domainOpens 2)
    (e : Fin d → W1p0 volume M.domainOpens 2) {B : Fin d → ℝ} (hB : ∀ l, 0 ≤ B l)
    (he : ∀ l, ∑ i, ((M.cell i).cellDiam⁻¹ * ‖W1p.value (W1p.restrictL
      (M.cellOpen_le_domainOpens i) (e l : W1p volume M.domainOpens 2))‖) ^ 2 ≤ B l ^ 2) :
    |∫ x in M.domainOpens,
        (∑ l, W1p.gradient (e l : W1p volume M.domainOpens 2) x l) * W1p.value q x| ≤
      (∑ l, B l) * √(∑ i, (M.cell i).cellDiam ^ 2 *
        ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2) := by
  have hq (i : Fin M.numCells) : ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2 =
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) q)‖ ^ 2 := by
    rw [Lp.norm_sq_eq_integral_of_ae_eq (W1p.gradient_restrictL_ae _ q),
      (M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← (M.cell i).coe_cellOpen]
  have h := M.abs_setIntegral_div_mul_value_le (by simp) (by simp) q e hB (by simpa using he)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow, mul_pow, hq] using h

/-- The quadratic velocity that corrects a velocity `e` with small values: it has the same
divergence against every pressure. -/
private theorem exists_taylorHood_correction [NeZero d] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i, Submodule.span ℝ (M.internalEdgeVectors i) = ⊤) →
      ∀ (e : Fin d → W1p0 volume M.domainOpens 2) (B : Fin d → ℝ), (∀ l, 0 ≤ B l) →
      (∀ l, ∑ i, ((M.cell i).cellDiam⁻¹ * ‖W1p.value (W1p.restrictL
        (M.cellOpen_le_domainOpens i) (e l : W1p volume M.domainOpens 2))‖) ^ 2 ≤ B l ^ 2) →
      ∃ v : Fin d → W1p0 volume M.domainOpens 2,
        (∀ l, v l ∈ M.lagrangeSubmoduleW1p0 2 M.domainOpens 2) ∧
        (∀ q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2,
          ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (v l : W1p volume M.domainOpens 2) x l) * W1p.value q x =
            ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (e l : W1p volume M.domainOpens 2) x l) * W1p.value q x) ∧
        ∀ l, ‖W1p.gradient (v l : W1p volume M.domainOpens 2)‖ ≤ C * ∑ m, B m := by
  obtain ⟨β, hβ, hlift⟩ := exists_taylorHood_lift (d := d) σ
  refine ⟨β⁻¹, by positivity, fun M hσ hE e B hB he ↦ ?_⟩
  let N (q : M.lagrangeSubmoduleW1p 1 M.domainOpens 2) : ℝ := √(∑ i, (M.cell i).cellDiam ^ 2 *
    ∫ x in (M.cell i).closedInterior, ‖W1p.gradient (q : W1p volume M.domainOpens 2) x‖ ^ 2)
  obtain ⟨A, hA⟩ : ∃ A : M.lagrangeSubmoduleW1p 1 M.domainOpens 2 →ₗ[ℝ]
      StrongDual ℝ (PiLp 2 fun _ : Fin d ↦ Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))),
      ∀ q, A q = M.pressureFunctional q :=
    ⟨M.pressureFunctional ∘ₗ Submodule.subtype _, fun _ ↦ rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (Fin d → M.lagrangeSubmoduleW1p0 2 M.domainOpens 2) →ₗ[ℝ]
      PiLp 2 fun _ : Fin d ↦ Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ v, G v = M.velocityGradient fun l ↦ v l :=
    ⟨M.velocityGradient ∘ₗ (Submodule.subtype _).compLeft (Fin d), fun _ ↦ rfl⟩
  have hlift' (q) : ∃ v, ‖G v‖ ≤ N q ∧ β * N q ^ 2 ≤ A q (G v) := by
    obtain ⟨v, hv, hvn, hvq⟩ := hlift M hσ hE q q.property
    refine ⟨fun l ↦ ⟨v l, hv l⟩, Real.le_sqrt_of_sq_le ?_, ?_⟩
    · rw [hG]
      exact (PiLp.norm_sq_eq_of_L2 _ _).trans_le hvn
    · rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity), hA, hG,
        pressureFunctional_velocityGradient]
      exact hvq
  choose y hyn hyq using hlift'
  have he' (q) : |A q (M.velocityGradient e)| ≤ (∑ l, B l) * N q := by
    rw [hA, pressureFunctional_velocityGradient]
    exact M.abs_setIntegral_div_mul_value_le_sqrt _ e hB he
  have : CompleteSpace G.range := FiniteDimensional.completeSpace ℝ G.range
  obtain ⟨⟨_, v, rfl⟩, hvq, hvn⟩ := LinearMap.exists_forall_apply_eq_and_norm_le_of_coercive
    ((G.range.subtypeL.precomp ℝ).toLinearMap ∘ₗ A) (fun q ↦ ⟨G (y q), y q, rfl⟩) N
    ((ContinuousLinearMap.apply ℝ ℝ (M.velocityGradient e)).toLinearMap ∘ₗ A) hβ
    (Finset.sum_nonneg fun l _ ↦ hB l) hyq hyn he'
  refine ⟨fun l ↦ v l, fun l ↦ (v l).property, fun q hq ↦ ?_, fun l ↦ ?_⟩
  · have h : A ⟨q, hq⟩ (G v) = A ⟨q, hq⟩ (M.velocityGradient e) := hvq ⟨q, hq⟩
    rwa [hA, hG, pressureFunctional_velocityGradient, pressureFunctional_velocityGradient] at h
  · have h : ‖G v‖ ≤ (∑ m, B m) / β := hvn
    rw [hG] at h
    rw [inv_mul_eq_div]
    exact (PiLp.norm_apply_le (M.velocityGradient fun l ↦ v l) l).trans h

/-- **Fortin operator of the Taylor–Hood element.** For every real `σ` there is `C ≥ 0` such that on
every mesh of `ℝᵈ`, `d ≥ 1`, with connected stars, whose cells satisfy `h_K ≤ σ ρ_K` and have
internal edges spanning the space, every velocity `u` with components in `H¹₀` of the open mesh
domain has a continuous piecewise quadratic velocity `v`, zero on the boundary, with

* `∫ (div v) q = ∫ (div u) q` for every continuous piecewise affine pressure `q`;
* `∑ₗ ‖∇vₗ‖² ≤ C ∑ₗ ‖∇uₗ‖²`.

The constant does not depend on the mesh size, and the mesh need not be quasi-uniform. By Fortin's
criterion, the inf-sup constant of the Taylor–Hood element is bounded below in terms of `C` and the
inf-sup constant of the divergence on the mesh domain. Compare Ern–Guermond II, Lemma 54.9. -/
theorem exists_taylorHood_fortin [NeZero d] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      (∀ i, Submodule.span ℝ (M.internalEdgeVectors i) = ⊤) →
      ∀ u : Fin d → W1p0 volume M.domainOpens 2,
        ∃ v : Fin d → W1p0 volume M.domainOpens 2,
          (∀ l, v l ∈ M.lagrangeSubmoduleW1p0 2 M.domainOpens 2) ∧
          (∀ q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2,
            ∫ x in M.domainOpens,
                (∑ l, W1p.gradient (v l : W1p volume M.domainOpens 2) x l) * W1p.value q x =
              ∫ x in M.domainOpens,
                (∑ l, W1p.gradient (u l : W1p volume M.domainOpens 2) x l) * W1p.value q x) ∧
          ∑ l, ‖W1p.gradient (v l : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * ∑ l, ‖W1p.gradient (u l : W1p volume M.domainOpens 2)‖ ^ 2 := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨C₀, hC₀, hI⟩ := exists_scottZhang (n := n) (p := 2) (by simp) two_pos σ
    obtain ⟨C₁, hC₁, hcorr⟩ := exists_taylorHood_correction (d := n + 1) σ
    refine ⟨((n + 1 : ℕ) * (C₁ * C₀ + C₀ + 1)) ^ 2, by positivity, fun M hσ hM hE u ↦ ?_⟩
    obtain ⟨I, hmem, -, hzero, -, hstab⟩ := hI M hσ hM
    let Iu (l : Fin (n + 1)) : W1p0 volume M.domainOpens 2 :=
      ⟨I (u l : W1p volume M.domainOpens 2), hzero _ (u l).property⟩
    set U : Fin (n + 1) → ℝ := fun l ↦ ‖W1p.gradient (u l : W1p volume M.domainOpens 2)‖
    have hU (l : Fin (n + 1)) : 0 ≤ U l := norm_nonneg _
    -- The Scott–Zhang error is corrected by a quadratic velocity.
    obtain ⟨v, hv, hvq, hvn⟩ := hcorr M hσ hE (fun l ↦ u l - Iu l) (fun l ↦ C₀ * U l)
      (fun l ↦ by positivity) fun l ↦ by
        have h := hstab (u l : W1p volume M.domainOpens 2)
        simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h
        have hi := inv_nonneg.2 (M.cell i).cellDiam_nonneg
        exact pow_le_pow_left₀ (mul_nonneg hi (norm_nonneg _))
          (le_add_of_nonneg_right (norm_nonneg _)) 2
    refine ⟨Iu + v, fun l ↦ Submodule.add_mem _
      (M.mem_lagrangeSubmoduleW1p0_iff.2 (hmem _)) (hv l), fun q hq ↦ ?_, ?_⟩
    · have h := hvq q hq
      rw [← pressureFunctional_velocityGradient, ← pressureFunctional_velocityGradient] at h ⊢
      rw [map_add, map_add, h, ← map_add, ← map_add]
      exact congrArg (fun w ↦ M.pressureFunctional q (M.velocityGradient w)) (add_sub_cancel Iu u)
    have hle (l : Fin (n + 1)) : ‖W1p.gradient ((Iu + v) l : W1p volume M.domainOpens 2)‖ ≤
        (C₁ * C₀ + C₀ + 1) * ∑ m, U m := by
      have h₁ : U l ≤ ∑ m, U m := Finset.single_le_sum (fun m _ ↦ hU m) (Finset.mem_univ l)
      have h₂ := M.norm_gradient_le_of_sum_rpow_le (by simp) hC₀ (hstab (u l))
      have h₃ := hvn l
      have h₄ := mul_le_mul_of_nonneg_left h₁ (add_nonneg hC₀ zero_le_one)
      rw [← Finset.mul_sum] at h₃
      refine (congrArg norm (map_add W1p.gradient _ _)).trans_le ((norm_add_le _ _).trans ?_)
      exact (add_le_add (h₂.trans h₄) h₃).trans_eq (by ring)
    calc _ ≤ ∑ _l : Fin (n + 1), ((C₁ * C₀ + C₀ + 1) * ∑ m, U m) ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle l) 2
      _ = (n + 1 : ℕ) * (C₁ * C₀ + C₀ + 1) ^ 2 * (∑ m, U m) ^ 2 := by simp; ring
      _ ≤ (n + 1 : ℕ) * (C₁ * C₀ + C₀ + 1) ^ 2 * ((n + 1 : ℕ) * ∑ m, U m ^ 2) := by
          gcongr
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := U)
      _ = _ := by ring

end SimplicialMesh

end TauCeti
