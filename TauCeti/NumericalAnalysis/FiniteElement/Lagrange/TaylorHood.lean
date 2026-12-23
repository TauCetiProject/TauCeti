/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.DivergenceFree
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling

/-!
# Pressure gradients controlled by the Taylor–Hood element

The Taylor–Hood element for the Stokes problem approximates each velocity component by continuous
piecewise quadratic functions vanishing on the boundary, and the pressure by continuous piecewise
affine functions. This file proves its stability with respect to the mesh-weighted seminorm
`|q|_h² = ∑_K h_K² ‖∇q‖²_{L²(K)}` of the pressure: on meshes with `h_K ≤ σ ρ_K`, every pressure `q`
has a velocity `v` with `‖∇v‖_{L²} ≤ |q|_h` and `β |q|_h² ≤ ∫ (div v) q`, where `β > 0` depends only
on `σ` and on the dimension.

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

## Main results

* `TauCeti.SimplicialMesh.exists_taylorHood_lift_cellwise`: the velocity `v`, with
  `‖∇v‖_{L²(K)} ≤ h_K ‖∇q‖_{L²(K)}` on every cell.
* `TauCeti.SimplicialMesh.exists_taylorHood_lift`: the same with the bound on the whole domain.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 54.8.
* M. Bercovier and O. Pironneau, *Error estimates for finite element method solution of the Stokes
  problem in the primitive variables*, Numer. Math. 33 (1979), 211–224.
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace Affine
open scoped ENNReal Gradient InnerProductSpace

namespace TauCeti

/-- Finitely many vectors `eₖ` being given, the values of a linear form on any spanning subfamily
control its norm, with a constant independent of the subfamily. -/
private theorem exists_sq_opNorm_le_sum_sq {κ F : Type*} [Finite κ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : κ → F) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset κ, Submodule.span ℝ (e '' s) = ⊤ → ∀ D : F →L[ℝ] ℝ,
      ‖D‖ ^ 2 ≤ C * ∑ k ∈ s, D (e k) ^ 2 := by
  classical
  have := Fintype.ofFinite κ
  have h (s : Finset κ) : ∃ C : ℝ, 0 ≤ C ∧ (Submodule.span ℝ (e '' s) = ⊤ → ∀ D : F →L[ℝ] ℝ,
      ‖D‖ ^ 2 ≤ C * ∑ k ∈ s, D (e k) ^ 2) := by
    by_cases hs : Submodule.span ℝ (e '' s) = ⊤
    swap
    · exact ⟨0, le_rfl, fun h ↦ (hs h).elim⟩
    let T : (F →L[ℝ] ℝ) →ₗ[ℝ] (EuclideanSpace ℝ s) :=
      { toFun D := WithLp.toLp 2 fun k ↦ D (e k)
        map_add' D D' := by ext; simp
        map_smul' c D := by ext; simp }
    have hT : LinearMap.ker T = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun D hD ↦ ContinuousLinearMap.coe_injective ?_
      refine LinearMap.ext_on hs ?_
      rintro _ ⟨k, hk, rfl⟩
      simpa [T] using congrFun (congrArg WithLp.ofLp hD) ⟨k, hk⟩
    obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hT
    refine ⟨(K : ℝ) ^ 2, by positivity, fun _ D ↦ ?_⟩
    have hD : ‖D‖ ≤ K * ‖T D‖ := by simpa using hK.le_mul_dist D 0
    calc ‖D‖ ^ 2 ≤ (K * ‖T D‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
      _ = K ^ 2 * ∑ k ∈ s, D (e k) ^ 2 := by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort s]
        simp [T]
  choose C hC hCs using h
  refine ⟨∑ s, C s + 1, by positivity [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ hC s],
    fun s hs D ↦ (hCs s hs D).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [Finset.single_le_sum (fun s _ ↦ hC s) (Finset.mem_univ s)]

variable {d : ℕ}

/-- The cell map carries the vertices of the reference simplex to those of the cell. -/
private theorem cellMap_refSimplex_points (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (a : Fin (d + 1)) : K.cellMap ((refSimplex d).points a) = K.points a := by
  have h := (refSimplex d).map_points K.cellMap K.cellMap_injective
  rw [K.refSimplex_map_cellMap] at h
  exact (congrFun h a).symm

/-- The cell map transports the barycentric coordinates of the reference simplex to those of the
cell. -/
private theorem coord_cellMap (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hK : affineSpan ℝ (range K.points) = ⊤)
    (hR : affineSpan ℝ (range (refSimplex d).points) = ⊤) (a : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    (K.affineBasis hK).coord a (K.cellMap x) = ((refSimplex d).affineBasis hR).coord a x := by
  exact AffineBasis.coord_apply_of_forall_apply_eq _ _ (by simp [cellMap_refSimplex_points]) a x

/-- On a cell with `h_K ≤ σ ρ_K`, the values of a linear form on the vectors along a spanning set of
edges control `h_K` times its norm. -/
private theorem exists_sq_cellDiam_mul_sq_opNorm_le [NeZero d] (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ s : Finset (Fin (d + 1) × Fin (d + 1)),
      Submodule.span ℝ ((fun e : Fin (d + 1) × Fin (d + 1) ↦
        K.points e.1 - K.points e.2) '' s) = ⊤ →
      ∀ D : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
        K.cellDiam ^ 2 * ‖D‖ ^ 2 ≤ C * ∑ e ∈ s, D (K.points e.1 - K.points e.2) ^ 2 := by
  obtain ⟨C, hC, hCs⟩ := exists_sq_opNorm_le_sum_sq fun e : Fin (d + 1) × Fin (d + 1) ↦
    (refSimplex d).points e.1 - (refSimplex d).points e.2
  let δ := 4 * Metric.diam (fullSimplex d) * σ
  refine ⟨(δ ^ 2 + 1) * C, by positivity, fun K hK s hs D ↦ ?_⟩
  have hJ (e : Fin (d + 1) × Fin (d + 1)) :
      K.cellJacobian ((refSimplex d).points e.1 - (refSimplex d).points e.2) =
        K.points e.1 - K.points e.2 := by
    rw [Simplex.cellJacobian_apply, ← vsub_eq_sub, AffineMap.linear_apply_vsub,
      cellMap_refSimplex_points, cellMap_refSimplex_points, vsub_eq_sub]
  have hs' : Submodule.span ℝ ((fun e : Fin (d + 1) × Fin (d + 1) ↦
      (refSimplex d).points e.1 - (refSimplex d).points e.2) '' s) = ⊤ := by
    have h := congrArg (Submodule.map K.cellJacobian.symm.toLinearEquiv.toLinearMap) hs
    rw [Submodule.map_span, ← image_comp, Submodule.map_top, LinearEquiv.range] at h
    rw [← h]
    refine congrArg _ (image_congr fun e _ ↦ ?_)
    exact ((ContinuousLinearEquiv.symm_apply_eq _).2 (hJ e).symm).symm
  have h := hCs s hs' (D.comp K.cellJacobian.toContinuousLinearMap)
  have hD : K.cellDiam * ‖D‖ ≤ δ * ‖D.comp K.cellJacobian.toContinuousLinearMap‖ := by
    have h1 : (D.comp K.cellJacobian.toContinuousLinearMap).comp
        K.cellJacobian.symm.toContinuousLinearMap = D := by
      ext; simp
    have h2 := ContinuousLinearMap.opNorm_comp_le (D.comp K.cellJacobian.toContinuousLinearMap)
      K.cellJacobian.symm.toContinuousLinearMap
    rw [h1] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (K.norm_cellJacobian_symm_le_of_cellDiam_le hK)
      (norm_nonneg _))
    rw [mul_div_assoc', le_div_iff₀ K.cellDiam_pos] at h3
    linarith
  calc K.cellDiam ^ 2 * ‖D‖ ^ 2 = (K.cellDiam * ‖D‖) ^ 2 := by ring
    _ ≤ (δ * ‖D.comp K.cellJacobian.toContinuousLinearMap‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity [K.cellDiam_nonneg]) hD 2
    _ ≤ (δ ^ 2 + 1) * ‖D.comp K.cellJacobian.toContinuousLinearMap‖ ^ 2 := by
        nlinarith [sq_nonneg ‖D.comp K.cellJacobian.toContinuousLinearMap‖]
    _ ≤ (δ ^ 2 + 1) * (C * ∑ e ∈ s, D (K.points e.1 - K.points e.2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (by positivity)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hJ]
    _ = _ := (mul_assoc ..).symm

/-- The change of variables from a cell to the reference simplex. -/
private theorem setIntegral_closedInterior_eq_abs_det_mul
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in K.closedInterior, f x = |K.cellJacobian.toContinuousLinearMap.det| *
      ∫ x in fullSimplex d, f (K.cellMap x) := by
  rw [← K.cellMap_image_fullSimplex, integral_image_eq_integral_abs_det_fderiv_smul volume
    (isCompact_fullSimplex d).measurableSet (f' := fun _ ↦ K.cellJacobian.toContinuousLinearMap)
    (fun x _ ↦ ?_) K.cellMap_injective.injOn]
  · simp [integral_const_mul]
  · rw [K.coe_cellMap_eq_comp]
    exact (K.cellJacobian.hasFDerivAt.add_const (K.points 0)).hasFDerivWithinAt

/-- The integral over a cell of a product of two barycentric coordinates is at least a fixed
multiple of the volume of the cell. -/
private theorem exists_mul_volume_le_setIntegral_coord_mul_coord [NeZero d] :
    ∃ m : ℝ, 0 < m ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      (hK : affineSpan ℝ (range K.points) = ⊤) (a b : Fin (d + 1)),
      m * volume.real K.closedInterior ≤
        ∫ x in K.closedInterior, (K.affineBasis hK).coord a x * (K.affineBasis hK).coord b x := by
  have hR := (refSimplex d).affineSpan_eq_top finrank_euclideanSpace_fin
  have hcont (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (hK) (a : Fin (d + 1)) :
      Continuous ((K.affineBasis hK).coord a) := AffineMap.continuous_of_finiteDimensional _
  let I (a b : Fin (d + 1)) : ℝ := ∫ x in fullSimplex d,
    ((refSimplex d).affineBasis hR).coord a x * ((refSimplex d).affineBasis hR).coord b x
  have hpos {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
      (h0 : ∀ x ∈ (refSimplex d).closedInterior, 0 ≤ f x)
      (h1 : ∀ x ∈ (refSimplex d).interior, 0 < f x) : 0 < ∫ x in fullSimplex d, f x := by
    rw [← closedInterior_refSimplex, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem (refSimplex d).isClosed_closedInterior.measurableSet).mono h0)
      (hf.continuousOn.integrableOn_compact (refSimplex d).isCompact_closedInterior)]
    refine ((refSimplex d).cellOpen.isOpen.measure_pos volume
      ((refSimplex d).cellOpen_nonempty hR)).trans_le (measure_mono fun x hx ↦ ?_)
    refine ⟨?_, (refSimplex d).cellOpen_subset_closedInterior hx⟩
    rw [(refSimplex d).coe_cellOpen_eq_interior hR] at hx
    exact (h1 x hx).ne'
  have hI (a b) : 0 < I a b := hpos ((hcont _ hR a).mul (hcont _ hR b))
    (fun x hx ↦ by
      have := (Simplex.mem_closedInterior_iff_coord_nonneg _ hR).1 hx
      exact mul_nonneg (this a) (this b))
    (fun x hx ↦ by
      have := (Simplex.mem_interior_iff_coord_pos _ hR).1 hx
      exact mul_pos (this a) (this b))
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1)))
    (fun p ↦ I p.1 p.2) Finset.univ_nonempty
  have hV : 0 < volume.real (fullSimplex d) := by
    simpa using hpos (continuous_const (y := (1 : ℝ))) (fun _ _ ↦ zero_le_one) fun _ _ ↦ one_pos
  refine ⟨I p.1 p.2 / volume.real (fullSimplex d), div_pos (hI _ _) hV, fun K hK a b ↦ ?_⟩
  have h1 := setIntegral_closedInterior_eq_abs_det_mul K fun _ ↦ 1
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [setIntegral_closedInterior_eq_abs_det_mul, h1]
  simp only [coord_cellMap K hK hR]
  calc _ = |K.cellJacobian.toContinuousLinearMap.det| * I p.1 p.2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp (a, b) (Finset.mem_univ _)) (abs_nonneg _)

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
  obtain ⟨C, hC, hCs⟩ := exists_sq_cellDiam_mul_sq_opNorm_le (d := d) σ
  obtain ⟨m, hm, hms⟩ := exists_mul_volume_le_setIntegral_coord_mul_coord (d := d)
  refine ⟨m / C, by positivity, fun K hK hσ s hs g ↦ ?_⟩
  have hint (e : Fin (d + 1) × Fin (d + 1)) : IntegrableOn (fun x ↦
      ⟪g, K.points e.1 - K.points e.2⟫_ℝ ^ 2 *
        ((K.affineBasis hK).coord e.1 x * (K.affineBasis hK).coord e.2 x))
      K.closedInterior volume :=
    (continuous_const.mul ((AffineMap.continuous_of_finiteDimensional _).mul
      (AffineMap.continuous_of_finiteDimensional _))).continuousOn.integrableOn_compact
        K.isCompact_closedInterior
  have h := hCs K hσ s hs (innerSL ℝ g)
  simp only [innerSL_apply_norm, innerSL_apply_apply] at h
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

/-- An affine function has its linear part as derivative. -/
private theorem hasFDerivAt_affineMap (A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt A A.linear.toContinuousLinearMap x :=
  ContinuousAffineMap.hasFDerivAt ⟨A, A.continuous_of_finiteDimensional⟩

/-- The gradient of `∑ₐ ∑_b cₐ_b λₐ λ_b` in the interior of a cell is at most
`2 (d + 1)² ρ_K⁻¹ max |cₐ_b|`. -/
private theorem norm_gradient_le_of_eqOn_sum_coord_mul_coord [NeZero d]
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (hK : affineSpan ℝ (range K.points) = ⊤)
    {c : Fin (d + 1) → Fin (d + 1) → ℝ} {B : ℝ} (hc : ∀ a b, |c a b| ≤ B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x ∈ K.closedInterior, f x = ∑ a, ∑ b,
      c a b * ((K.affineBasis hK).coord a x * (K.affineBasis hK).coord b x))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior K.closedInterior) :
    ‖∇ f x‖ ≤ 2 * (d + 1) ^ 2 * B * K.cellInball⁻¹ := by
  let l := (K.affineBasis hK).coord
  have hd : HasFDerivAt f (∑ a, ∑ b, c a b • (l a x • (l b).linear.toContinuousLinearMap +
      l b x • (l a).linear.toContinuousLinearMap)) x := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hx) hf)
    exact HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
      ((hasFDerivAt_affineMap (l a) x).mul (hasFDerivAt_affineMap (l b) x)).const_mul (c a b)
  have hx0 := (K.mem_closedInterior_iff_coord_nonneg hK).1 (interior_subset hx)
  have hx1 (a : Fin (d + 1)) : ‖l a x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hx0 a), ← (K.affineBasis hK).sum_coord_apply_eq_one x]
    exact Finset.single_le_sum (fun b _ ↦ hx0 b) (Finset.mem_univ a)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0 0)
  have hterm (a b : Fin (d + 1)) : ‖l a x • (l b).linear.toContinuousLinearMap‖ ≤
      K.cellInball⁻¹ := by
    rw [norm_smul]
    exact (mul_le_mul (hx1 a) (K.norm_linear_coord_le hK b) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [gradient, LinearIsometryEquiv.norm_map, hd.fderiv]
  calc _ ≤ ∑ _a : Fin (d + 1), ∑ _b : Fin (d + 1), B * (K.cellInball⁻¹ + K.cellInball⁻¹) :=
        norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ by
          rw [norm_smul]
          exact mul_le_mul (hc a b) (norm_add_le_of_le (hterm a b) (hterm b a)) (norm_nonneg _) hB
    _ = _ := by simp; ring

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
  simp [internalEdgePairs, mem_internalEdgeVectors]

/-- A property that holds almost everywhere on the open mesh domain holds almost everywhere on each
closed cell, where moreover almost every point is interior. -/
private theorem ae_restrict_cell {i : Fin M.numCells} {P : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ x ∂volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))), P x) :
    ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
      x ∈ interior (M.cell i).closedInterior ∧ P x := by
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume]
  exact (ae_restrict_mem isOpen_interior.measurableSet).and
    (ae_restrict_of_ae_restrict_of_subset (M.interior_closedInterior_subset_domainOpens i) h)

/-- On every cell the weak gradient of a piecewise affine Sobolev function `q` is a constant `g`,
which gives the increments of the continuous representative `Q` of `q`. -/
private theorem exists_const_gradient {q : W1p volume M.domainOpens 2}
    (hq : q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2) :
    ∃ Q : EuclideanSpace ℝ (Fin d) → ℝ, ∀ i, ∃ g : EuclideanSpace ℝ (Fin d),
      (∀ᵐ x ∂volume.restrict (M.cell i).closedInterior, W1p.gradient q x = g) ∧
        ∀ x ∈ (M.cell i).closedInterior, ∀ y ∈ (M.cell i).closedInterior,
          Q x - Q y = ⟪g, x - y⟫_ℝ := by
  obtain ⟨Q, hQ, hqQ⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp hq
  have hg := M.gradient_lagrangeEquivW1p_ae (p := 2) ⟨Q, hQ⟩
  rw [(M.coe_lagrangeEquivW1p_eq_iff ⟨Q, hQ⟩ q).2 hqQ] at hg
  refine ⟨Q, fun i ↦ ?_⟩
  obtain ⟨r, hr, hQr⟩ := (M.mem_lagrangeSpace_iff.mp hQ).2 i
  obtain ⟨A, rfl⟩ := mem_polynomialsDegLE_one_iff.1 hr
  let g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    A.linear.toContinuousLinearMap
  have hA (x : EuclideanSpace ℝ (Fin d)) : ∇ A x = g := by
    rw [gradient, (hasFDerivAt_affineMap A x).fderiv]
  refine ⟨g, (M.ae_restrict_cell hg).mono fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hx.2, (hQr.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hx.1)).gradient_eq, hA]
  · rw [hQr hx, hQr hy, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
      ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, vsub_eq_sub]

/-- A piecewise quadratic function `∑ₐ ∑_b G(pₐ, p_b) λₐ λ_b` vanishes on the boundary if `G`
vanishes on the edges contained in the boundary. -/
private theorem eqOn_zero_frontier_of_eq_sum [NeZero d]
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ y z, segment ℝ y z ⊆ frontier M.domain → G y z = 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, ∀ x ∈ (M.cell i).closedInterior,
      f x = ∑ a, ∑ b, G ((M.cell i).points a) ((M.cell i).points b) *
        (((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord a x *
          ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord b x)) :
    EqOn f 0 (frontier M.domain) := by
  intro x hx
  obtain ⟨i, j, hxj, hj⟩ := M.mem_frontier_domain_iff.1 hx
  have hxj' := ((M.cell i).mem_closedInterior_faceOpposite_iff_coord
    (M.affineSpan_cell_eq_top i) j).1 hxj
  rw [hf i x (((M.cell i).mem_closedInterior_iff_coord_nonneg (M.affineSpan_cell_eq_top i)).2
    hxj'.1)]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases ha : a = j
  · simp [ha, hxj'.2]
  by_cases hb : b = j
  · simp [hb, hxj'.2]
  have hmem {c : Fin (d + 1)} (hc : c ≠ j) :
      (M.cell i).points c ∈ ((M.cell i).faceOpposite j).closedInterior :=
    (Affine.Simplex.point_mem_closedInterior_faceOpposite_iff _).2 hc
  rw [hG _ _ (((Affine.Simplex.convex_closedInterior _).segment_subset (hmem ha) (hmem hb)).trans
    hj), zero_mul]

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
  refine ⟨fun hσ l ↦ ?_, ?_⟩
  · refine (M.ae_restrict_cell (hv' l)).mono fun x hx ↦ ?_
    rw [hx.2]
    have hc (a b : Fin (d + 1)) :
        |M.edgeCoeff t Q l ((M.cell i).points a) ((M.cell i).points b)| ≤
          t * (‖g‖ * (M.cell i).cellDiam ^ 2) := by
      refine (M.abs_edgeCoeff_le ht (hgp a b) l).trans ?_
      rw [← dist_eq_norm]
      gcongr
      exact (M.cell i).dist_le_cellDiam ((M.cell i).point_mem_closedInterior a)
        ((M.cell i).point_mem_closedInterior b)
    refine (norm_gradient_le_of_eqOn_sum_coord_mul_coord _ (M.affineSpan_cell_eq_top i) hc
      (hfG l i) hx.1).trans ?_
    have h := (mul_inv_le_iff₀ (M.cell i).cellInball_pos).2 hσ
    have hd := (M.cell i).cellDiam_nonneg
    calc _ = 2 * (d + 1) ^ 2 * t * ((M.cell i).cellDiam * ‖g‖) *
          ((M.cell i).cellDiam * (M.cell i).cellInball⁻¹) := by ring
      _ ≤ 2 * (d + 1) ^ 2 * t * ((M.cell i).cellDiam * ‖g‖) * σ := by gcongr
      _ = _ := by ring
  · refine (ae_all_iff.2 fun l ↦ M.ae_restrict_cell (i := i) (hv l)).mono fun x hx ↦ ?_
    simp only [fun l ↦ (hx l).2.trans (hfG l i x (interior_subset (hx l).1)), Finset.mul_sum,
      edgeForm, internalEdgePairs]
    rw [Finset.sum_comm, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [M.sum_mul_edgeCoeff t (hgp a b)]
    split_ifs <;> simp_all [mul_assoc]

/-- Integration by parts for `∫ (div v) q`, with the integrability of the resulting integrand. -/
private theorem setIntegral_sum_gradient_mul_value {v : Fin d → W1p0 volume M.domainOpens 2}
    (q : W1p volume M.domainOpens 2) :
    IntegrableOn (fun x ↦ ∑ l, W1p.gradient q x l *
        W1p.value (v l : W1p volume M.domainOpens 2) x) M.domainOpens volume ∧
      ∫ x in M.domainOpens, (∑ l, W1p.gradient (v l : W1p volume M.domainOpens 2) x l) *
          W1p.value q x =
        -∫ x in M.domainOpens, ∑ l, W1p.gradient q x l *
          W1p.value (v l : W1p volume M.domainOpens 2) x := by
  have hint (u w : W1p volume M.domainOpens 2) (l : Fin d) :
      Integrable (fun x ↦ W1p.gradient u x l * W1p.value w x)
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa [EuclideanSpace.inner_single_right, Pi.mul_def] using
      ((Lp.memLp (W1p.gradient u)).inner_const
        (EuclideanSpace.single l (1 : ℝ))).integrable_mul (Lp.memLp (W1p.value w))
  refine ⟨integrable_finsetSum _ fun l _ ↦ hint q (v l) l, ?_⟩
  have hΩ : Bornology.IsBounded (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) :=
    M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun l _ ↦ hint (v l) q l,
    integral_finsetSum _ fun l _ ↦ hint q (v l) l, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ eq_neg_of_add_eq_zero_left ?_
  have : IsFiniteMeasure (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have h :=
    W1p.setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero
    (σ := fun _ ↦ EuclideanSpace.single l (1 : ℝ)) (memLp_const _) (fun ψ ↦ by
      simpa only [real_inner_comm] using W1p0.setIntegral_inner_gradient_eq_zero hΩ ψ
        (EuclideanSpace.single l (1 : ℝ))) q (v l)
  simpa [EuclideanSpace.inner_single_left, mul_comm] using h

/-- An integral over the open mesh domain is the sum of the integrals over the cells. -/
private theorem setIntegral_domainOpens_eq [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f M.domainOpens volume) :
    ∫ x in M.domainOpens, f x = ∑ i, ∫ x in (M.cell i).closedInterior, f x := by
  rw [IntegrableOn, M.restrict_domainOpens, M.restrict_domain] at hf
  rw [M.restrict_domainOpens, M.restrict_domain, integral_sum_measure hf, tsum_fintype]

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
  obtain ⟨hint, hibp⟩ := M.setIntegral_sum_gradient_mul_value (v := v) q
  rw [hibp, M.setIntegral_domainOpens_eq hint, ← Finset.sum_neg_distrib, Finset.mul_sum]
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
  obtain ⟨Q, hQ⟩ := M.exists_const_gradient hq
  choose g hgq hgQ using hQ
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
    exact M.setIntegral_domainOpens_eq ((Lp.memLp _).integrable_norm_pow two_ne_zero)
  simp only [hl]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ ↦ hcell i

end SimplicialMesh

end TauCeti
