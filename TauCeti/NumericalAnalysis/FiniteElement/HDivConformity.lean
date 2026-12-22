/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.NumericalAnalysis.FiniteElement.Conformity

/-!
# Conformity in `H(div)` of piecewise `C¹` fields on a mesh

Let `w i` be a vector field that is `C¹` near the closed cell `K_i` of a simplicial mesh of `ℝᵈ`,
`d ≥ 1`, for each cell. If the normal components of `w i` and `w j` agree on every facet shared by
two cells `K_i` and `K_j`, then the field equal to `w i` on each `K_i` has a weak divergence on the
open mesh domain, namely the broken divergence, equal to `div (w i)` on each `K_i`
(`TauCeti.SimplicialMesh.hasWeakDivergenceOn_of_inner_facetNormal_eq`). Tangential components may
jump. This is what makes finite element spaces with continuous normal components, such as the
global Raviart–Thomas space, conforming in `H(div)`; compare
`TauCeti.SimplicialMesh.exists_W1p_of_lipschitzOnWith` for conformity in `W^{1,p}`, which needs the
whole function to be continuous.

For `d ≥ 2` the divergence theorem on each cell, applied to `φ w_i` for a test function `φ`,
leaves the fluxes of `φ w_i` through the facets. Those through boundary facets vanish with `φ`, and
those through an interior facet cancel in pairs, since the outward normals of its two cells are
opposite. For `d = 1` the facets are the vertices and the normal component is the whole field, so
the field is continuous and piecewise `C¹`, hence locally Lipschitz.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 18 (broken Sobolev spaces and jumps).
-/

public section

open Affine.Simplex MeasureTheory Module Set TopologicalSpace
open scoped Distributions Gradient RealInnerProductSpace

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)
  {w : Fin M.numCells → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [NeZero d] in
/-- The open and the closed cell carry the same Lebesgue measure. -/
private theorem restrict_cellOpen (i : Fin M.numCells) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.cell i).cellOpen =
      volume.restrict (M.cell i).closedInterior := by
  rw [(M.cell i).coe_cellOpen,
    (M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume]

omit [NeZero d] in
/-- A property holding almost everywhere on each open cell holds almost everywhere on the open
mesh domain. -/
private theorem ae_restrict_domainOpens {P : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).cellOpen, P x) :
    ∀ᵐ x ∂volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))), P x := by
  rw [M.restrict_domainOpens, M.domain_eq_iUnion]
  exact (ae_restrict_iUnion_iff _ _).2 fun i ↦ M.restrict_cellOpen i ▸ h i

omit [NeZero d] in
/-- A function agreeing almost everywhere on each open cell with a function continuous on the closed
cell is integrable on the mesh region. -/
private theorem integrableOn_domain {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} {f' : Fin M.numCells → EuclideanSpace ℝ (Fin d) → F}
    (hf : ∀ i, f =ᵐ[volume.restrict (M.cell i).cellOpen] f' i)
    (hf' : ∀ i, ContinuousOn (f' i) (M.cell i).closedInterior) :
    IntegrableOn f M.domain := by
  rw [M.domain_eq_iUnion]
  exact integrableOn_finite_iUnion.2 fun i ↦
    ((hf' i).integrableOn_compact (M.cell i).isCompact_closedInterior).congr
      (M.restrict_cellOpen i ▸ (hf i).symm)

/-- A function vanishing off the open mesh domain and agreeing almost everywhere on each open cell
with a function continuous on the closed cell is integrated cell by cell. -/
private theorem integral_eq_sum_setIntegral {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' : Fin M.numCells → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, f =ᵐ[volume.restrict (M.cell i).cellOpen] f' i)
    (hf' : ∀ i, ContinuousOn (f' i) (M.cell i).closedInterior)
    (h0 : ∀ x ∉ M.domainOpens, f x = 0) :
    ∫ x, f x = ∑ i, ∫ x in (M.cell i).closedInterior, f' i x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := M.domain) fun x hx ↦
    h0 x fun h ↦ hx (M.domainOpens_subset_domain h), M.restrict_domain,
    integral_sum_measure, tsum_fintype]
  · exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (M.restrict_cellOpen i ▸ hf i)
  rw [← M.restrict_domain]
  exact M.integrableOn_domain hf hf'

/-- The fluxes of `φ w_i` through all oriented facets cancel if `φ` vanishes on the frontier of the
mesh region and the normal components of the `w i` agree across the interior facets. -/
private theorem sum_flux_eq_zero (hn : ∀ i a j, M.neighbor i a = some j →
      ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
        ⟪w i x, (M.cell i).facetNormal a⟫ = ⟪w j x, (M.cell i).facetNormal a⟫)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ x ∈ frontier M.domain, φ x = 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      ⟪φ x • w i x, (M.cell i).facetNormal a⟫ ∂μ = 0 := by
  have hmeas (i : Fin M.numCells) (a : Fin (d + 1)) :
      MeasurableSet ((M.cell i).faceOpposite a).closedInterior :=
    ((M.cell i).faceOpposite a).isClosed_closedInterior.measurableSet
  set F : Fin M.numCells × Fin (d + 1) → ℝ := fun p ↦
    ∫ x in ((M.cell p.1).faceOpposite p.2).closedInterior,
      ⟪φ x • w p.1 x, (M.cell p.1).facetNormal p.2⟫ ∂μ
  -- The flux through a boundary facet vanishes.
  have hF (p : Fin M.numCells × Fin (d + 1)) :
      F p = (M.neighborFacet p.1 p.2).elim 0 fun _ ↦ F p := by
    cases h : M.neighborFacet p.1 p.2 with
    | some q => rfl
    | none =>
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hφ x ((M.neighborFacet_eq_none_iff.1 h).closedInterior_subset_frontier hx), zero_smul,
        inner_zero_left]
  -- The flux through an interior facet is opposite to the flux seen from the other cell.
  have hF' (p : Fin M.numCells × Fin (d + 1)) : (M.neighborFacet p.1 p.2).elim 0 F = -F p := by
    rw [hF p]
    cases h : M.neighborFacet p.1 p.2 with
    | none => simp
    | some q =>
      simp only [Option.elim_some, F]
      rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h,
        M.facetNormal_eq_neg_of_neighborFacet_eq_some h, ← integral_neg]
      refine setIntegral_congr_fun (hmeas _ _) fun x hx ↦ ?_
      simp only [inner_neg_right, real_inner_smul_left]
      rw [hn p.1 p.2 q.1 (by rw [M.neighbor_def, h, Option.map_some]) x hx]
  have hS : ∑ p, F p = -∑ p, F p := calc
    ∑ p, F p = ∑ p : Fin M.numCells × Fin (d + 1),
        (M.neighborFacet p.1 p.2).elim 0 fun _ ↦ F p := Finset.sum_congr rfl fun p _ ↦ hF p
    _ = ∑ p : Fin M.numCells × Fin (d + 1), (M.neighborFacet p.1 p.2).elim 0 F :=
      M.sum_elim_neighborFacet_comm fun p _ ↦ F p
    _ = -∑ p, F p := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ hF' p
  rw [← Fintype.sum_prod_type']
  exact self_eq_neg.1 hS

/-- In dimension one, two distinct closed cells meet only in a common vertex, that is, in a facet
of the first across which the second lies. -/
private theorem exists_neighbor_eq_some_of_mem (hd : d = 1) {i j : Fin M.numCells} (hij : j ≠ i)
    {x : EuclideanSpace ℝ (Fin d)} (hi : x ∈ (M.cell i).closedInterior)
    (hj : x ∈ (M.cell j).closedInterior) :
    ∃ a, M.neighbor i a = some j ∧ x ∈ ((M.cell i).faceOpposite a).closedInterior := by
  set S := range (M.cell i).points ∩ range (M.cell j).points
  have hx : x ∈ convexHull ℝ S := M.conforming i j ▸ ⟨hi, hj⟩
  have hcard (l : Fin M.numCells) : (range (M.cell l).points).ncard = d + 1 := by
    rw [← M.coe_cellVertices, ncard_coe_finset, M.card_cellVertices]
  have hpos : 0 < S.ncard := (ncard_pos ((finite_range _).inter_of_left _)).2
    (convexHull_nonempty_iff.1 ⟨x, hx⟩)
  have hlt : S.ncard < d + 1 := by
    -- Otherwise the two cells have the same vertices, so their open cells are not disjoint.
    refine lt_of_le_of_ne (hcard i ▸ ncard_le_ncard inter_subset_left) fun h ↦ ?_
    have h₁ : S = range (M.cell i).points :=
      eq_of_subset_of_ncard_le inter_subset_left (by rw [h, hcard])
    have h₂ : S = range (M.cell j).points :=
      eq_of_subset_of_ncard_le inter_subset_right (by rw [h, hcard])
    have h₃ := M.disjoint_interior_closedInterior hij
    rw [← convexHull_eq_closedInterior, ← convexHull_eq_closedInterior, ← h₁, ← h₂, h₁,
      convexHull_eq_closedInterior, disjoint_self] at h₃
    exact ((M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin).ne_empty h₃
  obtain ⟨a, ha⟩ := (M.cell i).exists_range_faceOpposite_points_eq_of_ncard_eq
    (S := S) inter_subset_left (by omega)
  refine ⟨a, M.neighbor_eq_some_iff.2 ⟨hij, ha ▸ inter_subset_right⟩, ?_⟩
  rwa [← convexHull_eq_closedInterior, ha]

/-- In dimension one, fields on the cells whose normal components agree across interior facets
agree wherever two closed cells meet. -/
private theorem eq_of_mem_of_mem (hd : d = 1) (hn : ∀ i a j, M.neighbor i a = some j →
      ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
        ⟪w i x, (M.cell i).facetNormal a⟫ = ⟪w j x, (M.cell i).facetNormal a⟫)
    {i j : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)} (hi : x ∈ (M.cell i).closedInterior)
    (hj : x ∈ (M.cell j).closedInterior) : w i x = w j x := by
  rcases eq_or_ne j i with rfl | hij
  · rfl
  obtain ⟨a, ha, hxa⟩ := M.exists_neighbor_eq_some_of_mem hd hij hi hj
  -- The unit normal spans the line.
  have hν : (M.cell i).facetNormal a ≠ 0 := fun h ↦ by
    simpa [h] using (M.cell i).norm_facetNormal a
  refine ext_inner_right ℝ fun y ↦ ?_
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (by rw [finrank_euclideanSpace_fin, hd] : finrank ℝ (EuclideanSpace ℝ (Fin d)) = 1) hν y
  rw [real_inner_smul_right, real_inner_smul_right, hn i a j ha x hxa]

variable {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {h : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The one-dimensional case: the fields glue to a locally Lipschitz field. -/
private theorem hasWeakDivergenceOn_of_eq_one (hd : d = 1)
    (hw : ∀ i, ∀ x ∈ (M.cell i).closedInterior, ContDiffAt ℝ 1 (w i) x)
    (hn : ∀ i a j, M.neighbor i a = some j → ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
      ⟪w i x, (M.cell i).facetNormal a⟫ = ⟪w j x, (M.cell i).facetNormal a⟫)
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).cellOpen] w i)
    (hh : ∀ i, h =ᵐ[volume.restrict (M.cell i).cellOpen] fun x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (w i) x)) :
    HasWeakDivergenceOn volume M.domainOpens g h := by
  classical
  let G (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    if hx : ∃ i, x ∈ (M.cell i).closedInterior then w hx.choose x else 0
  have hG (i) : EqOn G (w i) (M.cell i).closedInterior := fun x hx ↦ by
    have hx' : ∃ i, x ∈ (M.cell i).closedInterior := ⟨i, hx⟩
    simp only [G, dite_eq_left hx']
    exact M.eq_of_mem_of_mem hd hn hx'.choose_spec hx
  obtain ⟨K, hK⟩ := M.exists_lipschitzOnWith_of_contDiffOn (f := G) (n := 1)
    (fun i ↦ ContDiffOn.congr (fun x hx ↦ (hw i x hx).contDiffWithinAt) (hG i)) one_ne_zero
  have hloc : LocallyLipschitzOn M.domainOpens G := by
    rw [M.coe_domainOpens, M.domain_eq_iUnion]
    exact locallyLipschitzOn_interior_of_finite_closed_cover _
      (fun i ↦ (M.cell i).isClosed_closedInterior) hK
  refine (hloc.hasWeakFDerivOn_fderiv (μ := volume)).hasWeakDivergenceOn.congr_ae
    (M.ae_restrict_domainOpens fun i ↦ ?_) (M.ae_restrict_domainOpens fun i ↦ ?_)
  · filter_upwards [hg i, ae_restrict_mem (M.cell i).cellOpen.isOpen.measurableSet] with x hx hxi
    rw [hx, hG i ((M.cell i).cellOpen_subset_closedInterior hxi)]
  · filter_upwards [hh i, ae_restrict_mem (M.cell i).cellOpen.isOpen.measurableSet] with x hx hxi
    rw [hx, (((hG i).mono (M.cell i).cellOpen_subset_closedInterior).eventuallyEq_of_mem
      ((M.cell i).cellOpen.isOpen.mem_nhds hxi)).fderiv_eq]

/-- **Conformity in `H(div)`.** On a simplicial mesh of `ℝᵈ`, `d ≥ 1`, let `w i` be a vector field
that is `C¹` at every point of the closed cell `i`, for each `i`. Suppose that on every facet
shared by two cells the normal components of their fields agree. Then a field equal to `w i` almost
everywhere on each open cell has a weak divergence on the open mesh domain, equal to the classical
divergence of `w i` almost everywhere on each open cell. -/
theorem hasWeakDivergenceOn_of_inner_facetNormal_eq
    (hw : ∀ i, ∀ x ∈ (M.cell i).closedInterior, ContDiffAt ℝ 1 (w i) x)
    (hn : ∀ i a j, M.neighbor i a = some j → ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
      ⟪w i x, (M.cell i).facetNormal a⟫ = ⟪w j x, (M.cell i).facetNormal a⟫)
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).cellOpen] w i)
    (hh : ∀ i, h =ᵐ[volume.restrict (M.cell i).cellOpen] fun x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (w i) x)) :
    HasWeakDivergenceOn volume M.domainOpens g h := by
  rcases (NeZero.one_le (n := d)).eq_or_lt with hd | hd
  · exact M.hasWeakDivergenceOn_of_eq_one hd.symm hw hn hg hh
  have hwc (i) : ContinuousOn (w i) (M.cell i).closedInterior := fun x hx ↦
    (hw i x hx).continuousAt.continuousWithinAt
  have hdc (i) : ContinuousOn (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (w i) x)) (M.cell i).closedInterior := fun x hx ↦ by
    simpa only [Function.comp_def, traceCLM_apply] using
      ((traceCLM ℝ (EuclideanSpace ℝ (Fin d))).continuous.continuousAt.comp
        ((hw i x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  refine hasWeakDivergenceOn_iff.2
    ⟨((M.integrableOn_domain hg hwc).mono_set M.domainOpens_subset_domain).locallyIntegrableOn,
      ((M.integrableOn_domain hh hdc).mono_set M.domainOpens_subset_domain).locallyIntegrableOn,
      fun φ ↦ ?_⟩
  have hφg : Continuous (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    simpa using (TestFunction.gradientCLM φ).continuous
  have hi1 (i) : ContinuousOn (fun x ↦ ⟪w i x, ∇ φ x⟫) (M.cell i).closedInterior :=
    (hwc i).inner hφg.continuousOn
  have hi2 (i) : ContinuousOn (fun x ↦ φ x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (w i) x)) (M.cell i).closedInterior := φ.continuous.continuousOn.mul (hdc i)
  rw [eq_neg_iff_add_eq_zero,
    M.integral_eq_sum_setIntegral (fun i ↦ (hg i).mono fun x hx ↦ by simp only [hx]) hi1
      fun x hx ↦ by rw [gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h),
        inner_zero_right],
    M.integral_eq_sum_setIntegral (fun i ↦ (hh i).mono fun x hx ↦ by simp only [hx]) hi2
      fun x hx ↦ by rw [φ.zero_on_compl hx, Pi.zero_apply, zero_mul],
    ← Finset.sum_add_distrib, ← M.sum_flux_eq_zero hn (φ := φ)
      (fun x hx ↦ φ.zero_on_compl fun h ↦ hx.2 (M.coe_domainOpens ▸ h)) μHE[d - 1]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcpt := (M.cell i).isCompact_closedInterior
  -- The divergence theorem on the cell for `φ • w i`, and the Leibniz rule.
  rw [← integral_add ((hi1 i).integrableOn_compact hcpt) ((hi2 i).integrableOn_compact hcpt),
    ← (M.cell i).setIntegral_trace_fderiv_eq_sum_setIntegral_inner finrank_euclideanSpace_fin hd
      (u := fun x ↦ φ x • w i x)
      fun x hx ↦ (φ.contDiff.of_le (by simp)).contDiffAt.smul (hw i x hx)]
  refine setIntegral_congr_fun hcpt.measurableSet fun x hx ↦ ?_
  rw [trace_fderiv_smul (φ.contDiff.differentiable (by simp) x)
    ((hw i x hx).differentiableAt one_ne_zero), add_comm, inner_gradient_right]
  simp

end SimplicialMesh

end TauCeti
