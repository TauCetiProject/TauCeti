/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.NumericalAnalysis.FiniteElement.Conformity

/-!
# Conformity in `H(div)` of piecewise `C¹` fields on a mesh

Let `w i` be a vector field that is `C¹` near the closed cell `K_i` of a simplicial mesh of `ℝᵈ`,
`d ≥ 1`, for each cell. If the normal components of `w i` and `w j` agree on every facet shared by
two cells `K_i` and `K_j`, then a field that equals `w i` almost everywhere on each cell `K_i` has a
weak divergence on the open mesh domain, namely the broken divergence, which equals `div (w i)`
almost everywhere on each `K_i`
(`TauCeti.SimplicialMesh.hasWeakDivergenceOn_of_inner_facetNormal_eq`). Tangential components may
jump, so the field and its divergence have in general no single value on a shared facet; since
facets are null sets, this does not matter. For the same reason it makes no difference whether the
cells are taken open or closed.

The case of polynomial fields (`TauCeti.SimplicialMesh.hasWeakDivergenceOn_of_normalComp_eq`)
computes the divergence as the formal divergence of the polynomials. In particular the global
Raviart–Thomas spaces `TauCeti.SimplicialMesh.rtFamilies` are conforming in `H(div)`
(`TauCeti.SimplicialMesh.hasWeakDivergenceOn_of_mem_rtFamilies`), so that their members serve as
discrete fluxes in mixed methods. Compare
`TauCeti.SimplicialMesh.exists_W1p_of_lipschitzOnWith` for conformity in `W^{1,p}`, which needs the
whole function to be continuous.

For `d ≥ 2` the divergence theorem on each cell, applied to `φ w_i` for a test function `φ`,
leaves the fluxes of `φ w_i` through the facets. Those through boundary facets vanish with `φ`, and
those through an interior facet cancel in pairs, since the outward normals of its two cells are
opposite. For `d = 1` the facets are the vertices and the normal component determines the field, so
the field is continuous and piecewise `C¹`, hence locally Lipschitz.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 18 (broken Sobolev spaces and jumps).
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, (51.21), p. 387.
-/

public section

open Affine.Simplex MeasureTheory Module MvPolynomial Set TopologicalSpace
open scoped Distributions Gradient RealInnerProductSpace

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)
  {w : Fin M.numCells → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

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
      rw [hn p.1 p.2 q.1 (M.neighbor_eq_some_of_neighborFacet_eq_some h) x hx]
  have hS : ∑ p, F p = -∑ p, F p := calc
    ∑ p, F p = ∑ p : Fin M.numCells × Fin (d + 1),
        (M.neighborFacet p.1 p.2).elim 0 fun _ ↦ F p := Finset.sum_congr rfl fun p _ ↦ hF p
    _ = ∑ p : Fin M.numCells × Fin (d + 1), (M.neighborFacet p.1 p.2).elim 0 F :=
      M.sum_elim_neighborFacet_comm fun p _ ↦ F p
    _ = -∑ p, F p := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ hF' p
  rw [← Fintype.sum_prod_type']
  exact self_eq_neg.1 hS

/-- In dimension one, fields on the cells whose normal components agree across interior facets
agree wherever two closed cells meet. -/
private theorem eq_of_mem_of_mem (hd : d = 1) (hn : ∀ i a j, M.neighbor i a = some j →
      ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
        ⟪w i x, (M.cell i).facetNormal a⟫ = ⟪w j x, (M.cell i).facetNormal a⟫)
    {i j : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)} (hi : x ∈ (M.cell i).closedInterior)
    (hj : x ∈ (M.cell j).closedInterior) : w i x = w j x := by
  rcases eq_or_ne j i with rfl | hij
  · rfl
  obtain ⟨a, ha, hxa⟩ := M.exists_neighbor_eq_some_of_dim_eq_one hd hij hi hj
  -- The unit normal spans the line.
  have hν : (M.cell i).facetNormal a ≠ 0 := fun h ↦ by
    simpa [h] using (M.cell i).norm_facetNormal a
  refine ext_inner_right ℝ fun y ↦ ?_
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (by rw [finrank_euclideanSpace_fin, hd] : finrank ℝ (EuclideanSpace ℝ (Fin d)) = 1) hν y
  rw [real_inner_smul_right, real_inner_smul_right, hn i a j ha x hxa]

variable {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {h : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The one-dimensional case of conformity: the fields glue to a locally Lipschitz field. -/
private theorem hasWeakDivergenceOn_of_dim_eq_one (hd : d = 1)
    (hw : ∀ i, ∀ x ∈ (M.cell i).closedInterior, ContDiffAt ℝ 1 (w i) x)
    (hn : ∀ i a j, M.neighbor i a = some j → ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
      ⟪w i x, (M.cell i).facetNormal a⟫ = ⟪w j x, (M.cell i).facetNormal a⟫)
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).closedInterior] w i)
    (hh : ∀ i, h =ᵐ[volume.restrict (M.cell i).closedInterior] fun x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (w i) x)) :
    HasWeakDivergenceOn volume M.domainOpens g h := by
  obtain ⟨G, hG, -⟩ := M.exists_eqOn_closedInterior_of_compatible (f := w)
    (fun _ _ _ hx ↦ M.eq_of_mem_of_mem hd hn hx.1 hx.2) 0
  obtain ⟨K, hK⟩ := M.exists_lipschitzOnWith_of_contDiffOn (f := G) (n := 1)
    (fun i ↦ ContDiffOn.congr (fun x hx ↦ (hw i x hx).contDiffWithinAt) (hG i)) one_ne_zero
  have hloc : LocallyLipschitzOn M.domainOpens G := by
    rw [M.coe_domainOpens, M.domain_eq_iUnion]
    exact locallyLipschitzOn_interior_of_finite_closed_cover _
      (fun i ↦ (M.cell i).isClosed_closedInterior) hK
  -- The glued field and its classical derivative agree with `g` and `h` inside almost every cell.
  have hae : ∀ᵐ x ∂volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))),
      G x = g x ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ G x) = h x := by
    refine M.ae_restrict_domainOpens_iff.2 fun i ↦ ?_
    have hi := (M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume
    filter_upwards [hg i, hh i, hi ▸ ae_restrict_mem isOpen_interior.measurableSet]
      with x hgx hhx hx
    rw [hgx, hhx, hG i (interior_subset hx),
      ((hG i).eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hx)).fderiv_eq]
    exact ⟨rfl, rfl⟩
  exact (hloc.hasWeakFDerivOn_fderiv (μ := volume)).hasWeakDivergenceOn.congr_ae
    (hae.mono fun _ hx ↦ hx.1) (hae.mono fun _ hx ↦ hx.2)

/-- **Conformity in `H(div)`.** On a simplicial mesh of `ℝᵈ`, `d ≥ 1`, let `w i` be a vector field
that is `C¹` at every point of the closed cell `i`, for each `i`. Suppose that on every facet
shared by two cells the normal components of their fields agree. Then a field equal to `w i` almost
everywhere on each cell has a weak divergence on the open mesh domain, equal to the classical
divergence of `w i` almost everywhere on each cell. -/
theorem hasWeakDivergenceOn_of_inner_facetNormal_eq
    (hw : ∀ i, ∀ x ∈ (M.cell i).closedInterior, ContDiffAt ℝ 1 (w i) x)
    (hn : ∀ i a j, M.neighbor i a = some j → ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
      ⟪w i x, (M.cell i).facetNormal a⟫ = ⟪w j x, (M.cell i).facetNormal a⟫)
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).closedInterior] w i)
    (hh : ∀ i, h =ᵐ[volume.restrict (M.cell i).closedInterior] fun x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (w i) x)) :
    HasWeakDivergenceOn volume M.domainOpens g h := by
  rcases (NeZero.one_le (n := d)).eq_or_lt with hd | hd
  · exact M.hasWeakDivergenceOn_of_dim_eq_one hd.symm hw hn hg hh
  have hcpt (i) := (M.cell i).isCompact_closedInterior
  have hwc (i) : ContinuousOn (w i) (M.cell i).closedInterior := fun x hx ↦
    (hw i x hx).continuousAt.continuousWithinAt
  have hgi : IntegrableOn g M.domain := M.integrableOn_domain_iff.2 fun i ↦
    ((hwc i).integrableOn_compact (hcpt i)).congr (hg i).symm
  have hhi : IntegrableOn h M.domain := M.integrableOn_domain_iff.2 fun i ↦
    ((continuousOn_trace_fderiv (hw i)).integrableOn_compact (hcpt i)).congr (hh i).symm
  have hgl := (hgi.mono_set M.domainOpens_subset_domain).locallyIntegrableOn
  have hhl := (hhi.mono_set M.domainOpens_subset_domain).locallyIntegrableOn
  refine hasWeakDivergenceOn_iff.2 ⟨hgl, hhl, fun φ ↦ ?_⟩
  have hI₁ : IntegrableOn (fun x ↦ ⟪g x, ∇ φ x⟫) M.domain := by
    simpa only [real_inner_comm, TestFunction.gradientCLM_apply] using
      ((TestFunction.gradientCLM φ).integrable_inner hgl).integrableOn
  have hI₂ : IntegrableOn (fun x ↦ φ x * h x) M.domain := by
    simpa only [smul_eq_mul] using (φ.integrable_smul hhl).integrableOn
  have hoff {x} (hx : x ∉ M.domain) : x ∉ M.domainOpens := fun h ↦
    hx (M.domainOpens_subset_domain h)
  -- Both integrals live on the mesh region, and their sum is computed cell by cell.
  rw [eq_neg_iff_add_eq_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := M.domain)
      fun x hx ↦ by rw [gradient_of_notMem_tsupport fun h ↦ hoff hx (φ.tsupport_subset h),
        inner_zero_right],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := M.domain) (f := fun x ↦ φ x * h x)
      fun x hx ↦ by rw [φ.zero_on_compl (hoff hx), Pi.zero_apply, zero_mul],
    ← integral_add hI₁ hI₂, M.restrict_domain,
    integral_sum_measure (M.restrict_domain ▸ hI₁.add hI₂), tsum_fintype,
    ← M.sum_flux_eq_zero hn (φ := φ)
      (fun x hx ↦ φ.zero_on_compl fun h ↦ hx.2 (M.coe_domainOpens ▸ h)) μHE[d - 1]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The divergence theorem on the cell for `φ • w i`, and the Leibniz rule.
  rw [← (M.cell i).setIntegral_trace_fderiv_eq_sum_setIntegral_inner finrank_euclideanSpace_fin hd
      (u := fun x ↦ φ x • w i x)
      fun x hx ↦ (φ.contDiff.of_le (by simp)).contDiffAt.smul (hw i x hx)]
  refine integral_congr_ae ?_
  filter_upwards [hg i, hh i, ae_restrict_mem (hcpt i).measurableSet] with x hgx hhx hx
  rw [hgx, hhx, trace_fderiv_smul (φ.contDiff.differentiable (by simp) x)
    ((hw i x hx).differentiableAt one_ne_zero), add_comm, inner_gradient_right]
  simp

/-- **Conformity in `H(div)` of piecewise polynomial fields.** On a simplicial mesh of `ℝᵈ`,
`d ≥ 1`, let `v i` be a polynomial vector field for each cell `i`, and suppose that on every facet
shared by two cells the normal components of their fields agree. If `g` equals `v i` and `h` equals
the polynomial `div (v i)` almost everywhere on each cell `i`, then `h` is the weak divergence of
`g` on the open mesh domain. -/
theorem hasWeakDivergenceOn_of_normalComp_eq {v : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}
    (hn : ∀ i a j, M.neighbor i a = some j →
      EqOn (normalComp (v i) ((M.cell i).facetNormal a))
        (normalComp (v j) ((M.cell i).facetNormal a)) ((M.cell i).faceOpposite a).closedInterior)
    (hg : ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
      ∀ l, g x l = polynomialEvalₗ (Fin d) (v i l) x)
    (hh : ∀ i, h =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin d) (polyDivergence (v i))) :
    HasWeakDivergenceOn volume M.domainOpens g h := by
  let w (i : Fin M.numCells) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v i l) x
  have hw (i) : ContDiff ℝ 1 (w i) := contDiff_euclidean.2 fun l ↦ (v i l).contDiff_polynomialEvalₗ
  have hnormal (i) (n x : EuclideanSpace ℝ (Fin d)) : ⟪w i x, n⟫ = normalComp (v i) n x := by
    simp [w, normalComp_def, PiLp.inner_apply]
  refine M.hasWeakDivergenceOn_of_inner_facetNormal_eq (w := w) (fun i x _ ↦ (hw i).contDiffAt)
    (fun i a j hj x hx ↦ ?_) (fun i ↦ (hg i).mono fun x hx ↦ PiLp.ext hx)
    fun i ↦ (hh i).trans (.of_forall fun x ↦ ?_)
  · rw [hnormal, hnormal, hn i a j hj hx]
  · simp only [trace_fderiv_eq_sum_fderiv_apply_single ((hw i).differentiable one_ne_zero x), w,
      fderiv_polynomialEvalₗ_single, polyDivergence_apply, map_sum, Finset.sum_apply]

/-- **The global Raviart–Thomas space is conforming in `H(div)`.** If `g` equals `v i` almost
everywhere on each cell `i` for a member `v` of the global Raviart–Thomas space, and `h` equals the
polynomial `div (v i)` almost everywhere on each cell `i`, then `h` is the weak divergence of `g` on
the open mesh domain. -/
theorem hasWeakDivergenceOn_of_mem_rtFamilies {k : ℕ}
    {v : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ} (hv : v ∈ M.rtFamilies k)
    (hg : ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
      ∀ l, g x l = polynomialEvalₗ (Fin d) (v i l) x)
    (hh : ∀ i, h =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin d) (polyDivergence (v i))) :
    HasWeakDivergenceOn volume M.domainOpens g h :=
  M.hasWeakDivergenceOn_of_normalComp_eq (M.mem_rtFamilies.1 hv).2 hg hh

end SimplicialMesh

end TauCeti
