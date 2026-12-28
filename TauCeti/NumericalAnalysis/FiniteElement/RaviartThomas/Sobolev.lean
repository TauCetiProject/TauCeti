/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Interpolation
public import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MixedPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Sobolev
import TauCeti.NumericalAnalysis.FiniteElement.Cell.Green
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Raviart–Thomas comparison fields for Sobolev fluxes

The flux comparison in the mixed diffusion method must have the same discrete divergence
as the computed flux. For a field with first-order Sobolev components, use the canonical
moments with the trace from inside each cell. This makes sense even when the field has no
continuous representative. Matching traces on neighbouring cells give normal continuity
of the interpolant. Green's identity identifies its divergence with the broken orthogonal
projection of the weak divergence whenever the latter is square integrable.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Definition 14.10, Proposition 14.15 and Lemma 16.2.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Theorem 51.16.
-/

public section

open MeasureTheory MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n k : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) (n + 1))

local notation "E" => EuclideanSpace ℝ ι
local notation "ev" => polynomialEvalₗ ι

/-- The canonical moments for Sobolev input. Only the facet data use traces.
For degree zero there are no interior conditions. -/
@[mk_iff isW1pRaviartThomasInterpolant_iff]
structure IsW1pRaviartThomasInterpolant (hE : Module.finrank ℝ E = n + 1) (hp : p ≠ ⊤)
    (u : ι → W1p volume K.cellOpen p) (v : raviartThomas ι ℝ k) : Prop where
  /-- The normal moments of the trace through degree `k` are preserved. -/
  facet : ∀ a, ∀ q ∈ restrictTotalDegree ι ℝ k,
    (∫ x in (K.faceOpposite a).closedInterior,
      normalComp v (K.facetNormal a) x * ev q x ∂μHE[n]) =
    ∫ x in (K.faceOpposite a).closedInterior,
      (∑ l, K.facetNormal a l * K.facetTrace hE hp a (u l) x) * ev q x ∂μHE[n]
  /-- The interior moments against polynomial fields of degree below `k` are preserved. -/
  cell : ∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
    (∫ x in K.closedInterior, ∑ l, ev (v.val l) x * ev (w l) x) =
    ∫ x in K.closedInterior, ∑ l, W1p.value (u l) x * ev (w l) x

variable (hE : Module.finrank ℝ (EuclideanSpace ℝ ι) = n + 1) (hp : p ≠ ⊤)

/-- Every Sobolev field on the simplex has a unique interpolant with its canonical moments. -/
theorem existsUnique_isW1pRaviartThomasInterpolant (k : ℕ) (u : ι → W1p volume K.cellOpen p) :
    ∃! v : raviartThomas ι ℝ k, K.IsW1pRaviartThomasInterpolant hE hp u v := by
  have hg (a : Fin (n + 2)) : IntegrableOn
      (fun x ↦ ∑ l, K.facetNormal a l * K.facetTrace hE hp a (u l) x)
      (K.faceOpposite a).closedInterior μHE[n] :=
    integrable_finsetSum _ fun l _ ↦
      (K.integrableOn_facetTrace hE hp a (u l)).const_mul (K.facetNormal a l)
  refine (existsUnique_congr ?_).mp (K.existsUnique_raviartThomas_of_moments
    (K.affineSpan_eq_top hE) k hg fun l ↦
      K.integrableOn_closedInterior_of_memLp (Lp.memLp (W1p.value (u l))))
  exact fun _ ↦ (K.isW1pRaviartThomasInterpolant_iff ..).symm

variable {K hE hp} {u : ι → W1p volume K.cellOpen p} {v : raviartThomas ι ℝ k}

namespace IsW1pRaviartThomasInterpolant

/-- For a continuous representative, the Sobolev moments select the ordinary canonical
interpolant. -/
theorem eq_raviartThomasInterpolant (h : K.IsW1pRaviartThomasInterpolant hE hp u v)
    (f : C(E, E)) (hf : ∀ l, W1p.value (u l) =ᵐ[volume.restrict (K.cellOpen : Set E)]
      fun x ↦ f x l) :
    v = K.raviartThomasInterpolant volume (K.affineSpan_eq_top hE) k f := by
  apply Eq.symm
  rw [raviartThomasInterpolant_eq_iff]
  constructor
  · intro a q hq
    refine (h.facet a q hq).trans ?_
    have ht (l : ι) := K.facetTrace_ae_eq_of_continuousOn hE hp a
      ((PiLp.continuous_apply 2 _ l).comp f.continuous).continuousOn (hf l)
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr ht] with x hx
    simp only [hx, Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  · intro w hw
    rw [h.cell w hw, K.convex_closedInterior.restrict_eq_restrict_interior volume, ← coe_cellOpen]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hf] with x hx
    simp only [hx]

end IsW1pRaviartThomasInterpolant

/-- Commutation with weak divergence in polynomial moments. Neither the input nor its
weak divergence needs a continuous representative. -/
theorem IsW1pRaviartThomasInterpolant.setIntegral_polyDivergence_mul
    (h : K.IsW1pRaviartThomasInterpolant hE hp u v)
    {s : E → E} {g : E → ℝ} (hs : ∀ l, W1p.value (u l) =ᵐ[volume.restrict
      (K.cellOpen : Set E)] fun x ↦ s x l) (hg : HasWeakDivergenceOn volume K.cellOpen s g)
    {q : MvPolynomial ι ℝ} (hq : q.totalDegree ≤ k) :
    (∫ x in K.closedInterior, ev (polyDivergence v.val) x * ev q x) =
      ∫ x in K.closedInterior, g x * ev q x := by
  have he := hg.ae_eq (W1p.hasWeakDivergenceOn_sum_gradient u hs)
  simp only [coe_cellOpen, ← K.convex_closedInterior.restrict_eq_restrict_interior volume] at he
  have hv : ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 fun l ↦ ev (v.val l) x) :=
    contDiff_piLp' 2 fun l ↦ (v.val l).contDiff_polynomialEvalₗ
  have hφ : ContDiff ℝ 1 (ev q) := q.contDiff_polynomialEvalₗ
  have hG := K.setIntegral_trace_fderiv_mul_eq_sum_sub hE (fun _ _ ↦ hv.contDiffAt)
    (fun _ _ ↦ hφ.contDiffAt)
  simp only [trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner, Nat.add_sub_cancel,
    fderiv_polynomialEvalₗ_apply] at hG
  rw [hG, integral_congr_ae (he.mono fun x hx ↦ congrArg (· * ev q x) hx),
    K.setIntegral_sum_gradient_mul_polynomialEvalₗ_eq_sum_sub hE hp u q]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ h.facet a q ((mem_restrictTotalDegree _ _ _).mpr hq)
  · simp_rw [mul_comm (ev (pderiv _ q) _)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq)]
      simp
    · exact h.cell (fun l ↦ pderiv l q) fun l ↦ (totalDegree_pderiv_le l q).trans_lt (by omega)

end Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {n k : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (M : SimplicialMesh (n + 1))

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "μ" => volume.restrict (M.domainOpens : Set E)

/-- The canonical moments on restrictions of one Sobolev field produce a conforming
family. In particular, normal continuity holds pointwise on the entire shared facet,
although the input traces agree only almost everywhere. -/
theorem mem_rtFamilies_of_isW1pRaviartThomasInterpolant {hp : p ≠ ⊤}
    {u : Fin (n + 1) → W1p volume M.domainOpens p}
    {v : Fin M.numCells → raviartThomas (Fin (n + 1)) ℝ k}
    (hv : ∀ i, (M.cell i).IsW1pRaviartThomasInterpolant finrank_euclideanSpace_fin hp
      (fun l ↦ W1p.restrictL (M.cellOpen_le_domainOpens i) (u l)) (v i)) :
    (fun i ↦ (v i).val) ∈ M.rtFamilies k := by
  refine M.mem_rtFamilies.mpr ⟨fun i ↦ (v i).property, fun i a j hj ↦ ?_⟩
  rw [M.neighbor_def, Option.map_eq_some_iff] at hj
  obtain ⟨⟨j, b⟩, hb, rfl⟩ := hj
  refine ((M.cell i).eqOn_normalComp_iff_integral_eq (v i).property (v j).property a).mpr
    fun q hq ↦ ?_
  -- Express both moments with the normal pointing out of the first cell.
  have h := (hv j).facet b q hq
  simp only [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hb,
    M.facetNormal_eq_neg_of_neighborFacet_eq_some hb] at h
  simp only [normalComp_neg_dir, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib,
    integral_neg, neg_inj] at h
  refine ((hv i).facet a q hq).trans (Eq.trans (integral_congr_ae ?_) h.symm)
  filter_upwards [ae_all_iff.mpr fun l ↦
    M.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some hp hb (u l)] with x hx
  simp only [hx]

/-- **Conforming flux comparison with prescribed discrete divergence.** For a field with
Sobolev components and square-integrable weak divergence `g`, the cell interpolants
assemble to a flux whose discrete divergence is the broken L² projection of `g`.
The local moment conditions identify this flux uniquely and allow cellwise error
estimates without imposing smoothness on the mesh boundary. -/
theorem existsUnique_isW1pRaviartThomasInterpolant_mem_rtDivergenceGraph (k : ℕ)
    (hp : p ≠ ⊤) (u : Fin (n + 1) → W1p volume M.domainOpens p)
    {s : E → E} {g : Lp ℝ 2 μ} (hs : ∀ l, W1p.value (u l) =ᵐ[μ] fun x ↦ s x l)
    (hg : HasWeakDivergenceOn volume M.domainOpens s g) :
    ∃! v : Fin M.numCells → raviartThomas (Fin (n + 1)) ℝ k,
      (∀ i, (M.cell i).IsW1pRaviartThomasInterpolant finrank_euclideanSpace_fin hp
        (fun l ↦ W1p.restrictL (M.cellOpen_le_domainOpens i) (u l)) (v i)) ∧
      (M.brokenPolyFieldToL2 (fun i ↦ (v i).val), (M.brokenPolyLp 2 k).starProjection g) ∈
        M.rtDivergenceGraph k := by
  have hlocal (i : Fin M.numCells) := (M.cell i).existsUnique_isW1pRaviartThomasInterpolant
    finrank_euclideanSpace_fin hp k (fun l ↦ W1p.restrictL (M.cellOpen_le_domainOpens i) (u l))
  choose v hv using fun i ↦ (hlocal i).exists
  refine ⟨v, ⟨hv, ?_⟩, fun w hw ↦ funext fun i ↦ (hlocal i).unique (hw.1 i) (hv i)⟩
  refine M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr
    ⟨M.mem_rtFamilies_of_isW1pRaviartThomasInterpolant hv, ?_⟩
  have hcons := M.starProjection_eq_polyDivergence_of_conservation
    (fun i ↦ (v i).property) (Lp.memLp g) fun q hq ↦ Finset.sum_congr rfl fun i _ ↦
      (hv i).setIntegral_polyDivergence_mul (fun l ↦
        (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) (u l)).trans
          (ae_restrict_of_ae_restrict_of_subset (M.cellOpen_le_domainOpens i) (hs l)))
        (hg.mono (M.cellOpen_le_domainOpens i)) (M.mem_brokenPoly.mp hq i)
  rw [Lp.toLp_coeFn] at hcons
  exact hcons.symm

end TauCeti.SimplicialMesh
