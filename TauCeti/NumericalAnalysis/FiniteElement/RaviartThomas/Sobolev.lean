/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Interpolation
public import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
public import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Commuting
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Sobolev
import TauCeti.NumericalAnalysis.FiniteElement.Cell.Green
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure

/-!
# Raviart–Thomas comparison fields for Sobolev fluxes

The flux comparison in the mixed diffusion method must have the same discrete divergence
as the computed flux. For a field with first-order Sobolev components, use the canonical
moments with the trace from inside each cell. This makes sense even when the field has no
continuous representative. Matching traces on neighbouring cells give normal continuity
of the interpolant. Green's identity identifies its divergence with the broken orthogonal
projection of the weak divergence whenever the latter is square integrable.
Summing the local moment estimates gives the global L² interpolation error bound
for fields with higher Sobolev regularity.

The conformity proof adapts `eqOn_normalComp_raviartThomasInterpolant_iff` from
`RaviartThomas/Assembly` to traces. The local and mesh divergence arguments follow
`setIntegral_polyDivergence_raviartThomasInterpolant_mul` and
`starProjection_eq_polyDivergence_raviartThomasInterpolant` from `RaviartThomas/Commuting`.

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
    (u : ι → W1p MeasureTheory.volume K.cellOpen p) (v : raviartThomas ι ℝ k) : Prop where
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
theorem existsUnique_isW1pRaviartThomasInterpolant (k : ℕ)
    (u : ι → W1p MeasureTheory.volume K.cellOpen p) :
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

variable {K hE hp} {u : ι → W1p MeasureTheory.volume K.cellOpen p} {v : raviartThomas ι ℝ k}

namespace IsW1pRaviartThomasInterpolant

/-- For a continuous representative, the Sobolev moments select the ordinary canonical
interpolant. -/
theorem eq_raviartThomasInterpolant (h : K.IsW1pRaviartThomasInterpolant hE hp u v)
    (f : C(E, E))
    (hf : ∀ l, W1p.value (u l) =ᵐ[MeasureTheory.volume.restrict (K.cellOpen : Set E)]
      fun x ↦ f x l) :
    v = K.raviartThomasInterpolant MeasureTheory.volume (K.affineSpan_eq_top hE) k f := by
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
    rw [h.cell w hw,
      K.convex_closedInterior.restrict_eq_restrict_interior MeasureTheory.volume, ← coe_cellOpen]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hf] with x hx
    simp only [hx]

end IsW1pRaviartThomasInterpolant

/-- Commutation with weak divergence in polynomial moments. Neither the input nor its
weak divergence needs a continuous representative. -/
theorem IsW1pRaviartThomasInterpolant.setIntegral_polyDivergence_mul
    (h : K.IsW1pRaviartThomasInterpolant hE hp u v)
    {s : E → E} {g : E → ℝ}
    (hs : ∀ l, W1p.value (u l) =ᵐ[MeasureTheory.volume.restrict (K.cellOpen : Set E)]
      fun x ↦ s x l)
    (hg : HasWeakDivergenceOn MeasureTheory.volume K.cellOpen s g)
    {q : MvPolynomial ι ℝ} (hq : q.totalDegree ≤ k) :
    (∫ x in K.closedInterior, ev (polyDivergence v.val) x * ev q x) =
      ∫ x in K.closedInterior, g x * ev q x := by
  have he := hg.ae_eq (W1p.hasWeakDivergenceOn_sum_gradient u (EuclideanSpace.basisFun ι ℝ)
    (u := s) (by simpa only [EuclideanSpace.basisFun_repr] using hs))
  simp only [coe_cellOpen,
    ← K.convex_closedInterior.restrict_eq_restrict_interior MeasureTheory.volume,
    EuclideanSpace.inner_basisFun_real] at he
  rw [integral_congr_ae (he.mono fun x hx ↦ congrArg (· * ev q x) hx),
    K.setIntegral_sum_gradient_mul_polynomialEvalₗ_eq_sum_sub hE hp u q]
  exact K.setIntegral_polyDivergence_mul_of_moments hE h.facet h.cell hq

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

/-- The conforming Raviart–Thomas interpolant of a field with Hᵐ⁺¹ components has
L² error of order `m + 1` for `m ≤ k`, uniformly over meshes with shape bound `ρ`. -/
theorem exists_norm_sub_le_of_isW1pRaviartThomasInterpolant {m k : ℕ} (hm : m ≤ k) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ (s : Lp E 2 (volume.restrict M.domainOpens))
        (u : Fin (n + 1) → Wkp volume M.domainOpens 2 (m + 1)),
      (∀ l, Wkp.value (m + 1) (u l) =ᵐ[volume.restrict M.domainOpens] fun x ↦ s x l) →
      ∀ v : Fin M.numCells → raviartThomas (Fin (n + 1)) ℝ k,
      (∀ i, (M.cell i).IsW1pRaviartThomasInterpolant finrank_euclideanSpace_fin
        ENNReal.ofNat_ne_top
        (fun l ↦ W1p.restrictL (M.cellOpen_le_domainOpens i) (Wkp.firstOrder m (u l))) (v i)) →
      ‖s - M.brokenPolyFieldToL2 (fun i ↦ (v i).val)‖ ≤
        C * M.meshSize ^ (m + 1) * ∑ l, Wkp.seminorm (m + 1) (m + 1) le_rfl (u l) := by
  obtain ⟨B, hB, hlocal⟩ :=
    exists_integral_sum_sub_sq_le_of_raviartThomas_moments (n := n) ρ k m hm
  refine ⟨√B, Real.sqrt_nonneg _, fun M hρ s u hu v hv ↦ ?_⟩
  let w := fun i l ↦ Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 1) (u l)
  have hcell (i : Fin M.numCells) :
      (∫ x in (M.cell i).closedInterior,
        ∑ l, (s x l - polynomialEvalₗ _ ((v i).val l) x) ^ 2) ≤
      B * ∑ l, ((M.cell i).cellDiam ^ (m + 1) *
        Wkp.seminorm (m + 1) (m + 1) le_rfl (w i l)) ^ 2 := by
    have h := hlocal (M.cell i) (hρ i) (w i) _ (v i).property
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    have hi := hv i
    simp only [← Wkp.firstOrder_restrictL] at hi
    have hc := hi.cell
    simp only [Wkp.value_firstOrder] at hc
    simp only [mul_pow, ← Finset.mul_sum, ← mul_assoc]
    refine le_of_eq_of_le (integral_congr_ae ?_) (h hi.facet hc)
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← Affine.Simplex.coe_cellOpen]
    filter_upwards [ae_all_iff.mpr fun l ↦
      (Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) (m + 1) (u l)).trans
        (ae_restrict_of_ae_restrict_of_subset (M.cellOpen_le_domainOpens i) (hu l))] with x hx
    simp only [w, hx]
  -- Sum over cells for each component before taking the square root.
  have hs (l) := M.sum_cellDiam_pow_mul_seminorm_rpow_le ENNReal.ofNat_ne_top
    (m + 1) le_rfl (u l)
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcell i
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hs l) hB)
  have hM := M.meshSize_nonneg
  have hpos (l) := apply_nonneg (Wkp.seminorm (m + 1) (m + 1) le_rfl) (u l)
  apply le_of_sq_le_sq _ (by positivity)
  rw [M.norm_sub_brokenPolyFieldToL2_sq, mul_pow, mul_pow, Real.sq_sqrt hB, mul_assoc]
  refine htotal.trans ?_
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_sq_le_sq_sum_of_nonneg fun l _ ↦ hpos l) (sq_nonneg _)) hB

end TauCeti.SimplicialMesh
