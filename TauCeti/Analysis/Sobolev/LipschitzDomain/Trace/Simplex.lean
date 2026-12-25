/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Simplex
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Geometry.Euclidean.Volume.Simplex
import TauCeti.Analysis.Calculus.BumpFunction.AEEq
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Locality
import TauCeti.MeasureTheory.Function.Lp.OfMeasureLE

/-!
# Sobolev traces on simplex facets

The trace on the closed facet of a full-dimensional simplex is a bounded linear
map from the first-order Sobolev space of its interior into the facet's Lᵖ space
for normalized Hausdorff measure. This gives the face values used in averaged
finite element interpolation, without requiring pointwise values of a Sobolev
function on the boundary.

The facet trace commutes with multiplication by smooth functions
(`Affine.Simplex.facetTrace_contDiffSMul_ae`). If two simplices with open cells in an open set
`Ω` have a common closed facet, then the facet traces of the restrictions of a function of
`W^{1,p}(Ω)` to the two cells agree almost everywhere on the part of the facet inside `Ω`
(`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). This is what lets polynomial
approximations on neighbouring cells of a mesh be compared through their common facet.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Theorem 1.5.1.3.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace TauCeti
open scoped ENNReal Distributions ContDiff Gradient

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ}

variable [MeasurableSpace F] [BorelSpace F]
  {μ : Measure F} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The trace onto a closed facet of a full-dimensional simplex of dimension n + 1,
for 1 ≤ p < ∞, using normalized Hausdorff measure on the facet. -/
def facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) :
    W1p μ K.cellOpen p →L[ℝ]
      Lp ℝ p ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior) :=
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  letI := nontrivial_of_finrank_eq_succ hF
  (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    ((K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i).trans_eq
      (one_smul _ _).symm)).comp
    (W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
      (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
      (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior))

/-- The facet trace is the frontier trace transported to the intrinsic measure on the facet. -/
theorem facetTrace_def (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) :
    letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
    letI := nontrivial_of_finrank_eq_succ hF
    K.facetTrace (μ := μ) hF hp i =
      (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
        ((K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i).trans_eq
          (one_smul _ _).symm)).comp
        (W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
          (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
          (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior)) := by
  rw [facetTrace]

/-- On the closed facet, the facet trace agrees almost everywhere with the trace on the
frontier of the open cell. -/
theorem coeFn_facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) (u : W1p μ K.cellOpen p) :
    letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
    letI := nontrivial_of_finrank_eq_succ hF
    K.facetTrace hF hp i u =ᵐ[(μHE[n] : Measure F).restrict
      (K.faceOpposite i).closedInterior]
      W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
        (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
        (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior) u := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := nontrivial_of_finrank_eq_succ hF
  rw [facetTrace_def, ContinuousLinearMap.comp_apply]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- The facet trace of a Sobolev function represented by a continuous function up to the
boundary of the cell agrees almost everywhere on the facet with that function, for 1 ≤ p < ∞. -/
theorem facetTrace_ae_eq_of_continuousOn (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i : Fin (n + 2))
    {u : W1p μ K.cellOpen p} {f : F → ℝ}
    (hf : ContinuousOn f (closure (K.cellOpen : Set F)))
    (hu : W1p.value u =ᵐ[μ.restrict (K.cellOpen : Set F)] f) :
    K.facetTrace hF hp i u =ᵐ[(μHE[n] : Measure F).restrict
      (K.faceOpposite i).closedInterior] f := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := nontrivial_of_finrank_eq_succ hF
  have htrace := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
    (E := EuclideanSpace ℝ (Fin n)) hp
    (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
    (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior) (u := u)
    hf hu
  exact (K.coeFn_facetTrace hF hp i u).trans
    (ae_mono (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i) htrace)

variable [FiniteDimensional ℝ F]

/-- A bounded facet trace agreeing with the restrictions of ambient test functions is unique. -/
theorem eq_facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2))
    (T : W1p μ K.cellOpen p →L[ℝ]
      Lp ℝ p ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior))
    (hT : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      T (W1p.restrictL (le_top : K.cellOpen ≤ ⊤)
        (W1p.ofTestFunctionₗ μ ⊤ p φ)) =ᵐ[
          (μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior] φ) :
    T = K.facetTrace hF hp i := by
  let := nontrivial_of_finrank_eq_succ hF
  refine DFunLike.coe_injective <|
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
      (E := EuclideanSpace ℝ (Fin n)) hp
      (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
      (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior)).equalizer
      T.continuous (K.facetTrace hF hp i).continuous (funext fun φ ↦ ?_)
  have hv := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := μ) (p := p)
    (le_top : K.cellOpen ≤ ⊤) φ
  exact Lp.ext ((hT φ).trans
    (K.facetTrace_ae_eq_of_continuousOn hF hp i φ.continuous.continuousOn hv).symm)

/-- If the open cell lies in an open domain and a closed facet lies in the domain's frontier,
the facet trace of the restriction of any zero-boundary Sobolev function on the domain vanishes,
for 1 ≤ p < ∞. -/
theorem facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i : Fin (n + 2)) {Ω : Opens F}
    (hK : K.cellOpen ≤ Ω)
    (hface : (K.faceOpposite i).closedInterior ⊆ frontier (Ω : Set F))
    {u : W1p μ Ω p} (hu : u ∈ w1p0Submodule μ Ω p) :
    K.facetTrace hF hp i (W1p.restrictL hK u) = 0 := by
  let T := (K.facetTrace (μ := μ) hF hp i).comp (W1p.restrictL hK)
  have hT : ∀ (v : W1p μ Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value v =ᵐ[μ.restrict (Ω : Set F)] f →
      T v =ᵐ[(μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior] f := by
    intro v f hf hv
    have hs : (K.cellOpen : Set F) ⊆ (Ω : Set F) := SetLike.coe_subset_coe.mpr hK
    simp only [T, ContinuousLinearMap.comp_apply]
    have hvalue := W1p.value_restrictL_ae hK v
    exact K.facetTrace_ae_eq_of_continuousOn hF hp i (hf.mono (closure_mono hs))
      (hvalue.trans (ae_restrict_of_ae_restrict_of_subset hs hv))
  have hker := W1p.w1p0Submodule_le_ker_of_ae_mem_frontier
    ((ae_restrict_mem (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet).mono
      fun _ hx ↦ hface hx) hT hu
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, T,
    ContinuousLinearMap.comp_apply] using hker

/-- **The facet trace commutes with smooth multiplication.** For `1 ≤ p < ∞` and a smooth `ψ`
bounded together with its gradient on the open cell, the facet trace of `ψ u` is `ψ` times the
facet trace of `u`. -/
theorem facetTrace_contDiffSMul_ae (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) {ψ : F → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ K.cellOpen, |ψ x| ≤ M) (hgM : ∀ x ∈ K.cellOpen, ‖∇ ψ x‖ ≤ M)
    (u : W1p μ K.cellOpen p) :
    K.facetTrace hF hp i (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      (μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior]
      fun x => ψ x * K.facetTrace hF hp i u x := by
  let := nontrivial_of_finrank_eq_succ hF
  -- Transport the corresponding statement for the trace on the frontier of the open cell.
  filter_upwards [K.coeFn_facetTrace hF hp i (W1p.contDiffSMul ψ hψ hM hψM hgM u),
    K.coeFn_facetTrace hF hp i u,
    ae_mono (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i)
      (W1p.frontierTraceOfIsLipschitzDomain_contDiffSMul_ae (E := EuclideanSpace ℝ (Fin n)) hp
        (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
        (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior) hψ hM hψM hgM u)]
    with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]

/-- The facet traces of the restrictions of a function of `W^{1,p}(ℝⁿ⁺¹)` to two simplices with a
common closed facet agree on that facet. -/
private theorem facetTrace_restrictL_top_ae_eq (K K' : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) {i i' : Fin (n + 2)}
    (hS : (K.faceOpposite i).closedInterior = (K'.faceOpposite i').closedInterior)
    (w : W1p μ ⊤ p) :
    K.facetTrace hF hp i (W1p.restrictL le_top w) =ᵐ[
      (μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior]
      K'.facetTrace hF hp i' (W1p.restrictL le_top w) := by
  set σ := (μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior
  have hσ' : σ ≤ (μHE[n] : Measure F).restrict (K'.faceOpposite i').closedInterior := by
    rw [← hS]
  -- Compare the two traces in the same `Lᵖ` space.
  let T : W1p μ ⊤ p →L[ℝ] Lp ℝ p σ :=
    (K.facetTrace hF hp i).comp (W1p.restrictL (le_top : K.cellOpen ≤ ⊤))
  let T' : W1p μ ⊤ p →L[ℝ] Lp ℝ p σ :=
    ((Lp.ofMeasureLE hσ').comp (K'.facetTrace hF hp i')).comp
      (W1p.restrictL (le_top : K'.cellOpen ≤ ⊤))
  have hT (v : W1p μ ⊤ p) : T v = K.facetTrace hF hp i (W1p.restrictL le_top v) :=
    ContinuousLinearMap.comp_apply _ _ _
  have hT' (v : W1p μ ⊤ p) : T' v =ᵐ[σ] K'.facetTrace hF hp i' (W1p.restrictL le_top v) := by
    simp only [T', ContinuousLinearMap.comp_apply]
    exact Lp.coeFn_ofMeasureLE hσ' _
  -- Both traces of a test function are the test function itself.
  have hTT' : T = T' := by
    refine DFunLike.coe_injective <| (W1p.denseRange_ofTestFunctionₗ_top hp).equalizer
      T.continuous T'.continuous (funext fun φ ↦ Lp.ext ?_)
    have h := K.facetTrace_ae_eq_of_continuousOn hF hp i φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := μ) (p := p) (le_top : K.cellOpen ≤ ⊤) φ)
    have h' := K'.facetTrace_ae_eq_of_continuousOn hF hp i' φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := μ) (p := p) (le_top : K'.cellOpen ≤ ⊤) φ)
    simp only [Function.comp_apply, hT]
    exact h.trans ((hT' _).trans (ae_mono hσ' h')).symm
  rw [← hT, hTT']
  exact hT' w

/-- **Traces from the two sides of a common facet agree.** Let `K` and `K'` be full-dimensional
simplices whose open cells lie in an open set `Ω`, and whose closed facets opposite `i` and `i'`
coincide. For `1 ≤ p < ∞` and `u ∈ W^{1,p}(Ω)`, the facet traces of the restrictions of `u` to the
two open cells agree almost everywhere on the part of the common facet lying in `Ω`. -/
theorem facetTrace_restrictL_ae_eq_facetTrace_restrictL (K K' : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) {i i' : Fin (n + 2)}
    (hS : (K.faceOpposite i).closedInterior = (K'.faceOpposite i').closedInterior)
    {Ω : Opens F} (hK : K.cellOpen ≤ Ω) (hK' : K'.cellOpen ≤ Ω) (u : W1p μ Ω p) :
    K.facetTrace hF hp i (W1p.restrictL hK u) =ᵐ[
      ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior).restrict Ω]
      K'.facetTrace hF hp i' (W1p.restrictL hK' u) := by
  refine Ω.isOpen.ae_eq_restrict_of_forall_contDiff_smul_ae_eq fun ψ hψ hcpt hts ↦ ?_
  obtain ⟨M, hM, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  -- The product `ψ u` extends by zero to a function `w` on the whole space.
  have hw := W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp hψ hM
    (fun x _ => hψM x) (fun x _ => hgM x) hcpt hts u
  set w := (W1p0.extendByZeroL le_top ⟨_, hw⟩ : W1p μ ⊤ p)
  have hres {L : Simplex ℝ F (n + 1)} (hL : L.cellOpen ≤ Ω) :
      W1p.restrictL (le_top : L.cellOpen ≤ ⊤) w = W1p.contDiffSMul ψ hψ hM
        (fun x _ => hψM x) (fun x _ => hgM x) (W1p.restrictL hL u) := by
    rw [W1p0.restrictL_extendByZeroL_of_le le_top le_top hL, W1p.restrictL_contDiffSMul]
  have h := K.facetTrace_contDiffSMul_ae hF hp i hψ hM (fun x _ => hψM x) (fun x _ => hgM x)
    (W1p.restrictL hK u)
  have h' := K'.facetTrace_contDiffSMul_ae hF hp i' hψ hM (fun x _ => hψM x) (fun x _ => hgM x)
    (W1p.restrictL hK' u)
  rw [← hres hK] at h
  rw [← hres hK'] at h'
  simp only [smul_eq_mul]
  exact h.symm.trans ((K.facetTrace_restrictL_top_ae_eq K' hF hp hS w).trans
    (ae_mono (Measure.restrict_mono_set _ hS.le) h'))

end Affine.Simplex
