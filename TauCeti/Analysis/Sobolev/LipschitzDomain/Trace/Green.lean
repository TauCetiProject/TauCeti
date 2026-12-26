/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.Geometry.Euclidean.Altitude
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.NumericalAnalysis.FiniteElement.Cell

/-!
# Green's first identity on a simplex

For a function in `W^{2,p}` and a test in `W^{1,q}` with finite conjugate exponents, integration
by parts on a simplex gives one boundary term per facet. The normal derivative on each facet
is the Sobolev trace of the weak derivative in its outward normal direction. In particular,
the formula applies to a Poisson solution of class `H²` tested against a different polynomial
on each cell, as required for consistency of the symmetric interior penalty method.

We first integrate by parts in a fixed direction on a bounded Lipschitz domain.
The divergence theorem gives the identity for smooth restrictions, and density extends it
to two first-order Sobolev functions by continuity of the Hölder pairings. On a simplex,
we split the boundary integral into facets in dimension at least two. On a segment we use
the simplex divergence theorem directly, with counting measure on the endpoints.
Summing the directional identities over an orthonormal basis gives Green's identity.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 38.2, pp. 201–202.
-/

public section

open MeasureTheory Module TauCeti TopologicalSpace InnerProductSpace Laplacian
open scoped Distributions ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} (hΩ : (Ω : Set E).IsLipschitzDomain F) (hb : Bornology.IsBounded (Ω : Set E))
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hp : p ≠ ⊤) (hq : q ≠ ⊤)

-- Both boundary formulas are continuous pairings agreeing with the divergence integral
-- on smooth restrictions. Only the evaluation of this integral depends on the boundary.
include hΩ hb hp hq in
private theorem integrationByParts_of_divergence [p.HolderConjugate q] (e : E)
    (R : W1p volume Ω p × W1p volume Ω q → ℝ) (hR : Continuous R)
    (u : W1p volume Ω p) (v : W1p volume Ω q)
    (hdiv : ∀ (φ ψ : 𝓓((⊤ : Opens E), ℝ)) (a : W1p volume Ω p) (b : W1p volume Ω q),
      W1p.value a =ᵐ[volume.restrict Ω] φ → W1p.value b =ᵐ[volume.restrict Ω] ψ →
      (∫ x in Ω, LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ (φ y * ψ y) • e) x : E →ₗ[ℝ] E)) = R (a, b)) :
    (∫ x in Ω, W1p.value u x * ⟪W1p.gradient v x, e⟫) +
        (∫ x in Ω, W1p.value v x * ⟪W1p.gradient u x, e⟫) = R (u, v) := by
  -- Bundle the integrand (a, w) ↦ a * ⟪w, e⟫ for the continuous Hölder pairing.
  let B := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip e)
  have hB (a : ℝ) (w : E) : B a w = a * ⟪w, e⟫ := by
    simp only [B, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, innerSL_apply_apply]
  let L := fun z : W1p volume Ω p × W1p volume Ω q ↦
    B.lpPairing _ p q (W1p.value z.1) (W1p.gradient z.2) +
    B.flip.lpPairing _ p q (W1p.gradient z.1) (W1p.value z.2)
  -- Both functions can be approximated independently by smooth restrictions.
  have hd := W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := volume) hp hΩ hb
  have hd' := W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := volume) hq hΩ hb
  have heq : L = R := by
    refine (hd.prodMap hd').equalizer (by unfold L; fun_prop) hR ?_
    funext ⟨φ, ψ⟩
    simp only [Function.comp_apply, Prod.map_apply, L,
      ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.flip_apply, hB]
    have hφ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
      (le_top : Ω ≤ ⊤) φ
    have hψ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
      (le_top : Ω ≤ ⊤) ψ
    have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
    rw [← integral_add ((Lp.memLp _).integrable_mul ((Lp.memLp _).inner_const e))
      ((Lp.memLp _).integrable_mul ((Lp.memLp _).inner_const e))]
    refine Eq.trans ?_ (hdiv φ ψ _ _ hφ hψ)
    refine integral_congr_ae ?_
    filter_upwards [hφ, hψ, W1p.gradient_restrictL_ofTestFunctionₗ_ae
      (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ,
      W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
        (le_top : Ω ≤ ⊤) ψ] with x h₁ h₂ h₃ h₄
    have hdφ := φ.contDiff.differentiable (by simp) x
    have hdψ := ψ.contDiff.differentiable (by simp) x
    rw [h₁, h₂, h₃, h₄, inner_gradient_left, inner_gradient_left]
    rw [trace_fderiv_smul_const (hdφ.fun_mul hdψ), fderiv_fun_mul hdφ hdψ]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simpa only [L, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.flip_apply, hB] using congrFun heq (u, v)

/-- **Directional integration by parts on a bounded Lipschitz domain** in dimension at least
two. The boundary term pairs the traces of two first-order Sobolev functions with finite
conjugate exponents, weighted by the component of the outer normal in direction `e`. -/
theorem W1p.setIntegral_value_mul_inner_gradient_add_swap_eq_setIntegral_frontierTrace
    (hn : 2 ≤ finrank ℝ E) [p.HolderConjugate q] (e : E)
    (u : W1p volume Ω p) (v : W1p volume Ω q) :
    (∫ x in Ω, W1p.value u x * ⟪W1p.gradient v x, e⟫) +
        (∫ x in Ω, W1p.value v x * ⟪W1p.gradient u x, e⟫) =
      ∫ x in frontier (Ω : Set E), ⟪e, outerNormal volume ⊤ Ω x⟫ *
        (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u x *
          W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb v x) ∂μHE[finrank ℝ E - 1] := by
  -- The outer normal has unit norm almost everywhere for surface measure.
  let σ := (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier (Ω : Set E))
  have hν : MemLp (outerNormal volume ⊤ (Ω : Set E)) ∞ σ := by
    refine memLp_top_of_bound measurable_outerNormal.aestronglyMeasurable 1 ?_
    refine (ae_restrict_iff' isClosed_frontier.measurableSet).2 ?_
    filter_upwards [(hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) ⊤).mem_iff]
      with x hx hxf using (norm_outerNormal (hx.mp ⟨hxf, Set.mem_univ x⟩)).le
  let a := (hν.const_inner (𝕜 := ℝ) e).toLp _
  let R := fun z : W1p volume Ω p × W1p volume Ω q ↦
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing σ p q
      (Lp.multiplicationOperator a (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb z.1))
      (W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb z.2)
  have hR (z : W1p volume Ω p × W1p volume Ω q) : R z =
      ∫ x, ⟪e, outerNormal volume ⊤ Ω x⟫ *
        (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb z.1 x *
          W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb z.2 x) ∂σ := by
    unfold R
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae a
      (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb z.1),
      (hν.const_inner (𝕜 := ℝ) e).coeFn_toLp] with x hx ha
    rw [hx, ha, smul_eq_mul, mul_assoc]
  refine Eq.trans ?_ (hR (u, v))
  refine integrationByParts_of_divergence hΩ hb hp hq e R (by unfold R; fun_prop) u v ?_
  intro φ ψ _ _ hφ hψ
  -- Apply the divergence theorem to the product times the constant direction.
  have hdiv := hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded hn hb
    (φ := fun x ↦ (φ x * ψ x) • e)
    (fun _ _ ↦ (((φ.contDiff.mul ψ.contDiff).smul contDiff_const).of_le (by simp)).contDiffAt)
  rw [hR, hdiv]
  refine integral_congr_ae ?_
  filter_upwards [W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb
    φ.continuous.continuousOn hφ,
    W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hq hΩ hb
      ψ.continuous.continuousOn hψ] with x hx hy
  rw [hx, hy, real_inner_smul_left, mul_comm]

end TauCeti

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} (K : Simplex ℝ E (n + 1)) (hE : finrank ℝ E = n + 1)
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hp : p ≠ ⊤) (hq : q ≠ ⊤)

-- In dimension at least two the Lipschitz formula splits along the facets.
private theorem setIntegral_frontierTrace_eq_sum_facetTrace [Nontrivial E]
    (hn : 2 ≤ n + 1) [p.HolderConjugate q]
    (hΩ : (K.cellOpen : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (K.cellOpen : Set E)) (e : E)
    (u : W1p volume K.cellOpen p) (v : W1p volume K.cellOpen q) :
    (∫ x in frontier (K.cellOpen : Set E), ⟪e, outerNormal volume ⊤ (K.cellOpen : Set E) x⟫ *
      (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u x *
        W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb v x) ∂μHE[finrank ℝ E - 1]) =
      ∑ i, ⟪e, K.facetNormal i⟫ * ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i u x * K.facetTrace hE hq i v x ∂μHE[n] := by
  let f := fun x ↦ ⟪e, outerNormal volume ⊤ (K.cellOpen : Set E) x⟫ *
    (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u x *
      W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb v x)
  -- On a facet both traces restrict from the frontier and the normal is constant.
  have hface (i : Fin (n + 2)) : f =ᵐ[(μHE[n] : Measure E).restrict
      (K.faceOpposite i).closedInterior] fun x ↦ ⟪e, K.facetNormal i⟫ *
        (K.facetTrace hE hp i u x * K.facetTrace hE hq i v x) := by
    filter_upwards [K.coeFn_facetTrace hE hp i u, K.coeFn_facetTrace hE hq i v,
      ae_restrict_of_ae (K.ae_outerNormal_interior_closedInterior_eq hE hn i),
      ae_restrict_mem (K.faceOpposite i).isCompact_closedInterior.measurableSet] with x hu hv hx h
    simp only [f, coe_cellOpen, hu, hv, hx h]
  have hint : IntegrableOn f (frontier (interior K.closedInterior)) μHE[n] := by
    rw [K.frontier_interior_closedInterior (K.affineSpan_eq_top hE), integrableOn_finite_iUnion]
    exact fun i ↦ (((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _).congr (hface i).symm
  -- Rewrite only the measure, keeping the traces on their original Sobolev spaces.
  have hσ : (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier (K.cellOpen : Set E)) =
      (μHE[n] : Measure E).restrict (frontier (interior K.closedInterior)) := by
    simp only [coe_cellOpen, hE, Nat.add_sub_cancel]
  refine (congrArg (fun μ : Measure E ↦ ∫ x, f x ∂μ) hσ).trans ?_
  have hsum := K.setIntegral_frontier_interior_closedInterior_eq_sum hE hint
  simp only [Nat.add_sub_cancel] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (hface i)

/-- **Directional integration by parts on a simplex** in every positive dimension. For two
first-order Sobolev functions with finite conjugate exponents, the boundary term pairs their
traces on each facet, weighted by the outward normal component of the direction `e`. -/
theorem setIntegral_value_mul_inner_gradient_add_swap_eq_sum_facetTrace
    [p.HolderConjugate q] (e : E)
    (u : W1p volume K.cellOpen p) (v : W1p volume K.cellOpen q) :
    (∫ x in K.cellOpen, W1p.value u x * ⟪W1p.gradient v x, e⟫) +
        (∫ x in K.cellOpen, W1p.value v x * ⟪W1p.gradient u x, e⟫) =
      ∑ i, ⟪e, K.facetNormal i⟫ * ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i u x * K.facetTrace hE hq i v x ∂μHE[n] := by
  let := nontrivial_of_finrank_eq_succ hE
  have hΩ : (K.cellOpen : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
    rw [coe_cellOpen]
    exact K.isLipschitzDomain_interior_closedInterior hE
  have hb : Bornology.IsBounded (K.cellOpen : Set E) := by
    rw [coe_cellOpen]
    exact K.isBounded_interior_closedInterior
  cases n with
  | succ n =>
    have hn : 2 ≤ n + 1 + 1 := by omega
    rw [W1p.setIntegral_value_mul_inner_gradient_add_swap_eq_setIntegral_frontierTrace
      hΩ hb hp hq (hE ▸ hn)]
    exact K.setIntegral_frontierTrace_eq_sum_facetTrace hE hp hq hn hΩ hb e u v
  | zero =>
    -- The simplex divergence theorem includes segments, with the two endpoints as facets.
    let R := fun z : W1p volume K.cellOpen p × W1p volume K.cellOpen q ↦
      ∑ i, ⟪e, K.facetNormal i⟫ * (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p q
        (K.facetTrace hE hp i z.1) (K.facetTrace hE hq i z.2)
    have hR (z : W1p volume K.cellOpen p × W1p volume K.cellOpen q) : R z =
        ∑ i, ⟪e, K.facetNormal i⟫ * ∫ x in (K.faceOpposite i).closedInterior,
          K.facetTrace hE hp i z.1 x * K.facetTrace hE hq i z.2 x ∂μHE[0] := by
      simp only [R, ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine Eq.trans ?_ (hR (u, v))
    refine integrationByParts_of_divergence hΩ hb hp hq e R (by unfold R; fun_prop) u v ?_
    intro φ ψ _ _ hφ hψ
    have hdiv := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hE
      (u := fun x ↦ (φ x * ψ x) • e)
      (fun _ _ ↦ (((φ.contDiff.mul ψ.contDiff).smul contDiff_const).of_le (by simp)).contDiffAt)
    rw [← setIntegral_congr_set K.interior_ae_eq_closedInterior,
      ← K.coe_cellOpen_eq_interior (K.affineSpan_eq_top hE)] at hdiv
    rw [hdiv, hR]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [K.facetTrace_ae_eq_of_continuousOn hE hp i φ.continuous.continuousOn hφ,
      K.facetTrace_ae_eq_of_continuousOn hE hq i ψ.continuous.continuousOn hψ] with x hx hy
    rw [hx, hy, real_inner_smul_left, mul_comm]

/-- **Green's first identity on a simplex** in every positive dimension. For finite conjugate
exponents, pairing the weak Laplacian of `u` with `v` and adding the gradient pairing gives
the sum of the pairings of the normal derivative of `u` with the trace of `v` on the facets.
Each normal derivative is taken in the outward direction of its own facet. -/
theorem setIntegral_inner_gradient_add_setIntegral_laplacian_eq_sum_facetTrace
    [p.HolderConjugate q]
    (u : Wkp volume K.cellOpen p 2) (v : W1p volume K.cellOpen q) :
    (∫ x in K.cellOpen, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫) +
        (∫ x in K.cellOpen, Wkp.value 0 (Wkp.laplacianL 0 u) x * W1p.value v x) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i (Wkp.lineDerivL (K.facetNormal i) 1 u) x *
          K.facetTrace hE hq i v x ∂μHE[n] := by
  let b := stdOrthonormalBasis ℝ E
  let D := fun j ↦ Wkp.lineDerivL (b j) 1 u
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦
    K.setIntegral_value_mul_inner_gradient_add_swap_eq_sum_facetTrace hE hp hq (b j) (D j) v)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    · -- The first sum contracts the two gradients.
      rw [← integral_finsetSum _ fun j _ ↦
        (Lp.memLp _).integrable_mul ((Lp.memLp _).inner_const (b j))]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun j ↦ Wkp.value_lineDerivL_ae (b j) 1 u] with x hx
      rw [← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Wkp.value_one, hx, real_inner_comm (b j) (W1p.gradient v x)]
    · -- The second sum is the weak Laplacian paired with the test.
      have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
      rw [← integral_finsetSum _ fun j _ ↦
        (Lp.memLp _).integrable_mul ((Lp.memLp _).inner_const (b j))]
      simp only [Wkp.laplacianL_eq_sum b, sum_apply, ContinuousLinearMap.comp_apply]
      refine integral_congr_ae ?_
      filter_upwards [Wkp.value_finsetSum_ae 0 Finset.univ fun j ↦
        Wkp.lineDerivL (b j) 0 (D j),
        ae_all_iff.2 fun j ↦ Wkp.value_lineDerivL_ae (b j) 0 (D j)] with x hx hy
      rw [hx, mul_comm, Finset.mul_sum]
      simp only [hy, Wkp.firstOrder_zero]
  · -- Each facet pairing is linear in the direction, so the basis sum recovers its normal.
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let F := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p q).flip (K.facetTrace hE hq i v)
    let d : E →L[ℝ] W1p volume K.cellOpen p := (Wkp.lineDerivBilinL 1).flip u
    have hd (w : E) : d w = Wkp.lineDerivL w 1 u := by
      have hw := ContinuousLinearMap.flip_apply (Wkp.lineDerivBilinL 1) w u
      rw [Wkp.lineDerivBilinL_apply] at hw
      exact hw
    have ht := congrArg (fun w ↦ F (K.facetTrace hE hp i (d w)))
      (b.sum_repr' (K.facetNormal i))
    simp only [map_sum, map_smul, smul_eq_mul] at ht
    simpa only [D, F, hd, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
      ContinuousLinearMap.mul_apply'] using ht

/-- **Cellwise consistency for Poisson's equation with Sobolev tests.** If `u ∈ W^{2,p}(Ω)`
solves `-Δu = f` distributionally, then the gradient pairing minus the outward flux equals
the load on the open cell for every `W^{1,q}` test, with finite conjugate exponents `p, q`.
Both the normal derivative and the test are traced from inside the cell. -/
theorem setIntegral_cellOpen_inner_gradient_sub_sum_facetTrace_of_poisson
    [p.HolderConjugate q] {Ω : Opens E} (hK : K.cellOpen ≤ Ω)
    (u : Wkp volume Ω p 2) {f : E → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), -∫ x in Ω, Δ (φ : E → ℝ) x * Wkp.value 2 u x =
      ∫ x in Ω, f x * φ x)
    (v : W1p volume K.cellOpen q) :
    (∫ x in K.cellOpen, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫) -
        (∑ i, ∫ x in (K.faceOpposite i).closedInterior,
          K.facetTrace hE hp i (Wkp.lineDerivL (K.facetNormal i) 1 (Wkp.restrictL hK 2 u)) x *
            K.facetTrace hE hq i v x ∂μHE[n]) =
      ∫ x in K.cellOpen, f x * W1p.value v x := by
  -- The trace of the global weak Hessian represents the distributional Laplacian.
  have htr := (Wkp.forall_integral_laplacian_smul_value_eq_iff u hf.neg).1 (by
    intro φ
    simp_rw [← TestFunction.laplacianCLM_apply φ]
    rw [← setIntegral_smul_eq_integral_smul, ← setIntegral_smul_eq_integral_smul (w := -f)]
    simp only [TestFunction.laplacianCLM_apply, smul_eq_mul, Pi.neg_apply, neg_mul,
      integral_neg, mul_comm (φ _)]
    exact neg_eq_iff_eq_neg.mp (hu φ))
  have hΔ : Wkp.value 0 (Wkp.laplacianL 0 (Wkp.restrictL hK 2 u))
      =ᵐ[volume.restrict K.cellOpen] -f := by
    refine (Wkp.value_laplacianL_zero_ae_eq_trace _).trans ?_
    filter_upwards [Wkp.iteratedGradient_restrictL_ae hK 1 u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hK) htr] with x hx hy
    rw [hx, hy]
  have h := K.setIntegral_inner_gradient_add_setIntegral_laplacian_eq_sum_facetTrace
    hE hp hq (Wkp.restrictL hK 2 u) v
  -- Move the load to the left so that the volume terms match Green's identity.
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, sub_eq_add_neg, ← integral_neg]
  refine Eq.trans ?_ h
  congr 1
  · rw [Wkp.firstOrder_one, Wkp.firstOrder_one, Wkp.lowerOrder_restrictL, Wkp.restrictL_one]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hK (Wkp.lowerOrder 1 u)] with x hx
    exact congrArg (fun a ↦ ⟪a, W1p.gradient v x⟫) hx.symm
  · refine integral_congr_ae ?_
    filter_upwards [hΔ] with x hx
    rw [hx, Pi.neg_apply, neg_mul]

/-- **Cellwise consistency for Poisson's equation.** Let `u ∈ W^{2,p}(Ω)` with `1 < p < ∞`
solve `-Δu = f` distributionally on an open set containing the open cell. Then the gradient
pairing minus the outward flux equals the load on the closed cell. A test need only be `C¹`
near the cell and need not vanish on any facet.
The normal derivatives are traces from inside the cell, even when a facet lies on the
boundary of the domain. -/
theorem setIntegral_inner_gradient_sub_sum_facetTrace_of_poisson
    (hp₁ : 1 < p) {Ω : Opens E} (hK : K.cellOpen ≤ Ω) (u : Wkp volume Ω p 2)
    {f : E → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), -∫ x in Ω, Δ (φ : E → ℝ) x * Wkp.value 2 u x =
      ∫ x in Ω, f x * φ x)
    {v : E → ℝ} (hv : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 v x) :
    (∫ x in K.closedInterior, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, ∇ v x⟫) -
        (∑ i, ∫ x in (K.faceOpposite i).closedInterior,
          K.facetTrace hE hp i
            (Wkp.lineDerivL (K.facetNormal i) 1 (Wkp.restrictL hK 2 u)) x * v x ∂μHE[n]) =
      ∫ x in K.closedInterior, f x * v x := by
  -- Realize the test in the conjugate Sobolev space on the cell.
  let : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  obtain ⟨U, hU, hKU, hvU⟩ := exists_isOpen_superset_contDiffOn (by simp) hv
  obtain ⟨w, hw, hgw⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := p.conjExponent) hU hvU K.isCompact_closedInterior
    K.cellOpen_subset_closedInterior hKU
  have hc : ContinuousOn v (closure (K.cellOpen : Set E)) :=
    hvU.continuousOn.mono ((closure_minimal K.cellOpen_subset_closedInterior
      K.isCompact_closedInterior.isClosed).trans hKU)
  have hq := ENNReal.conjExponent_ne_top hp₁
  have h := K.setIntegral_cellOpen_inner_gradient_sub_sum_facetTrace_of_poisson
    hE hp hq hK u hf hu w
  have hcell : (K.cellOpen : Set E) =ᵐ[volume] K.closedInterior := by
    rw [K.coe_cellOpen_eq_interior (K.affineSpan_eq_top hE)]
    exact K.interior_ae_eq_closedInterior
  simp only [← setIntegral_congr_set hcell]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hgw] with x hx
      rw [hx]
    · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
      filter_upwards [K.facetTrace_ae_eq_of_continuousOn hE hq i hc hw] with x hx
      rw [hx]
  · refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx]

end Affine.Simplex
