/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.Geometry.Euclidean.Altitude
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.StarConvex
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.NumericalAnalysis.FiniteElement.Cell

/-!
# Green's first identity on a simplex

For a function in `W^{2,p}` and a test in `W^{1,q}` with finite conjugate exponents, integration
by parts on a simplex gives one boundary term per facet. The normal derivative on each facet
is the Sobolev trace of the weak derivative in its outward normal direction. In particular,
the formula applies to a Poisson solution of class `H²` tested against a different polynomial
on each cell, as required for consistency of the symmetric interior penalty method.

We use the simplex divergence theorem on restrictions of smooth functions and extend the
identity by density on convex domains. All three pairings are continuous by Hölder's inequality.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 38.2, pp. 201–202.
-/

public section

open MeasureTheory Module TauCeti TopologicalSpace InnerProductSpace Laplacian
open scoped Distributions ENNReal Gradient RealInnerProductSpace

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} (K : Simplex ℝ E (n + 1)) (hE : finrank ℝ E = n + 1)
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hp : p ≠ ⊤) (hq : q ≠ ⊤)

private theorem green_ofTestFunction (hn : 2 ≤ n + 1) [p.HolderConjugate q]
    (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    let u := Wkp.restrictL (le_top : K.cellOpen ≤ ⊤) 2
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)
    let v := W1p.restrictL (le_top : K.cellOpen ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ q ψ)
    (∫ x in K.cellOpen, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫) +
        (∫ x in K.cellOpen, Wkp.value 0 (Wkp.laplacianL 0 u) x * W1p.value v x) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i (Wkp.lineDerivL (K.facetNormal i) 1 u) x *
          K.facetTrace hE hq i v x ∂μHE[n] := by
  intro u v
  have hφ : W1p.gradient (Wkp.firstOrder 1 u) =ᵐ[volume.restrict K.cellOpen]
      ∇ (φ : E → ℝ) := by
    rw [Wkp.firstOrder_one, Wkp.lowerOrder_restrictL, Wkp.lowerOrder_ofTestFunctionₗ,
      Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one]
    exact W1p.gradient_restrictL_ofTestFunctionₗ_ae le_top φ
  have hΔ : Wkp.value 0 (Wkp.laplacianL 0 u) =ᵐ[volume.restrict K.cellOpen]
      Δ (φ : E → ℝ) := by
    refine (Wkp.value_laplacianL_zero_ae_eq_trace u).trans ?_
    filter_upwards [Wkp.iteratedGradient_restrictL_ae (le_top : K.cellOpen ≤ ⊤) 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ),
      ae_restrict_of_ae_restrict_of_subset (Set.subset_univ (K.cellOpen : Set E))
        (Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq (mu := volume) (p := p) φ)]
      with x hx hy using (congrArg (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A) hx).trans hy
  have hψ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
    (le_top : K.cellOpen ≤ ⊤) ψ
  have hg := contDiff_gradient_testFunction φ
  have hdiv := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hE hn
    (u := fun x ↦ ψ x • ∇ (φ : E → ℝ) x)
    (fun _ _ ↦ ((ψ.contDiff.smul hg).of_le (by simp)).contDiffAt)
  rw [← integral_add ((Lp.memLp _).integrable_inner_of_holderConjugate (Lp.memLp _))
    ((Lp.memLp _).integrable_mul (Lp.memLp _))]
  refine Eq.trans ?_ (hdiv.trans ?_)
  · rw [← setIntegral_congr_set K.interior_ae_eq_closedInterior,
      ← K.coe_cellOpen_eq_interior (K.affineSpan_eq_top hE)]
    refine integral_congr_ae ?_
    filter_upwards [hφ, hΔ, hψ, W1p.gradient_restrictL_ofTestFunctionₗ_ae
      (mu := volume) (p := q) (le_top : K.cellOpen ≤ ⊤) ψ] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, real_inner_comm, inner_gradient_left]
    rw [trace_fderiv_smul (ψ.contDiff.differentiable (by simp) x)
      (hg.differentiable (by simp) x), ← laplacian_eq_trace_fderiv_gradient]
    ac_rfl
  · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    have ht := K.facetTrace_ae_eq_of_continuousOn hE hp i
      (hg.continuous.inner continuous_const).continuousOn
      (u := Wkp.lineDerivL (K.facetNormal i) 1 u) (by
        rw [← Wkp.value_one]
        filter_upwards [Wkp.value_lineDerivL_ae (K.facetNormal i) 1 u, hφ] with x hx hy
        rw [hx, hy])
    filter_upwards [ht, K.facetTrace_ae_eq_of_continuousOn hE hq i
      ψ.continuous.continuousOn hψ] with x hx hy
    rw [hx, hy, real_inner_smul_left, mul_comm]

/-- **Green's first identity on a simplex** in dimension at least two. For finite conjugate
exponents, pairing the weak Laplacian of `u` with `v` and adding the gradient pairing gives
the sum of the pairings of the normal derivative of `u` with the trace of `v` on the facets.
Each normal derivative is taken in the outward direction of its own facet. -/
theorem setIntegral_inner_gradient_add_setIntegral_laplacian_eq_sum_facetTrace
    (hn : 2 ≤ n + 1) [p.HolderConjugate q]
    (u : Wkp volume K.cellOpen p 2) (v : W1p volume K.cellOpen q) :
    (∫ x in K.cellOpen, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫) +
        (∫ x in K.cellOpen, Wkp.value 0 (Wkp.laplacianL 0 u) x * W1p.value v x) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i (Wkp.lineDerivL (K.facetNormal i) 1 u) x *
          K.facetTrace hE hq i v x ∂μHE[n] := by
  -- Use the continuous Hölder pairings on the product of the two Sobolev spaces.
  let L := fun z : Wkp volume K.cellOpen p 2 × W1p volume K.cellOpen q ↦
    (innerSL ℝ).lpPairing _ p q
      (W1p.gradient (Wkp.firstOrderL 1 z.1)) (W1p.gradient z.2) +
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p q
      (Wkp.valueL 0 (Wkp.laplacianL 0 z.1)) (W1p.value z.2)
  let R := fun z : Wkp volume K.cellOpen p 2 × W1p volume K.cellOpen q ↦
    ∑ i, (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p q
      (K.facetTrace hE hp i (Wkp.lineDerivL (K.facetNormal i) 1 z.1))
      (K.facetTrace hE hq i z.2)
  have hd := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_convex
    (mu := volume) hp 2 K.convex_cellOpen
  have hd' := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_convex
    (mu := volume) hq 1 K.convex_cellOpen
  rw [Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one] at hd'
  -- The pairing takes a real bilinear map, while innerSL is stated for sesquilinear maps.
  have hinner (a b : E) : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a b = ⟪a, b⟫ :=
    innerSL_apply_apply ℝ a b
  -- The two restrictions can be approximated independently.
  have heq : L = R := by
    refine (hd.prodMap hd').equalizer (by unfold L; fun_prop) (by unfold R; fun_prop) ?_
    funext ⟨φ, ψ⟩
    have h := K.green_ofTestFunction hE hp hq hn φ ψ
    dsimp only at h
    rw [← Wkp.firstOrderL_apply, ← Wkp.valueL_apply] at h
    simp only [L, R, ContinuousLinearMap.lpPairing_eq_integral, hinner,
      ContinuousLinearMap.mul_apply']
    exact h
  rw [← Wkp.firstOrderL_apply, ← Wkp.valueL_apply]
  have h := congrFun heq (u, v)
  simp only [L, R, ContinuousLinearMap.lpPairing_eq_integral, hinner,
    ContinuousLinearMap.mul_apply'] at h
  exact h

/-- **Cellwise consistency for Poisson's equation with Sobolev tests.** If `u ∈ W^{2,p}(Ω)`
solves `-Δu = f` distributionally, then the gradient pairing minus the outward flux equals
the load on the open cell for every `W^{1,q}` test, with finite conjugate exponents `p, q`.
Both the normal derivative and the test are traced from inside the cell. -/
theorem setIntegral_cellOpen_inner_gradient_sub_sum_facetTrace_of_poisson
    (hn : 2 ≤ n + 1) [p.HolderConjugate q] {Ω : Opens E} (hK : K.cellOpen ≤ Ω)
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
    hE hp hq hn (Wkp.restrictL hK 2 u) v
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
theorem setIntegral_inner_gradient_sub_sum_facetTrace_of_poisson (hn : 2 ≤ n + 1)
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
    hE hp hq hn hK u hf hu w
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
