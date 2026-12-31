/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Tangential derivatives on the reduced boundary and on the boundary of a Lipschitz domain

Let `F` be a finite-dimensional real inner product space of dimension `n`, and let `ν` be the
measure-theoretic outer normal (`TauCeti.outerNormal`) of a set `s ⊆ F`. For two vectors `v` and
`w`, the first-order operator

`M f = ⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f`

differentiates `f` in the direction `⟪v, ν⟫ w - ⟪w, ν⟫ v`, which is orthogonal to `ν`, so it is a
tangential derivative along the reduced boundary `∂*s`. For vectors `eⱼ`, `eₖ` of an orthonormal
basis it is the operator `νⱼ ∂ₖ - νₖ ∂ⱼ`. This file proves that `M f` has integral zero over
`∂*s` for the surface measure `Hⁿ⁻¹`, and the resulting formula of integration by parts, in which
there is no boundary term. The set `s` is arbitrary, except that `∂*s` is assumed bounded; the
functions are of class `C¹` near the closure of `∂*s`, with values in a real normed space.

For a Lipschitz domain `Ω` the reduced boundary is the whole frontier up to a set of surface measure
zero, so that an integral over the frontier is one over the reduced boundary, and both statements
apply when the frontier is bounded. On a domain of class `C²` the outer normal is moreover the
pointwise outer unit normal `Set.outerUnitNormal`, and the two statements are given in that form as
well, for the surface measure `TauCeti.boundaryMeasure`.

## Main results

* `TauCeti.integrableOn_reducedBoundary_inner_outerNormal_smul`: a component of the outer normal
  times a function continuous on the closure of a bounded reduced boundary is integrable over the
  reduced boundary.
* `TauCeti.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero`: the tangential
  derivative `M f` has integral zero over a bounded reduced boundary.
* `TauCeti.setIntegral_reducedBoundary_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg`: integration by
  parts, `∫ B(f, M g) = -∫ B(M f, g)` for a continuous bilinear map `B`.
* `Set.IsLipschitzDomain.setIntegral_frontier_eq_setIntegral_reducedBoundary`: an integral over the
  frontier of a Lipschitz domain is an integral over its reduced boundary.
* `Set.IsC2Domain.integral_smul_fderiv_sub_smul_fderiv_eq_zero` and
  `Set.IsC2Domain.integral_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg`: the two statements over the
  bounded frontier of a `C²` domain, with the outer unit normal.

## References

* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, Wiley, 1983, Chapter 2.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapter 7.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 15.9 (the Gauss–Green formula on the reduced boundary).
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped Distributions ENNReal RealInnerProductSpace Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {s : Set F}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Integrability of a component of the outer normal times a continuous function.** If the reduced
boundary of `s` is bounded and `g` is continuous on its closure, then `⟪v, ν⟫ g` is integrable over
the reduced boundary for the surface measure, where `ν` is the outer normal of `s`. -/
theorem integrableOn_reducedBoundary_inner_outerNormal_smul
    (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s)) {g : F → G}
    (hg : ContinuousOn g (closure (reducedBoundary volume ⊤ s))) (v : F) :
    IntegrableOn (fun x ↦ ⟪v, outerNormal volume ⊤ s x⟫ • g x) (reducedBoundary volume ⊤ s)
      μHE[finrank ℝ F - 1] := by
  have hfin := euclideanHausdorffMeasure_reducedBoundary_lt_top hb (subset_univ _)
  refine (hg.integrableOn_of_subset_isCompact hb.isCompact_closure measurableSet_reducedBoundary
    subset_closure hfin.ne).bdd_smul ‖v‖
    measurable_outerNormal.const_inner.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary] with x hx
  simpa [norm_outerNormal hx] using norm_inner_le_norm (𝕜 := ℝ) v (outerNormal volume ⊤ s x)

omit [MeasurableSpace F] [BorelSpace F] in
/-- In dimension at most one the integrands of this file vanish, since any two vectors are multiples
of one vector. -/
private theorem inner_smul_apply_sub_inner_smul_apply_eq_zero (hn : finrank ℝ F ≤ 1)
    (L : F →L[ℝ] G) (v w z : F) : ⟪v, z⟫ • L w - ⟪w, z⟫ • L v = 0 := by
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 hn
  obtain ⟨a, rfl⟩ := hu v
  obtain ⟨b, rfl⟩ := hu w
  simp only [real_inner_smul_left, map_smul]
  module

/-- The integrands of this file are integrable: `⟪v, ν⟫ g₁ - ⟪w, ν⟫ g₂` is integrable over a bounded
reduced boundary for `g₁` and `g₂` continuous on its closure. -/
private theorem integrableOn_reducedBoundary_smul_sub_smul
    (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s)) {g₁ g₂ : F → G}
    (hg₁ : ContinuousOn g₁ (closure (reducedBoundary volume ⊤ s)))
    (hg₂ : ContinuousOn g₂ (closure (reducedBoundary volume ⊤ s))) (v w : F) :
    IntegrableOn (fun x ↦ ⟪v, outerNormal volume ⊤ s x⟫ • g₁ x -
      ⟪w, outerNormal volume ⊤ s x⟫ • g₂ x) (reducedBoundary volume ⊤ s) μHE[finrank ℝ F - 1] :=
  (integrableOn_reducedBoundary_inner_outerNormal_smul hb hg₁ v).sub
    (integrableOn_reducedBoundary_inner_outerNormal_smul hb hg₂ w)

/-- The case of a test function: the Gauss–Green formula for the divergence-free field
`Dφ w • v - Dφ v • w`. -/
private theorem setIntegral_reducedBoundary_testFunction_eq_zero (φ : 𝓓(⊤, ℝ)) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ φ x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ φ x v) ∂μHE[finrank ℝ F - 1] = 0 := by
  rcases Nat.lt_or_ge (finrank ℝ F) 2 with hn | hn
  · simp only [inner_smul_apply_sub_inner_smul_apply_eq_zero (Nat.lt_succ_iff.1 hn), integral_zero]
  -- The reduced boundary is empty unless `s` has locally finite perimeter.
  by_cases hs : LocallyIntegrableOn (s.indicator (1 : F → ℝ)) (⊤ : Opens F) volume ∧
      ∀ K, IsCompact K → K ⊆ (⊤ : Opens F) →
        ∃ U : Opens F, K ⊆ (U : Set F) ∧ totalVariationOn volume U (s.indicator 1) ≠ ∞
  swap
  · simp [reducedBoundary_eq_empty_of_not hs]
  have hφ : ContDiff ℝ 2 φ := φ.contDiff.of_le (by simp)
  have hc := φ.hasCompactSupport
  have hD : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h := integral_trace_fderiv_mul_indicator_eq_setIntegral_inner_outerNormal hn hs.1 hs.2
    (φ := fun x ↦ fderiv ℝ φ x w • v - fderiv ℝ φ x v • w) (by fun_prop)
    (((hc.fderiv_apply ℝ w).smul_right).sub ((hc.fderiv_apply ℝ v).smul_right)) (subset_univ _)
  simp only [(hφ.contDiffAt.isSymmSndFDerivAt (by simp)).trace_fderiv_smul_sub_smul_eq_zero
    (hD.differentiable one_ne_zero _), zero_mul, integral_zero, inner_sub_left,
    real_inner_smul_left] at h
  simpa only [smul_eq_mul, mul_comm] using h.symm

/-- The scalar case, by approximation with test functions whose derivatives converge uniformly. -/
private theorem setIntegral_reducedBoundary_real_eq_zero
    (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s)) {f : F → ℝ}
    (hf : ∀ x ∈ closure (reducedBoundary volume ⊤ s), ContDiffAt ℝ 1 f x) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) ∂μHE[finrank ℝ F - 1] = 0 := by
  -- Replace `f` by a compactly supported function of class `C¹`.
  obtain ⟨g, hg, hgc, hgf⟩ := hb.isCompact_closure.exists_contDiff_eventuallyEq 1 hf
  rw [setIntegral_congr_fun measurableSet_reducedBoundary fun x hx ↦ by
    rw [← (hgf x (subset_closure hx)).fderiv_eq]]
  set C := 2 * ‖v‖ * ‖w‖ * (μHE[finrank ℝ F - 1] : Measure F).real (reducedBoundary volume ⊤ s)
  have hD {h : F → ℝ} (hh : ContDiff ℝ 1 h) (u : F) :
      ContinuousOn (fun x ↦ fderiv ℝ h x u) (closure (reducedBoundary volume ⊤ s)) :=
    ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  -- It suffices to bound the integral by `C * ε` for every `ε > 0`.
  refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ C * ε)
    (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨φ, -, hφ⟩ := hg.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⊤) hgc.isCompact
    subset_rfl one_pos (subset_univ _) hε
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  rw [← sub_zero (∫ x in reducedBoundary volume ⊤ s, _ ∂_),
    ← setIntegral_reducedBoundary_testFunction_eq_zero (s := s) φ v w,
    ← integral_sub (integrableOn_reducedBoundary_smul_sub_smul hb (hD hg w) (hD hg v) v w)
      (integrableOn_reducedBoundary_smul_sub_smul hb (hD hφ1 w) (hD hφ1 v) v w)]
  refine (norm_setIntegral_le_of_norm_le_const
    (euclideanHausdorffMeasure_reducedBoundary_lt_top hb (subset_univ _)) (C := 2 * ‖v‖ * ‖w‖ * ε)
    fun x hx ↦ ?_).trans_eq (by ring)
  have hbd (u z : F) : |⟪u, outerNormal volume ⊤ s x⟫ * (fderiv ℝ g x z - fderiv ℝ φ x z)| ≤
      ‖u‖ * (ε * ‖z‖) := by
    rw [abs_mul]
    gcongr
    · simpa [norm_outerNormal hx] using abs_real_inner_le_norm u (outerNormal volume ⊤ s x)
    · exact (fderiv ℝ g x - fderiv ℝ φ x).le_of_opNorm_le
        (by simpa only [dist_comm, dist_eq_norm] using (hφ x).2) z
  have h1 := abs_le.1 (hbd v w)
  have h2 := abs_le.1 (hbd w v)
  simp only [smul_eq_mul]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Tangential derivatives integrate to zero over the reduced boundary.** Let `s` be a set whose
reduced boundary `∂*s` is bounded, with outer normal `ν`. If `f` is of class `C¹` near every point
of the closure of `∂*s`, then for all vectors `v`, `w`,

`∫_{∂*s} (⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f) dHⁿ⁻¹ = 0`.

If `s` does not have locally finite perimeter, the reduced boundary is empty. In dimension at most
one the integrand vanishes. -/
theorem setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero
    (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s)) {f : F → G}
    (hf : ∀ x ∈ closure (reducedBoundary volume ⊤ s), ContDiffAt ℝ 1 f x) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) ∂μHE[finrank ℝ F - 1] = 0 := by
  by_cases hG : CompleteSpace G
  swap
  · exact integral_of_not_completeSpace hG
  have hD (u : F) : ContinuousOn (fun x ↦ fderiv ℝ f x u)
      (closure (reducedBoundary volume ⊤ s)) := fun x hx ↦
    (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  -- Continuous linear functionals reduce the statement to scalar functions.
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  rw [← ℓ.integral_comp_comm (integrableOn_reducedBoundary_smul_sub_smul hb (hD w) (hD v) v w),
    ← setIntegral_reducedBoundary_real_eq_zero hb
      (fun x hx ↦ ℓ.contDiff.contDiffAt.comp x (hf x hx)) v w]
  refine setIntegral_congr_fun measurableSet_reducedBoundary fun x hx ↦ ?_
  simp [ℓ.fderiv_comp_left ((hf x (subset_closure hx)).differentiableAt one_ne_zero)]

/-- **Integration by parts for tangential derivatives over the reduced boundary.** Let `s` be a set
whose reduced boundary `∂*s` is bounded, with outer normal `ν`, and let
`M h = ⟪v, ν⟫ ∂_w h - ⟪w, ν⟫ ∂_v h` for fixed vectors `v` and `w`. If `f` and `g` are of class `C¹`
near every point of the closure of `∂*s`, then for every continuous bilinear map `B`,

`∫_{∂*s} B(f, M g) dHⁿ⁻¹ = -∫_{∂*s} B(M f, g) dHⁿ⁻¹`. -/
theorem setIntegral_reducedBoundary_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s))
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G) {f : F → G₁} {g : F → G₂}
    (hf : ∀ x ∈ closure (reducedBoundary volume ⊤ s), ContDiffAt ℝ 1 f x)
    (hg : ∀ x ∈ closure (reducedBoundary volume ⊤ s), ContDiffAt ℝ 1 g x) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, B (f x) (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ g x w -
        ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ g x v) ∂μHE[finrank ℝ F - 1] =
      -∫ x in reducedBoundary volume ⊤ s, B (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
        ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) (g x) ∂μHE[finrank ℝ F - 1] := by
  set S := reducedBoundary volume ⊤ s
  have hf' : ContinuousOn f (closure S) := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hg' : ContinuousOn g (closure S) := fun x hx ↦
    (hg x hx).continuousAt.continuousWithinAt
  have hDf (u : F) : ContinuousOn (fun x ↦ fderiv ℝ f x u) (closure S) := fun x hx ↦
    (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hDg (u : F) : ContinuousOn (fun x ↦ fderiv ℝ g x u) (closure S) := fun x hx ↦
    (((hg x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hi₁ := integrableOn_reducedBoundary_smul_sub_smul hb
    (g₁ := fun x ↦ B (f x) (fderiv ℝ g x w)) (g₂ := fun x ↦ B (f x) (fderiv ℝ g x v))
    ((B.continuous.comp_continuousOn hf').clm_apply (hDg w))
    ((B.continuous.comp_continuousOn hf').clm_apply (hDg v)) v w
  have hi₂ := integrableOn_reducedBoundary_smul_sub_smul hb
    (g₁ := fun x ↦ B (fderiv ℝ f x w) (g x)) (g₂ := fun x ↦ B (fderiv ℝ f x v) (g x))
    ((B.continuous.comp_continuousOn (hDf w)).clm_apply hg')
    ((B.continuous.comp_continuousOn (hDf v)).clm_apply hg') v w
  rw [eq_neg_iff_add_eq_zero]
  simp only [map_sub, map_smul, sub_apply, smul_apply]
  rw [← integral_add hi₁ hi₂,
    ← setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero hb
      (f := fun x ↦ B (f x) (g x)) (fun x hx ↦
        (B.contDiff.contDiffAt.comp x (hf x hx)).clm_apply (hg x hx)) v w]
  refine setIntegral_congr_fun measurableSet_reducedBoundary fun x hx ↦ ?_
  have hD := B.fderiv_of_bilinear ((hf x (subset_closure hx)).differentiableAt one_ne_zero)
    ((hg x (subset_closure hx)).differentiableAt one_ne_zero)
  simp only [hD, add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, smul_add]
  abel

end TauCeti

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Set F}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For the surface measure, the integral of any function over the frontier of a Lipschitz domain is
its integral over the reduced boundary. -/
theorem setIntegral_frontier_eq_setIntegral_reducedBoundary (hΩ : Ω.IsLipschitzDomain E)
    (h : F → G) :
    ∫ x in frontier Ω, h x ∂μHE[finrank ℝ F - 1] =
      ∫ x in reducedBoundary volume ⊤ Ω, h x ∂μHE[finrank ℝ F - 1] :=
  setIntegral_congr_set (by
    simpa using hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) ⊤)

end Set.IsLipschitzDomain

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Tangential derivatives integrate to zero on a `C²` domain.** Let `Ω` be a `C²` domain with
bounded frontier and outer unit normal `ν`. If `f` is of class `C¹` near every frontier point, then
for all vectors `v`, `w` the integral of `⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f` over the boundary, against
the surface measure, vanishes. -/
theorem integral_smul_fderiv_sub_smul_fderiv_eq_zero (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded (frontier Ω)) {f : WithLp 2 (ℝ × E) → G}
    (hf : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 f x) (v w : WithLp 2 (ℝ × E)) :
    ∫ x, (⟪v, Ω.outerUnitNormal x⟫ • fderiv ℝ f x w -
      ⟪w, Ω.outerUnitNormal x⟫ • fderiv ℝ f x v) ∂boundaryMeasure Ω = 0 := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have hn : finrank ℝ (WithLp 2 (ℝ × E)) ≤ 1 := by
      simp [WithLp.finrank_prod, finrank_zero_of_subsingleton]
    simp only [inner_smul_apply_sub_inner_smul_apply_eq_zero hn, integral_zero]
  have hS := closure_minimal (reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤) (s := Ω))
    isClosed_frontier
  rw [boundaryMeasure_def, (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.setIntegral_frontier_eq_setIntegral_reducedBoundary]
  simpa only [hΩ.outerNormal_eq_outerUnitNormal (Opens.mem_top _)] using
    setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero
      (hb.subset reducedBoundary_subset_frontier) (fun x hx ↦ hf x (hS hx)) v w

/-- **Integration by parts for tangential derivatives on a `C²` domain.** Let `Ω` be a `C²` domain
with bounded frontier and outer unit normal `ν`, and let `M h = ⟪v, ν⟫ ∂_w h - ⟪w, ν⟫ ∂_v h` for
fixed vectors `v` and `w`. If `f` and `g` are of class `C¹` near every frontier point, then for
every continuous bilinear map `B`, the integral of `B(f, M g)` over the boundary, against the
surface measure, is minus that of `B(M f, g)`. -/
theorem integral_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded (frontier Ω))
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G) {f : WithLp 2 (ℝ × E) → G₁} {g : WithLp 2 (ℝ × E) → G₂}
    (hf : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 g x)
    (v w : WithLp 2 (ℝ × E)) :
    ∫ x, B (f x) (⟪v, Ω.outerUnitNormal x⟫ • fderiv ℝ g x w -
        ⟪w, Ω.outerUnitNormal x⟫ • fderiv ℝ g x v) ∂boundaryMeasure Ω =
      -∫ x, B (⟪v, Ω.outerUnitNormal x⟫ • fderiv ℝ f x w -
        ⟪w, Ω.outerUnitNormal x⟫ • fderiv ℝ f x v) (g x) ∂boundaryMeasure Ω := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have hn : finrank ℝ (WithLp 2 (ℝ × E)) ≤ 1 := by
      simp [WithLp.finrank_prod, finrank_zero_of_subsingleton]
    simp only [inner_smul_apply_sub_inner_smul_apply_eq_zero hn, map_zero, zero_apply,
      integral_zero, neg_zero]
  have hS := closure_minimal (reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤) (s := Ω))
    isClosed_frontier
  simp only [boundaryMeasure_def, (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.setIntegral_frontier_eq_setIntegral_reducedBoundary]
  simpa only [hΩ.outerNormal_eq_outerUnitNormal (Opens.mem_top _)] using
    setIntegral_reducedBoundary_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg
      (hb.subset reducedBoundary_subset_frontier) B (fun x hx ↦ hf x (hS hx))
      (fun x hx ↦ hg x (hS hx)) v w

end Set.IsC2Domain
