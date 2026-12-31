/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Support

/-!
# The weak divergence of a weakly differentiable vector field

Let `g : E → E` be a vector field on an open set `Ω` of a finite-dimensional real inner product
space, with weak derivative `G : E → E →L[ℝ] E`. Its divergence is the trace of its derivative,
and this holds in the weak sense: for every test function `φ` on `Ω`,

`∫ ⟪∇φ, g⟫ = -∫ φ • tr G`.

Applied to the weak gradient `g` of a scalar function `u`, together with
`TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_inner`, this gives the pairing
`∫ Δφ • u = ∫ φ • tr G`. For an additive Haar measure, it says that the distributional Laplacian
of a twice weakly differentiable function is the trace of its weak Hessian. This identity is what
makes the weak formulation `∫ Δφ • u = ∫ φ • f` of Poisson's equation `Δu = f` agree with the
strong one, `tr G = f` almost everywhere, for twice weakly differentiable `u`.

Dually, a weakly differentiable function `u : E → F` with weak derivative `U` pairs with the
divergence of a test vector field `φ` as `∫ div φ • u = -∫ U φ`. This identity only needs a
finite-dimensional real normed domain and a real normed codomain. For scalar `u`, it is the
identity behind total variation, a supremum of the left-hand side over `‖φ‖ ≤ 1`. Against an
additive Haar measure, taking `u = 1` gives `∫ div φ = 0`.

Applied to the test vector field `φ ∇χ` for a smooth cutoff `χ` compactly supported in `Ω`, whose
divergence is `⟪∇φ, ∇χ⟫ + φ Δχ`, the pairing localizes Poisson's equation: if `v` has weak
gradient `g` and solves `Δv = f` on `Ω`, then `Δ(χ v) = χ f + 2 ⟪∇χ, g⟫ + v Δχ` against every
smooth function on the whole space.

No boundedness or boundary regularity of `Ω` is used. Except for `∫ div φ = 0`, which needs an
additive Haar measure, the measure need not be a Haar measure: the trace identity, the Laplacian
identity and the pairing `∫ div φ • u = -∫ U φ` all come from the defining integration-by-parts
identities of weak derivatives. For a general measure these are adjoint identities relative to
`μ`; their usual distributional interpretation requires an additive Haar measure.

## Main declarations

* `TauCeti.HasWeakFDerivOn.integral_apply_gradient_eq_neg_integral_smul_traceL`: the weak
  divergence of a weakly differentiable one-form is the trace of its weak derivative.
* `TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace`: the weak
  divergence of a weakly differentiable vector field is the trace of its weak derivative.
* `TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_integral_smul_trace`: the Laplacian
  pairing of a twice weakly differentiable function is given by the trace of its weak Hessian.
* `TauCeti.integral_inner_gradient_sum_eq_neg_integral_trace`: integration by parts for the
  divergence `∑ₖ ∂ₖ(F eₖ)` of a matrix field `F` with weak derivatives in the directions of an
  orthonormal basis.
* `TauCeti.HasWeakFDerivOn.integral_divergenceCLM_smul_eq_neg_integral`: a weakly differentiable
  function pairs with the divergence of a test vector field through its weak derivative.
* `TestFunction.integral_divergenceCLM_eq_zero`: the divergence of a test vector field has
  integral zero against an additive Haar measure.
* `TauCeti.HasWeakFDerivOn.integral_inner_gradient_add_mul_laplacian_mul_eq`: integration by
  parts against the divergence `⟪∇φ, ∇χ⟫ + φ Δχ` of a cutoff gradient field `φ ∇χ`.
* `TauCeti.HasWeakFDerivOn.integral_laplacian_mul_cutoff_mul_eq`: the weak Leibniz rule
  `Δ(χ v) = χ f + 2 ⟪∇χ, g⟫ + v Δχ` for a cutoff `χ` of a weak solution `v` of `Δv = f`.
* `TauCeti.dist_integral_trace_fderiv_mul_le`: the pairing `∫ div φ * u` of `C¹` vector fields
  supported in a fixed set `K` with a function integrable on `K` depends continuously on
  `Dφ` in the uniform norm.
* `TauCeti.exists_testFunction_norm_le_and_integral_trace_fderiv_fun_smul_mul_le`,
  `TauCeti.ofReal_integral_trace_fderiv_fun_smul_mul_le_iSup`: in the pairing `∫ tr D(g X) * u` with
  a `C¹` multiplier `g`, a `C¹` vector field `X` with compact support in `Ω` and `‖X‖ ≤ ρ` is
  approximated from below by test vector fields obeying the same bound.
* `TauCeti.continuousOn_trace_fderiv`, `TauCeti.integrable_mul_trace_fderiv`: the divergence
  `tr (DV)` of a `C¹` vector field is continuous, and integrable against a compactly supported
  continuous weight.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2.1 and §6.3.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

section InnerProductSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The weak divergence of a one-form is the trace of its weak derivative.** If the one-form `a`
with values in `F` has weak derivative `D` on `Ω`, then for every test function `φ` on `Ω`,
`∫ a(∇φ) ∂μ = -∫ φ • tr D ∂μ`, where `tr D = ∑ᵢ D eᵢ eᵢ` in an orthonormal basis. -/
theorem HasWeakFDerivOn.integral_apply_gradient_eq_neg_integral_smul_traceL
    [OpensMeasurableSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E → E →L[ℝ] F} {D : E → E →L[ℝ] E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω a D) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, a x (∇ (φ : E → ℝ) x) ∂μ = -∫ x, (φ : E → ℝ) x • traceL (D x) ∂μ := by
  -- If `F` is not complete, both integrals are `0`.
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  set b := stdOrthonormalBasis ℝ E
  -- The component `a(bᵢ)` has weak derivative `D bᵢ bᵢ` in the direction `bᵢ`.
  have hdir (i) : HasWeakLineDerivOn μ Ω (fun x ↦ a x (b i)) (fun x ↦ D x (b i) (b i)) (b i) :=
    (h.hasWeakLineDerivOn (b i)).clm_comp (.apply ℝ F (b i))
  have hgrad (x) : a x (∇ (φ : E → ℝ) x) =
      ∑ i, lineDeriv ℝ (φ : E → ℝ) x (b i) • a x (b i) := by
    conv_lhs => rw [← b.sum_repr' (∇ (φ : E → ℝ) x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_gradient_right,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    simp
  simp only [hgrad, ContinuousLinearMap.traceL_apply_eq_sum _ b, Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ ↦
      integrable_lineDeriv_smul_of_locallyIntegrableOn (hdir i).locallyIntegrableOn φ (b i),
    integral_finsetSum _ fun i _ ↦ φ.integrable_smul (hdir i).locallyIntegrableOn_deriv,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (hdir i).integral_lineDeriv_smul_eq_neg_integral_smul φ

/-- **The weak divergence is the trace of the weak derivative.** If the vector field `g` has weak
derivative `G` on `Ω`, then for every test function `φ` on `Ω`,
`∫ ⟪∇φ, g⟫ ∂μ = -∫ φ • tr G ∂μ`. -/
theorem HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace
    [OpensMeasurableSpace E] {g : E → E} {G : E → E →L[ℝ] E} (h : HasWeakFDerivOn μ Ω g G)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪∇ (φ : E → ℝ) x, g x⟫_ℝ ∂μ =
      -∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂μ := by
  have htr (x) : traceL ((innerSL ℝ).comp (G x)) = LinearMap.trace ℝ E (G x) := by
    simp [ContinuousLinearMap.traceL_apply, real_inner_comm,
      LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  have hinner (v w : E) : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v w = ⟪w, v⟫_ℝ :=
    (innerSL_apply_apply ℝ v w).trans (real_inner_comm w v)
  simpa only [hinner, htr] using
    (h.clm_comp (innerSL ℝ)).integral_apply_gradient_eq_neg_integral_smul_traceL φ

/-- **The Laplacian pairing is given by the trace of the weak Hessian.** If `u` has weak
gradient `g` on `Ω` and `g` has weak derivative `G` there, then for every test function `φ` on
`Ω`, `∫ Δφ • u ∂μ = ∫ φ • tr G ∂μ`. For an additive Haar measure, this identifies the
distributional Laplacian of `u` with the trace of its weak Hessian. -/
theorem HasWeakFDerivOn.integral_laplacian_smul_eq_integral_smul_trace [OpensMeasurableSpace E]
    {u : E → ℝ} {g : E → E} {G : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn μ Ω u fun x => innerSL ℝ (g x)) (hg : HasWeakFDerivOn μ Ω g G)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂μ := by
  rw [hu.integral_laplacian_smul_eq_neg_integral_inner φ,
    hg.integral_inner_gradient_eq_neg_integral_smul_trace φ, neg_neg]

/-- **Integration by parts for the divergence of a matrix field.** If `F` has weak derivatives
`F' k` on `Ω` in the directions `eₖ` of an orthonormal basis, then
`∫ ⟪∇χ, div F⟫ ∂μ = -∫ tr (D(∇χ) F) ∂μ` for every test function `χ` on `Ω`, where
`div F = ∑ₖ F' k eₖ` is the divergence of `F` in its second index. -/
theorem integral_inner_gradient_sum_eq_neg_integral_trace [OpensMeasurableSpace E] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {F : E → E →L[ℝ] E} {F' : ι → E → E →L[ℝ] E}
    (hF : ∀ k, HasWeakLineDerivOn μ Ω F (F' k) (b k)) (χ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪∇ (χ : E → ℝ) x, ∑ k, F' k x (b k)⟫_ℝ ∂μ =
      -∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (χ : E → ℝ)) x ∘L F x : E →L[ℝ] E) ∂μ := by
  -- The column `F eₖ` has weak derivative `F' k eₖ` in the direction `eₖ`.
  have hcol (k : ι) : HasWeakLineDerivOn μ Ω (fun x ↦ F x (b k)) (fun x ↦ F' k x (b k)) (b k) :=
    (hF k).clm_comp (ContinuousLinearMap.apply ℝ E (b k))
  have hk (k : ι) := (hcol k).integral_inner_lineDeriv_eq_neg (TestFunction.gradientCLM χ)
  have hl (x w : E) : lineDeriv ℝ (∇ (χ : E → ℝ)) x w = fderiv ℝ (∇ (χ : E → ℝ)) x w := by
    rw [← TestFunction.gradientCLM_apply, TestFunction.lineDeriv_eq_fderiv _ le_top]
  simp only [TestFunction.gradientCLM_apply, hl] at hk
  have hint (k : ι) : Integrable (fun x ↦ ⟪∇ (χ : E → ℝ) x, F' k x (b k)⟫_ℝ) μ := by
    simpa using TestFunction.integrable_inner (hcol k).locallyIntegrableOn_deriv
      (TestFunction.gradientCLM χ)
  have hint' (k : ι) :
      Integrable (fun x ↦ ⟪fderiv ℝ (∇ (χ : E → ℝ)) x (b k), F x (b k)⟫_ℝ) μ := by
    simpa using TestFunction.integrable_inner_fderiv (hcol k).locallyIntegrableOn
      (TestFunction.gradientCLM χ) (b k)
  simp_rw [TestFunction.trace_fderiv_gradient_comp_eq_sum_inner b, inner_sum]
  rw [integral_finsetSum _ fun k _ ↦ hint k, integral_finsetSum _ fun k _ ↦ hint' k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k, neg_neg]

end InnerProductSpace

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Integration by parts against a divergence.** If `u : E → F` has weak derivative `U` on
`Ω`, then for every test vector field `φ` on `Ω`, `∫ div φ • u ∂μ = -∫ U φ ∂μ`. -/
theorem HasWeakFDerivOn.integral_divergenceCLM_smul_eq_neg_integral [OpensMeasurableSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) (φ : 𝓓(Ω, E)) :
    ∫ x, TestFunction.divergenceCLM φ x • u x ∂μ = -∫ x, U x (φ x) ∂μ := by
  have := h.completeSpace
  let b := Module.finBasis ℝ E
  -- Coordinate functions replace inner products, so no inner product on `E` is needed.
  let ψ : Fin (Module.finrank ℝ E) → 𝓓(Ω, ℝ) := fun i =>
    TestFunction.postcompCLM (LinearMap.toContinuousLinearMap (b.coord i)) φ
  have hψ (i) : (ψ i : E → ℝ) = fun y => b.repr (φ y) i := by
    ext y
    simp [ψ]
  calc ∫ x, TestFunction.divergenceCLM φ x • u x ∂μ
      = ∑ i, ∫ x, lineDeriv ℝ (ψ i : E → ℝ) x (b i) • u x ∂μ := by
        simp_rw [TestFunction.divergenceCLM_apply_eq_sum b, ← hψ, Finset.sum_smul]
        exact integral_finsetSum _ fun i _ =>
          integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn (ψ i) (b i)
    _ = ∑ i, -∫ x, (ψ i : E → ℝ) x • U x (b i) ∂μ := Finset.sum_congr rfl fun i _ =>
        (h.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul (ψ i)
    _ = -∫ x, U x (φ x) ∂μ := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ =>
          TestFunction.integrable_smul (ψ i) (h.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hψ]
        simpa only [map_sum, map_smul] using congrArg (U x) (b.sum_repr (φ x))

/-- The divergence of a test vector field has integral zero against an additive Haar measure:
`∫ div φ ∂μ = 0`. -/
theorem _root_.TestFunction.integral_divergenceCLM_eq_zero [BorelSpace E] [μ.IsAddHaarMeasure]
    (φ : 𝓓(Ω, E)) : ∫ x, TestFunction.divergenceCLM φ x ∂μ = 0 := by
  have h : HasWeakFDerivOn μ Ω (fun _ => (1 : ℝ)) 0 := hasWeakFDerivOn_iff.mpr fun v => by
    simpa using hasWeakLineDerivOn_const (μ := μ) (Ω := Ω) (v := v) (1 : ℝ)
  simpa using h.integral_divergenceCLM_smul_eq_neg_integral φ

omit [MeasurableSpace E] [FiniteDimensional ℝ E] in
/-- The trace of the derivative of a vector field `V` is continuous on a set where `V` is `C¹`. In
infinite dimension the trace is `0` by Mathlib's convention, so this is a constant. -/
theorem continuousOn_trace_fderiv {V : E → E} {s : Set E} (hV : ∀ x ∈ s, ContDiffAt ℝ 1 V x) :
    ContinuousOn (fun x => LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) s := fun x hx =>
  (TauCeti.continuous_trace.continuousAt.comp
    ((hV x hx).fderiv_right (m := 0) le_rfl).continuousAt).continuousWithinAt

omit [FiniteDimensional ℝ E] in
/-- If `χ` is continuous with compact support inside a set `U` on which the vector field `V` is
`C¹`, then `χ tr (DV)` is integrable. This is the integrability of the right-hand side of the
weak divergence identity for a classical derivative. The set `U` need not be open, since the set
where `V` is `C¹` is open. -/
theorem integrable_mul_trace_fderiv [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ]
    {U : Set E} {χ : E → ℝ} {V : E → E} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) (hV : ∀ x ∈ U, ContDiffAt ℝ 1 V x) :
    Integrable (fun x => χ x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) μ := by
  have hopen : IsOpen {x | ContDiffAt ℝ 1 V x} := TauCeti.isOpen_setOf_contDiffAt (by simp)
  have hc := hχ.continuousOn.mul
    (continuousOn_trace_fderiv (V := V) (s := {x | ContDiffAt ℝ 1 V x}) fun x hx ↦ hx)
  exact (hc.continuous_of_tsupport_subset
    hopen (tsupport_mul_subset_left.trans (hχU.trans hV))).integrable_of_hasCompactSupport
      hχc.mul_right

/-- Vector fields supported in a fixed set `K` whose derivatives are uniformly close have
close divergence pairings `∫ div φ * u dμ` with a function `u` integrable on `K`. The constant is
the norm of the trace times `∫_K |u| dμ`. (If the two pairings are not integrable, both are `0`.) -/
theorem dist_integral_trace_fderiv_mul_le [OpensMeasurableSpace E] {u : E → ℝ} {K : Set E}
    (hu : IntegrableOn u K μ) {f g : E → E} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hfK : tsupport f ⊆ K) (hgK : tsupport g ⊆ K) {ε : ℝ}
    (hε : ∀ x, dist (fderiv ℝ f x) (fderiv ℝ g x) ≤ ε) :
    dist (∫ x, LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E) * u x ∂μ)
      (∫ x, LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) * u x ∂μ) ≤
      ‖traceCLM ℝ E‖ * ε * ∫ x in K, ‖u x‖ ∂μ := by
  have hdiv {h : E → E} (hh : ContDiff ℝ 1 h) :
      Continuous fun x => LinearMap.trace ℝ E (fderiv ℝ h x : E →ₗ[ℝ] E) :=
    continuousOn_univ.mp (continuousOn_trace_fderiv fun x _ => hh.contDiffAt)
  -- Both integrands vanish off `K`, where `u` is integrable.
  have hvan {h : E → E} (hhK : tsupport h ⊆ K) (x : E) (hx : x ∉ K) :
      LinearMap.trace ℝ E (fderiv ℝ h x : E →ₗ[ℝ] E) * u x = 0 := by
    simp [image_eq_zero_of_notMem_tsupport fun h' => hx (hhK (tsupport_fderiv_subset ℝ h'))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hvan hfK),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hvan hgK), dist_eq_norm]
  -- The difference of the two integrands is dominated by a multiple of `‖u‖`.
  have hbound : ∀ x, ‖(LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E) -
      LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E)) * u x‖ ≤ ‖traceCLM ℝ E‖ * ε * ‖u x‖ := by
    intro x
    have htr : LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E) -
        LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) =
          traceCLM ℝ E (fderiv ℝ f x - fderiv ℝ g x) := by
      simp [map_sub]
    rw [htr, norm_mul]
    gcongr
    exact ((traceCLM ℝ E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hε x) (norm_nonneg _))
  have hH : IntegrableOn (fun x => (LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E) -
      LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E)) * u x) K μ :=
    Integrable.mono' (hu.norm.const_mul _)
      (((hdiv hf).sub (hdiv hg)).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)
  by_cases hF : IntegrableOn (fun x => LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E) * u x) K μ
  · have hG : IntegrableOn (fun x => LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) * u x) K μ := by
      convert hF.sub hH using 2 with x
      simp only [Pi.sub_apply]
      ring
    rw [← integral_sub hF hG, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hu.norm.const_mul _)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [← sub_mul]
    exact hbound x
  · have hG : ¬ IntegrableOn
        (fun x => LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) * u x) K μ := fun hG => hF (by
      convert hG.add hH using 2 with x
      simp only [Pi.add_apply]
      ring)
    rw [integral_undef hF, integral_undef hG, sub_zero, norm_zero]
    have hε0 : 0 ≤ ε := (dist_nonneg).trans (hε 0)
    positivity

omit [FiniteDimensional ℝ E] in
/-- **Bounded approximation in the divergence pairing.** Let `X` be a `C¹` vector field with
compact support in `Ω` and `‖X x‖ ≤ ρ x` everywhere, for a function `ρ` bounded below by a
positive constant near every point of the support of `X`, and let `u` be locally integrable on
`Ω`. For a `C¹` multiplier `g` and every `ε > 0` there is a test vector field `φ` on `Ω` with
`‖φ x‖ ≤ ρ x` everywhere whose pairing `∫ tr D(g φ) * u dμ` is at least
`∫ tr D(g X) * u dμ - ε`. -/
theorem exists_testFunction_norm_le_and_integral_trace_fderiv_fun_smul_mul_le
    [OpensMeasurableSpace E] {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) {ρ : E → ℝ} {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) (hXΩ : tsupport X ⊆ Ω)
    (hρ : ∀ x ∈ tsupport X, ∃ m > 0, ∀ᶠ y in 𝓝 x, m ≤ ρ y)
    (hXρ : ∀ x, ‖X x‖ ≤ ρ x) {ε : ℝ} (hε : 0 < ε) : ∃ φ : 𝓓(Ω, E), (∀ x, ‖φ x‖ ≤ ρ x) ∧
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y => g y • X y) x : E →ₗ[ℝ] E) * u x ∂μ ≤
        (∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y => g y • φ y) x : E →ₗ[ℝ] E) * u x ∂μ) + ε := by
  -- In infinite dimension `X` vanishes, and so does `φ = 0`.
  rcases hXc.eq_zero_or_finiteDimensional ℝ hX.continuous with rfl | hE
  · exact ⟨0, fun x => by simpa using hXρ x, by simpa using hε.le⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hXc.isCompact.exists_cthickening_subset_open Ω.isOpen hXΩ
  set L := Metric.cthickening δ (tsupport X)
  have hL : IsCompact L := hXc.isCompact.cthickening
  -- A bound `B` for `g` and its derivative on `L`.
  obtain ⟨B₀, hB₀⟩ := hL.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ :=
    hL.exists_bound_of_continuousOn (hg.continuous_fderiv one_ne_zero).continuousOn
  set B := max (max B₀ B₁) 0
  set I := ∫ x in L, ‖u x‖ ∂μ
  set A := ‖traceCLM ℝ E‖ * (2 * B) * I + 1
  have hA : 0 < A := by positivity
  -- A test vector field `φ` bounded by `ρ` and `C¹`-close to `X`, to within `η = ε / A`.
  obtain ⟨φ, hφL, hφρ, hφ⟩ := hX.exists_testFunction_norm_le_and_dist_le_and_dist_fderiv_le
    hXc hδ hδΩ hρ hXρ (div_pos hε hA)
  have hφ1 : ContDiff ℝ 1 (φ : E → E) := φ.contDiff.of_le (by simp)
  -- By the Leibniz estimate, the derivatives of `g X` and `g φ` are within `2 B η`.
  have hD (x : E) : dist (fderiv ℝ (fun y => g y • X y) x) (fderiv ℝ (fun y => g y • φ y) x) ≤
      2 * B * (ε / A) := by
    by_cases hx : x ∈ L
    · have hgx := hg.differentiable one_ne_zero x
      have hφx := hφ1.differentiable one_ne_zero x
      have hXx := hX.differentiable one_ne_zero x
      rw [dist_comm, dist_eq_norm, ← fderiv_fun_sub (hgx.fun_smul hφx) (hgx.fun_smul hXx)]
      simp_rw [← smul_sub]
      refine (norm_fderiv_fun_smul_le hgx (hφx.fun_sub hXx)).trans ?_
      rw [fderiv_fun_sub hφx hXx, ← dist_eq_norm, ← dist_eq_norm, two_mul, add_mul]
      gcongr
      exacts [(hB₀ x hx).trans ((le_max_left _ _).trans (le_max_left _ _)), (hφ x).2,
        (hB₁ x hx).trans ((le_max_right _ _).trans (le_max_left _ _)), (hφ x).1]
    · have hXx : x ∉ tsupport fun y => g y • X y := fun h => hx
        (Metric.self_subset_cthickening _ (tsupport_smul_subset_right _ _ h))
      have hφx : x ∉ tsupport fun y => g y • φ y := fun h => hx (hφL
        (tsupport_smul_subset_right _ _ h))
      rw [fderiv_of_notMem_tsupport ℝ hXx, fderiv_of_notMem_tsupport ℝ hφx, dist_self]
      positivity
  have hdist := dist_integral_trace_fderiv_mul_le (f := fun y => g y • X y)
    (g := fun y => g y • φ y) (hu.integrableOn_compact_subset hδΩ hL) (hg.fun_smul hX)
    (hg.fun_smul hφ1) ((tsupport_smul_subset_right _ _).trans (Metric.self_subset_cthickening _))
    ((tsupport_smul_subset_right _ _).trans hφL) hD
  refine ⟨φ, hφρ, ?_⟩
  have hε' : ‖traceCLM ℝ E‖ * (2 * B * (ε / A)) * I ≤ ε := by
    calc ‖traceCLM ℝ E‖ * (2 * B * (ε / A)) * I = (‖traceCLM ℝ E‖ * (2 * B) * I) * (ε / A) := by
          ring
      _ ≤ A * (ε / A) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ hA.ne'
  rw [Real.dist_eq] at hdist
  linarith [(abs_sub_le_iff.1 hdist).1]

omit [FiniteDimensional ℝ E] in
/-- **Bounded approximation in the divergence pairing, supremum form.** For `u` locally integrable
on `Ω` and a `C¹` multiplier `g`, the pairing `∫ tr D(g X) * u dμ` of a `C¹` vector field `X` with
compact support in `Ω` and `‖X x‖ ≤ ρ x` everywhere, for a function `ρ` bounded below by a
positive constant near every point of the support of `X`, is at most the supremum of the same
pairings over test vector fields `φ` on `Ω` with `‖φ x‖ ≤ ρ x` everywhere. -/
theorem ofReal_integral_trace_fderiv_fun_smul_mul_le_iSup [OpensMeasurableSpace E] {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) {g : E → ℝ} (hg : ContDiff ℝ 1 g) {ρ : E → ℝ} {X : E → E}
    (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) (hXΩ : tsupport X ⊆ Ω)
    (hρ : ∀ x ∈ tsupport X, ∃ m > 0, ∀ᶠ y in 𝓝 x, m ≤ ρ y)
    (hXρ : ∀ x, ‖X x‖ ≤ ρ x) :
    ENNReal.ofReal
        (∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y => g y • X y) x : E →ₗ[ℝ] E) * u x ∂μ) ≤
      ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ ρ x), ENNReal.ofReal
        (∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y => g y • φ y) x : E →ₗ[ℝ] E) * u x ∂μ) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨φ, hφρ, hle⟩ := exists_testFunction_norm_le_and_integral_trace_fderiv_fun_smul_mul_le
    hu hg hX hXc hXΩ hρ hXρ (NNReal.coe_pos.2 hε)
  calc _ ≤ ENNReal.ofReal
          (∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y => g y • φ y) x : E →ₗ[ℝ] E) * u x ∂μ) + ε :=
        (ENNReal.ofReal_le_ofReal hle).trans
          (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal]))
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ ρ x) => ENNReal.ofReal
          (∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y => g y • φ y) x : E →ₗ[ℝ] E) * u x ∂μ)) φ hφρ

end NormedSpace

section Cutoff

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [OpensMeasurableSpace E]

/-- **Integration by parts against a cutoff gradient.** Let `v` have weak gradient `g` on `Ω` and
let `χ` be smooth with compact support in `Ω`. Then for every smooth `φ`,
`∫ (⟪∇φ, ∇χ⟫ + φ Δχ) v ∂μ = -∫ φ ⟪∇χ, g⟫ ∂μ`: the left side pairs `v` with `div (φ ∇χ)`, and
`φ ∇χ` is a test vector field on `Ω`. -/
theorem HasWeakFDerivOn.integral_inner_gradient_add_mul_laplacian_mul_eq {v : E → ℝ}
    {g : E → E} (hv : HasWeakFDerivOn μ Ω v fun x ↦ innerSL ℝ (g x)) {χ φ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, (⟪∇ φ x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * v x ∂μ = -∫ x, φ x * ⟪∇ χ x, g x⟫_ℝ ∂μ := by
  have hgχ : ContDiff ℝ ∞ (∇ χ) := hχ.gradient_right (m := ∞) (by simp)
  have hts : tsupport (fun x ↦ φ x • ∇ χ x) ⊆ tsupport χ :=
    (tsupport_smul_subset_right _ _).trans <|
      (isClosed_tsupport χ).tsupport_subset_iff.2 fun _ ↦ gradient_of_notMem_tsupport
  let Φ : 𝓓(Ω, E) := ⟨fun x ↦ φ x • ∇ χ x, hφ.smul hgχ,
    hχc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hχΩ⟩
  have hΦ : (Φ : E → E) = fun x ↦ φ x • ∇ χ x := TestFunction.coe_mk
  -- The divergence of the test vector field `φ ∇χ` is `⟪∇φ, ∇χ⟫ + φ Δχ`.
  have hdiv : ∀ x, TestFunction.divergenceCLM Φ x = ⟪∇ φ x, ∇ χ x⟫_ℝ + φ x * Δ χ x := fun x ↦ by
    rw [TestFunction.divergenceCLM_apply, hΦ,
      trace_fderiv_smul (hφ.differentiable (by simp) x) (hgχ.differentiable (by simp) x),
      laplacian_eq_trace_fderiv_gradient, inner_gradient_left, add_comm]
  simpa only [hdiv, hΦ, smul_eq_mul, innerSL_apply_apply, real_inner_smul_right,
    real_inner_comm (g _)] using hv.integral_divergenceCLM_smul_eq_neg_integral Φ

/-- **The Laplacian of a cutoff of a solution.** Let `v` have weak gradient `g` on `Ω` and solve
`Δv = f` against the test functions on `Ω`, and let `χ` be smooth with compact support in `Ω`.
Then `Δ(χ v) = χ f + 2 ⟪∇χ, g⟫ + v Δχ` against every smooth function on the whole space; no
support condition is needed on it, since `χ` has compact support. -/
theorem HasWeakFDerivOn.integral_laplacian_mul_cutoff_mul_eq {v f : E → ℝ} {g : E → E}
    (hv : HasWeakFDerivOn μ Ω v fun x ↦ innerSL ℝ (g x)) (hf : LocallyIntegrableOn f Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • v x ∂μ = ∫ x, (φ : E → ℝ) x • f x ∂μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, Δ φ x * (χ x * v x) ∂μ =
      ∫ x, φ x * (χ x * f x + 2 * ⟪∇ χ x, g x⟫_ℝ + Δ χ x * v x) ∂μ := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hcgχ : Continuous (∇ χ) := (hχ.gradient_right (m := 0) (by simp)).continuous
  -- Integrability of the five terms, each a continuous coefficient vanishing off `tsupport χ`.
  have hint : ∀ {c q : E → ℝ}, Continuous c → (∀ x ∉ tsupport χ, c x = 0) →
      LocallyIntegrableOn q Ω μ → Integrable (fun x ↦ c x * q x) μ := fun {c _} hc hc0 hq ↦ by
    simpa only [smul_eq_mul] using hq.integrable_smul_left_of_hasCompactSupport hc.continuousOn
      (.intro hχc hc0)
      (((isClosed_tsupport χ).tsupport_subset_iff.2 hc0).trans hχΩ)
  have I₁ : Integrable (fun x ↦ Δ (fun y ↦ χ y * φ y) x * v x) μ :=
    hint ((hχ.mul hφ).of_le (m := 2) (by simp)).continuous_laplacian (fun _ hx ↦
      laplacian_of_notMem_tsupport fun h ↦ hx (tsupport_mul_subset_left h)) hv.locallyIntegrableOn
  have I₂ : Integrable (fun x ↦ (⟪∇ φ x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * v x) μ :=
    hint (((hφ.gradient_right (m := 0) (by simp)).continuous.inner hcgχ).add
      (hφ.continuous.mul hχ2.continuous_laplacian))
      (fun x hx ↦ by simp [gradient_of_notMem_tsupport hx, laplacian_of_notMem_tsupport hx])
      hv.locallyIntegrableOn
  have I₃ : Integrable (fun x ↦ φ x * Δ χ x * v x) μ := hint (hφ.continuous.mul
    hχ2.continuous_laplacian) (fun x hx ↦ by simp [laplacian_of_notMem_tsupport hx])
    hv.locallyIntegrableOn
  have I₄ : Integrable (fun x ↦ χ x * φ x * f x) μ := hint (hχ.continuous.mul hφ.continuous)
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) hf
  have I₅ : Integrable (fun x ↦ φ x * ⟪∇ χ x, g x⟫_ℝ) μ := by
    have h0 : ∀ x ∉ tsupport χ, φ x • ∇ χ x = 0 := fun x hx ↦ by
      simp [gradient_of_notMem_tsupport hx]
    simpa only [real_inner_smul_left] using
      hv.locallyIntegrableOn_gradient.integrable_inner_left_of_hasCompactSupport (𝕜 := ℝ)
        (g := fun x ↦ φ x • ∇ χ x) (hφ.continuous.smul hcgχ).continuousOn (.intro hχc h0)
        (((isClosed_tsupport χ).tsupport_subset_iff.2 h0).trans hχΩ)
  -- Poisson's equation against `χ φ`, then split both sides by linearity.
  have hB : ∫ x, Δ (fun y ↦ χ y * φ y) x * v x ∂μ = ∫ x, χ x * φ x * f x ∂μ := by
    simpa only [TestFunction.coe_mk, smul_eq_mul] using
      h ⟨fun x ↦ χ x * φ x, hχ.mul hφ, hχc.mul_right, tsupport_mul_subset_left.trans hχΩ⟩
  have e₁ : ∫ x, Δ φ x * (χ x * v x) ∂μ = (∫ x, Δ (fun y ↦ χ y * φ y) x * v x ∂μ) -
      2 * (∫ x, (⟪∇ φ x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * v x ∂μ) + ∫ x, φ x * Δ χ x * v x ∂μ := by
    rw [← integral_const_mul, ← integral_sub I₁ (I₂.const_mul 2),
      ← integral_add (f := fun x ↦ Δ (fun y ↦ χ y * φ y) x * v x -
        2 * ((⟪∇ φ x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * v x)) (I₁.sub (I₂.const_mul 2)) I₃]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hχ2.contDiffAt.laplacian_fun_mul (hφ.contDiffAt.of_le (by simp)),
      real_inner_comm (∇ φ x) (∇ χ x)]
    ring
  have e₂ : ∫ x, φ x * (χ x * f x + 2 * ⟪∇ χ x, g x⟫_ℝ + Δ χ x * v x) ∂μ =
      (∫ x, χ x * φ x * f x ∂μ) + 2 * (∫ x, φ x * ⟪∇ χ x, g x⟫_ℝ ∂μ) +
        ∫ x, φ x * Δ χ x * v x ∂μ := by
    rw [← integral_const_mul, ← integral_add I₄ (I₅.const_mul 2),
      ← integral_add (f := fun x ↦ χ x * φ x * f x + 2 * (φ x * ⟪∇ χ x, g x⟫_ℝ))
        (I₄.add (I₅.const_mul 2)) I₃]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [e₁, e₂, hB, hv.integral_inner_gradient_add_mul_laplacian_mul_eq hχ hχc hχΩ hφ]
  ring

end Cutoff

end TauCeti
