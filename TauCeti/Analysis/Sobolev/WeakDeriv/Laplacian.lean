/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The Laplacian against test functions

For a `C²` function `u` on an open set `Ω` of a finite-dimensional real inner product space and a
test function `φ ∈ 𝓓(Ω)`, integrating by parts twice in each coordinate direction gives Green's
second identity in the boundary-free form

`∫ Δφ • u ∂μ = ∫ φ • Δu ∂μ`,

for any additive Haar measure `μ`: the classical Laplacian of a `C²` function is its distributional
Laplacian on `Ω`. In particular a function harmonic on `Ω` is *weakly harmonic*: `∫ Δφ • u = 0` for
every test function `φ` on `Ω`. This is the form in which harmonicity enters integral arguments
such as the mean-value property, where the test functions are radial.

The two integrations by parts in one direction are
`TauCeti.integral_bilinear_fderiv_fderiv_apply_eq_integral_fderiv_fderiv_apply` for scalar
multiplication, which needs `u` to be `C²` only near the support of the test function. No boundary
term appears because the test function is compactly supported in `Ω`, and no regularity of `∂Ω` is
used.

## Main declarations

* `ContDiffOn.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv`: second-order
  integration by parts in one direction, `∫ ∂ᵥ∂ᵥφ • u = ∫ φ • ∂ᵥ∂ᵥu`.
* `ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian`: Green's second identity
  against a test function, `∫ Δφ • u = ∫ φ • Δu`.
* `ContDiffOn.integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacian`: Green's first
  identity against a test field, `∫ ⟪∇w, ∇φ⟫_HS = -∫ ⟪Δw, φ⟫`, for fields with values in a real
  inner product space.
* `ContDiffOn.eqOn_laplacian_of_forall_integral_laplacian_smul_eq`: conversely, a `C²` function
  whose distributional Laplacian is a continuous function `f` satisfies `Δu = f` pointwise.
* `InnerProductSpace.HarmonicOnNhd.integral_laplacian_smul_eq_zero`: a harmonic function is
  weakly harmonic.
* `MeasureTheory.LocallyIntegrable.integral_laplacian_mul_eq_neg_integral_sum`: for a locally
  integrable `K` with a locally integrable gradient `K'` in the integration-by-parts sense,
  `∫ Δf · K = -∫ K' · ∇f`
  for `C²` functions `f` with compact support. This is the first half of the computation of the
  distributional Laplacian of a fundamental solution.
* `TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_apply_gradient`: for `u` with
  weak derivative `U` on `Ω`, `∫ Δφ • u = -∫ U (∇φ)` for every test function `φ` on `Ω`, and
  `TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_inner`, its form
  `∫ Δφ • u = -∫ ⟪∇φ, g⟫` for a scalar `u` with weak gradient `g`.
* `TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_neg_sum_integral`: the same identity in an
  orthonormal basis `b`, `∫ Δφ • u = -∑ i, ∫ ∂_{b i} φ • U (b i)`.
* `TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_integral_smul_sum`: if moreover each
  derivative `U (b i)` along an orthonormal basis `b` has a weak derivative `g i` along `b i`, then
  `∫ Δφ • u = ∫ φ • ∑ i, g i`: the distributional Laplacian of `u` is `∑ i, g i`.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory TopologicalSpace
open scoped Distributions Gradient

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {Ω : Opens E} {u : E → F}

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- **Second-order integration by parts against a test function**, in one direction `v`. For
`u` of class `C²` on the open set `Ω` in a finite-dimensional real normed space and a test
function `φ` on `Ω`,
`∫ ∂ᵥ∂ᵥφ • u = ∫ φ • ∂ᵥ∂ᵥu`. -/
theorem _root_.ContDiffOn.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv
    (hu : ContDiffOn ℝ 2 u Ω) (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y v) x v • u x ∂μ =
      ∫ x, (φ : E → ℝ) x • fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v ∂μ := by
  have hΩ : IsOpen (Ω : Set E) := Ω.isOpen
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have h := integral_bilinear_fderiv_fderiv_apply_eq_integral_fderiv_fderiv_apply (μ := μ)
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun x hx ↦ hu.contDiffAt (hΩ.mem_nhds (φ.tsupport_subset hx))) hφ φ.hasCompactSupport v v
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at h
  -- The iterated directional derivatives are second derivatives wherever `φ` does not vanish.
  have hφ₂ : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y v) x v =
      fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x v v := fun x ↦ by
    simp [(hφ.contDiffAt.hasFDerivAt_fderiv_apply le_rfl v).fderiv]
  have hu₂ : ∀ x, (φ : E → ℝ) x • fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v =
      (φ : E → ℝ) x • fderiv ℝ (fderiv ℝ u) x v v := fun x ↦ by
    by_cases hx : x ∈ (Ω : Set E)
    · simp [((hu.contDiffAt (hΩ.mem_nhds hx)).hasFDerivAt_fderiv_apply le_rfl v).fderiv]
    · simp [φ.zero_on_compl hx]
  simp only [hφ₂, hu₂, h]

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- **Green's second identity against a test function.** For `u` of class `C²` on the open set
`Ω` and a test function `φ` on `Ω`, `∫ Δφ • u ∂μ = ∫ φ • Δu ∂μ`: the classical Laplacian of a `C²`
function is its distributional Laplacian. -/
theorem _root_.ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (hu : ContDiffOn ℝ 2 u Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, (φ : E → ℝ) x • Δ u x ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · rw [integral_of_not_completeSpace hF, integral_of_not_completeSpace hF]
  have := hF
  have hΩ : IsOpen (Ω : Set E) := Ω.isOpen
  set b := stdOrthonormalBasis ℝ E
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ (φ : E → ℝ)) := φ.contDiff.fderiv_right (by simp)
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hu_loc : LocallyIntegrableOn u Ω μ := hu.continuousOn.locallyIntegrableOn hΩ.measurableSet
  -- The Laplacians as sums of iterated directional derivatives over an orthonormal basis.
  have hΔφ : ∀ x, Δ (φ : E → ℝ) x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) := fun x ↦
    laplacian_eq_sum_fderiv_fderiv_apply b (hφ1.differentiable one_ne_zero x)
  have hΔu : ∀ x ∈ (Ω : Set E), Δ u x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) := fun x hx ↦
    laplacian_eq_sum_fderiv_fderiv_apply b
      ((hu1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx))
  -- Integrability of the summands.
  have hint₁ : ∀ i,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) • u x) μ := by
    intro i
    have := integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc
      (TestFunction.lineDerivCLM ℝ (b i) φ) (b i)
    rw [TestFunction.coe_lineDerivCLM _ le_top] at this
    simpa only [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv _ le_top] using this
  have hint₂ : ∀ i,
      Integrable (fun x ↦ (φ : E → ℝ) x • fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i)) μ :=
    fun i ↦ φ.integrable_smul
      ((hu.continuousOn_fderiv_fderiv_apply hΩ (b i)).locallyIntegrableOn hΩ.measurableSet)
  calc ∫ x, Δ (φ : E → ℝ) x • u x ∂μ
      = ∑ i, ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) • u x ∂μ := by
        simp_rw [hΔφ, Finset.sum_smul]
        exact integral_finsetSum _ fun i _ ↦ hint₁ i
    _ = ∑ i, ∫ x, (φ : E → ℝ) x • fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦
          hu.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv φ (b i)
    _ = ∫ x, (φ : E → ℝ) x • Δ u x ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦ hint₂ i]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        beta_reduce
        by_cases hx : x ∈ (Ω : Set E)
        · rw [hΔu x hx, Finset.smul_sum]
        · simp [φ.zero_on_compl hx]

/-- **Green's first identity against a test field.** For `w` of class `C²` on the open set `Ω`,
with values in a real inner product space `G`, and a test field `φ` on `Ω` with values in `G`,
`∫ ⟪∇w, ∇φ⟫_HS ∂μ = -∫ ⟪Δw, φ⟫ ∂μ`, where `⟪A, B⟫_HS = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` is the Hilbert–Schmidt
inner product. -/
theorem _root_.ContDiffOn.integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacian
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {w : E → G}
    (hw : ContDiffOn ℝ 2 w Ω) (φ : 𝓓(Ω, G)) :
    ∫ x, (fderiv ℝ w x).hilbertSchmidtInner (fderiv ℝ (φ : E → G) x) ∂μ =
      -∫ x, ⟪Δ w x, φ x⟫_ℝ ∂μ := by
  have hΩ : IsOpen (Ω : Set E) := Ω.isOpen
  set b := stdOrthonormalBasis ℝ E
  have hKΩ : tsupport (φ : E → G) ⊆ Ω := φ.tsupport_subset
  have hzero : ∀ x ∉ tsupport (φ : E → G), (φ : E → G) x = 0 ∧ fderiv ℝ (φ : E → G) x = 0 :=
    fun x hx ↦ ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  -- A function continuous on `Ω` that vanishes off the support of `φ` is integrable.
  have hint {g : E → ℝ} (hg : ContinuousOn g Ω) (hg0 : ∀ x ∉ tsupport (φ : E → G), g x = 0) :
      Integrable g μ :=
    ((hg.mono hKΩ).integrableOn_compact φ.hasCompactSupport.isCompact
      ).integrable_of_forall_notMem_eq_zero hg0
  -- The first derivatives of `w` in the basis directions are `C¹` on `Ω`.
  have hw₁ : ∀ i, ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ w y (b i)) Ω := fun i ↦
    (hw.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  have hφ₁ : ∀ i, ContinuousOn (fun x ↦ fderiv ℝ (φ : E → G) x (b i)) Ω := fun i ↦
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hI₁ (i) : Integrable (fun x ↦ ⟪fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i), φ x⟫_ℝ) μ :=
    hint ((hw.continuousOn_fderiv_fderiv_apply hΩ (b i)).inner φ.continuous.continuousOn)
      fun x hx ↦ by simp [(hzero x hx).1]
  have hI₂ (i) : Integrable (fun x ↦ ⟪fderiv ℝ w x (b i), fderiv ℝ (φ : E → G) x (b i)⟫_ℝ) μ :=
    hint ((hw₁ i).continuousOn.inner (hφ₁ i)) fun x hx ↦ by simp [(hzero x hx).2]
  -- One integration by parts in each basis direction.
  have hdir (i) : ∫ x, ⟪fderiv ℝ w x (b i), fderiv ℝ (φ : E → G) x (b i)⟫_ℝ ∂μ =
      -∫ x, ⟪fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i), φ x⟫_ℝ ∂μ :=
    integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (B := innerSL ℝ) (hI₁ i) (hI₂ i)
      (hint ((hw₁ i).continuousOn.inner φ.continuous.continuousOn) fun x hx ↦ by
        simp [(hzero x hx).1])
      (fun x hx ↦ (((hw₁ i).differentiableOn one_ne_zero).differentiableAt
        (hΩ.mem_nhds (hKΩ hx))).hasFDerivAt)
      fun x _ ↦ (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  calc ∫ x, (fderiv ℝ w x).hilbertSchmidtInner (fderiv ℝ (φ : E → G) x) ∂μ
      = ∑ i, ∫ x, ⟪fderiv ℝ w x (b i), fderiv ℝ (φ : E → G) x (b i)⟫_ℝ ∂μ := by
        simp_rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b]
        exact integral_finsetSum _ fun i _ ↦ hI₂ i
    _ = -∑ i, ∫ x, ⟪fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i), φ x⟫_ℝ ∂μ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hdir i
    _ = -∫ x, ⟪Δ w x, φ x⟫_ℝ ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦ hI₁ i]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        beta_reduce
        by_cases hx : x ∈ (Ω : Set E)
        · rw [laplacian_eq_sum_fderiv_fderiv_apply b
            (((hw.fderiv_of_isOpen hΩ (by norm_num) : ContDiffOn ℝ 1 (fderiv ℝ w) Ω
              ).differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)), sum_inner]
        · simp [φ.zero_on_compl hx]

/-- **A `C²` distributional solution of `Δu = f` is a classical one.** If `u` is `C²` on the open
set `Ω`, `f` is continuous on `Ω`, and `∫ Δφ • u ∂μ = ∫ φ • f ∂μ` for every test function `φ` on
`Ω`, then `Δu = f` at every point of `Ω`. -/
theorem _root_.ContDiffOn.eqOn_laplacian_of_forall_integral_laplacian_smul_eq
    (hu : ContDiffOn ℝ 2 u Ω) {f : E → F} (hf : ContinuousOn f Ω)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, (φ : E → ℝ) x • f x ∂μ) :
    Set.EqOn (Δ u) f Ω := by
  have hΔ : ContinuousOn (Δ u) Ω := hu.continuousOn_laplacian Ω.isOpen
  have hloc : LocallyIntegrableOn (Δ u - f) Ω μ :=
    (hΔ.sub hf).locallyIntegrableOn Ω.isOpen.measurableSet
  have hzero := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero Ω.isOpen hloc
    fun g hg hgc hgs ↦ by
    set φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    have hΔi : Integrable (fun x ↦ g x • Δ u x) μ := by
      simpa [φ] using φ.integrable_smul (hΔ.locallyIntegrableOn Ω.isOpen.measurableSet)
    have hfi : Integrable (fun x ↦ g x • f x) μ := by
      simpa [φ] using φ.integrable_smul (hf.locallyIntegrableOn Ω.isOpen.measurableSet)
    have hgreen := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) φ
    rw [h φ] at hgreen
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hΔi hfi, sub_eq_zero]
    exact hgreen.symm
  have hae : Δ u =ᵐ[μ.restrict Ω] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hzero] with x hx hxΩ
    exact sub_eq_zero.1 (hx hxΩ)
  exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen hΔ hf

omit [CompleteSpace F] in
/-- **A harmonic function is weakly harmonic.** If `u` is harmonic on the open set `Ω`, then
`∫ Δφ • u ∂μ = 0` for every test function `φ` on `Ω`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.integral_laplacian_smul_eq_zero
    (hu : HarmonicOnNhd u Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = 0 := by
  rw [hu.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  by_cases hx : x ∈ (Ω : Set E)
  · rw [(hu x hx).2.eq_of_nhds, Pi.zero_apply, smul_zero]
  · simp [φ.zero_on_compl hx]

omit [CompleteSpace F] [μ.IsAddHaarMeasure] [BorelSpace E] in
/-- **Integration by parts against a kernel with an integrable gradient.** Let `K` and `K'` be
locally integrable and satisfy `∫ K ∂ᵥg = -∫ (K' · v) g` for every `C¹` function `g` with compact
support. Then for every `C²` function `f` with compact support and every orthonormal basis `b`,
`∫ Δf · K = -∫ ∑ᵢ K'(bᵢ) ∂_{bᵢ}f`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.integral_laplacian_mul_eq_neg_integral_sum
    [OpensMeasurableSpace E]
    {K : E → ℝ} {K' : E → E →L[ℝ] ℝ}
    (hK : LocallyIntegrable K μ) (hK' : LocallyIntegrable K' μ)
    (hibp : ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ v,
      ∫ x, K x * fderiv ℝ g x v ∂μ = -∫ x, K' x v * g x ∂μ)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    ∫ x, Δ f x * K x ∂μ = -∫ x, ∑ i, K' x (b i) * fderiv ℝ f x (b i) ∂μ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hgi : ∀ i, ContDiff ℝ 1 fun y ↦ fderiv ℝ f y (b i) := fun i ↦
    hf1.clm_apply contDiff_const
  have hci : ∀ i, HasCompactSupport fun y ↦ fderiv ℝ f y (b i) := fun i ↦
    (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (b i)) rfl
  -- The Laplacian as a sum of iterated directional derivatives.
  have hΔ : ∀ x, Δ f x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) := fun x ↦
    laplacian_eq_sum_fderiv_fderiv_apply b ((hf1.differentiable one_ne_zero) x)
  simp_rw [hΔ, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ ?_, integral_finsetSum _ fun i _ ↦ ?_,
    ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hibp _ (hgi i) (hci i) (b i)]
    simp_rw [mul_comm]
  · simpa [mul_comm] using (hK'.integrable_smul_left_of_hasCompactSupport (hgi i).continuous
      (hci i)).apply_continuousLinearMap (b i)
  · simpa [mul_comm] using hK.integrable_smul_right_of_hasCompactSupport
      (((hgi i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (((hci i).fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (b i)) rfl)

omit [CompleteSpace F] [μ.IsAddHaarMeasure] [BorelSpace E] in
/-- **The Laplacian identity in an orthonormal basis.** If `u` has weak derivative `U` on `Ω` and
`b` is an orthonormal basis, then for every test function `φ` on `Ω`,
`∫ Δφ • u ∂μ = -∑ i, ∫ ∂_{b i} φ • U (b i) ∂μ`. -/
theorem HasWeakFDerivOn.integral_laplacian_smul_eq_neg_sum_integral [OpensMeasurableSpace E]
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ =
      -∑ i, ∫ x, fderiv ℝ (φ : E → ℝ) x (b i) • U x (b i) ∂μ := by
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ (φ : E → ℝ)) := φ.contDiff.fderiv_right (by simp)
  have hline : ∀ y v, lineDeriv ℝ (φ : E → ℝ) y v = fderiv ℝ (φ : E → ℝ) y v := fun y v ↦
    (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  -- The Laplacian as a sum of iterated directional derivatives over an orthonormal basis.
  have hΔφ : ∀ x, Δ (φ : E → ℝ) x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) := fun x ↦
    laplacian_eq_sum_fderiv_fderiv_apply b (hφ1.differentiable one_ne_zero x)
  -- In each direction, the weak derivative identity against the test function `∂ᵢφ`.
  have hdir : ∀ i, ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) • u x ∂μ =
      -∫ x, fderiv ℝ (φ : E → ℝ) x (b i) • U x (b i) ∂μ := fun i ↦ by
    have e := (h.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul
      (TestFunction.lineDerivCLM ℝ (b i) φ)
    rw [TestFunction.coe_lineDerivCLM _ le_top] at e
    simp_rw [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv _ le_top, hline] at e
    exact e
  have hint : ∀ i,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) • u x) μ := by
    intro i
    have := integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn
      (TestFunction.lineDerivCLM ℝ (b i) φ) (b i)
    rw [TestFunction.coe_lineDerivCLM _ le_top] at this
    simpa only [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv _ le_top] using this
  simp_rw [hΔφ, Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ ↦ hint i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hdir i

omit [CompleteSpace F] [μ.IsAddHaarMeasure] [BorelSpace E] in
/-- **The Laplacian identity for a weak derivative relative to `μ`.** If `u` has weak derivative
`U` on `Ω`, then for every test function `φ` on `Ω`, `∫ Δφ • u ∂μ = -∫ U (∇φ) ∂μ`. For an additive
Haar measure, this gives the distributional Laplacian of `u` in terms of its weak derivative. -/
theorem HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_apply_gradient
    [OpensMeasurableSpace E] {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = -∫ x, U x (∇ (φ : E → ℝ) x) ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hline : ∀ y v, lineDeriv ℝ (φ : E → ℝ) y v = fderiv ℝ (φ : E → ℝ) y v := fun y v ↦
    (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hint : ∀ i, Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) • U x (b i)) μ := by
    intro i
    have := TestFunction.integrable_smul (TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓(Ω, ℝ))
      (h.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
    rw [TestFunction.coe_lineDerivCLM _ le_top] at this
    simpa only [hline] using this
  rw [h.integral_laplacian_smul_eq_neg_sum_integral b φ, ← integral_finsetSum _ fun i _ ↦ hint i]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  -- Expand `∇φ` in the basis: `U (∇φ) = ∑ i, ∂ᵢφ • U (b i)`.
  conv_rhs => rw [← b.sum_repr' (∇ (φ : E → ℝ) x)]
  simp only [map_sum, map_smul, ← toDual_gradient, toDual_apply_apply, real_inner_comm (b _)]

omit [CompleteSpace F] [μ.IsAddHaarMeasure] [BorelSpace E] in
/-- **The Laplacian from second weak derivatives.** Let `u` have weak derivative `U` on `Ω` and let
`b` be an orthonormal basis. If, for each `i`, the derivative `U (b i)` of `u` along `b i` has a
weak derivative `g i` along `b i` on `Ω`, then `∫ Δφ • u ∂μ = ∫ φ • ∑ i, g i ∂μ` for every test
function `φ` on `Ω`. For an additive Haar measure, the distributional Laplacian of `u` is
`∑ i, g i`. -/
theorem HasWeakFDerivOn.integral_laplacian_smul_eq_integral_smul_sum [OpensMeasurableSpace E]
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {g : ι → E → F}
    (hg : ∀ i, HasWeakLineDerivOn μ Ω (fun x ↦ U x (b i)) (g i) (b i)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, (φ : E → ℝ) x • ∑ i, g i x ∂μ := by
  have hline : ∀ y v, lineDeriv ℝ (φ : E → ℝ) y v = fderiv ℝ (φ : E → ℝ) y v := fun y v ↦
    (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  simp_rw [h.integral_laplacian_smul_eq_neg_sum_integral b φ, Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ ↦
    TestFunction.integrable_smul φ (hg i).locallyIntegrableOn_deriv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- In each direction, `∫ ∂ᵢφ • U (b i) = -∫ φ • g i`.
  have e := (hg i).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [hline] at e
  rw [e, neg_neg]

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
/-- **The Laplacian identity for a weak gradient relative to `μ`.** If `u` has weak gradient
`g` on `Ω`, then for every test function `φ` on `Ω`, `∫ Δφ • u ∂μ = -∫ ⟪∇φ, g⟫ ∂μ`.
For an additive Haar measure, this gives the distributional Laplacian of `u`: it vanishes
precisely when the gradient pairing vanishes for all test functions. -/
theorem HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_inner [OpensMeasurableSpace E]
    {u : E → ℝ} {g : E → E}
    (h : HasWeakFDerivOn μ Ω u fun x ↦ innerSL ℝ (g x)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = -∫ x, ⟪∇ (φ : E → ℝ) x, g x⟫_ℝ ∂μ := by
  simp only [h.integral_laplacian_smul_eq_neg_integral_apply_gradient φ, innerSL_apply_apply,
    real_inner_comm (g _)]

end TauCeti
