/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.ChangeOfVariables
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.Analysis.Distribution.Gluing
public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Integration of test functions over the fibres of a submersion

Let `Ω ⊆ E` and `Ω' ⊆ E'` be open subsets of finite-dimensional real normed spaces with additive
Haar measures `μ` and `ν`, and let `f : E → E'` be smooth on `Ω`, map `Ω` into `Ω'`, and have
surjective derivative at every point of `Ω`. A test function `φ` on `Ω`, read as a density, pushes
forward along `f` to a test function `f_♯ φ` on `Ω'`, its integral over the fibres of `f`:

`∫ y, (f_♯ φ) y • g y ∂ν = ∫ x, φ x • g (f x) ∂μ`

for every `g` continuous on `Ω'` (`TestFunction.integral_fiberIntegralCLM_smul`). In other words
`f_♯ φ` is the density with respect to `ν` of the image under `f` of the measure `φ μ`. This
property determines `f_♯ φ` (`TestFunction.eq_fiberIntegralCLM_iff`), and `f_♯` is a continuous
linear map `𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ)` (`TestFunction.fiberIntegralCLM`), supported in
`f '' supp φ` (`TestFunction.tsupport_fiberIntegralCLM_subset`). Its transpose pulls distributions
back along `f`, see `TauCeti.Analysis.Distribution.Submersion`. Applied to the real and imaginary
parts, it integrates complex test functions over the fibres, as a continuous complex-linear map
`𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω', ℂ)` (`TestFunction.complexFiberIntegralCLM`) which extends the real one
(`TestFunction.complexFiberIntegralCLM_postcompCLM_ofRealCLM`) and is determined by the same
defining identity (`TestFunction.integral_complexFiberIntegralCLM_mul`,
`TestFunction.eq_complexFiberIntegralCLM_iff`).

When `f` is a diffeomorphism and `ν = μ`, the fibres are points, and `f_♯` is the pushforward of
test densities `TestFunction.pushforwardCLM` of a change of variables. In general the fibres are
submanifolds, and the absence of critical points is what makes `f_♯ φ` smooth: at a critical value
the image measure of `φ μ` need not have a smooth density.

Since the defining identity determines `f_♯ φ`, fibre integration only depends on `f` on `Ω`
(`TestFunction.fiberIntegralCLM_congr`), it is compatible with shrinking `Ω`
(`TestFunction.fiberIntegralCLM_monoCLM`), and it is functorial: `(g ∘ f)_♯ = g_♯ ∘ f_♯`
(`TestFunction.fiberIntegralCLM_comp`). It satisfies the projection formula
`f_♯ ((g ∘ f) φ) = g f_♯ φ` for `g` smooth on `Ω'`
(`TestFunction.fiberIntegralCLM_smulLeftCLMOfContDiffOn`), and it is multiplicative on products:
the fibre integral of `φ ⊗ ψ` along `k₁ × k₂` is `k₁_♯ φ ⊗ k₂_♯ ψ`
(`TestFunction.fiberIntegralCLM_prodMap_prodSMulCLM`). Along a linear map `A` it intertwines the
derivative `∂_v` with `∂_{A v}` (`TestFunction.fiberIntegralCLM_lineDerivOp`). Along a projection,
it integrates over the other factor: `fst_♯ φ (x) = ∫ φ (x, y) dy`
(`TestFunction.fiberIntegralCLM_fst_apply`, and
`TestFunction.fiberIntegralCLM_apply_eq_integral_of_measurePreserving` after an identification
with a product); along `(x, y) ↦ x - y` it is `v ↦ ∫ φ (v + y, y) dy`
(`TestFunction.fiberIntegralCLM_sub_apply`).

## Construction

For a surjective linear map `A`, choose a linear equivalence `L : E ≃ E' × ker A` whose first
component is `A` (`ContinuousLinearMap.linearCoord`, with linear section
`ContinuousLinearMap.linearSection` of `A`). Then `A_♯ ψ` is, up to the constant
`ContinuousLinearMap.linearScale` comparing `μ` with the image of the product measure
(`ContinuousLinearMap.map_linearCoord`), the partial integral `y ↦ ∫ k, ψ (L⁻¹ (y, k)) dk` over
the second factor; it is a test function by `Distribution.partialPairing`, and the defining
identity is Fubini's theorem. Near a point `a` of `Ω`, the local normal form of a submersion
(`ContDiffOn.exists_openPartialHomeomorph_eqOn_fderiv_comp`) writes `f = Df(a) ∘ Θ` for a
diffeomorphism `Θ`, so `f_♯ = Df(a)_♯ ∘ Θ_*` on tests supported near `a`. These local maps satisfy
the same defining identity, which determines a continuous function by the fundamental lemma of the
calculus of variations, so they agree on overlaps and glue to `f_♯`
(`Distribution.existsUnique_gluing`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.1 (Theorem 6.1.2).
-/

public section

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology Distributions ContDiff

namespace TestFunction

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Ω : Opens E} {Ω' : Opens E'}

/-! ### Fibre integration along a surjective linear map -/

section Linear

variable {A : E →L[ℝ] E'} (hA : Function.Surjective A)

variable (W : Opens E)

/-- The open set `L(W)` of `E' × ker A`. -/
private def linearCoordImage : Opens (E' × (A : E →ₗ[ℝ] E').ker) :=
  ⟨(A.linearCoord hA).symm ⁻¹' W, W.isOpen.preimage (A.linearCoord hA).symm.continuous⟩

private theorem mapsTo_linearCoord : MapsTo (A.linearCoord hA) W (linearCoordImage hA W) :=
  fun x hx ↦ by simpa [linearCoordImage] using hx

variable {W} (hW : MapsTo A W Ω')
include hW in
private theorem linearCoordImage_subset :
    (linearCoordImage hA W : Set (E' × (A : E →ₗ[ℝ] E').ker)) ⊆
      (Ω' : Set E') ×ˢ ((⊤ : Opens (A : E →ₗ[ℝ] E').ker) : Set (A : E →ₗ[ℝ] E').ker) := by
  intro p hp
  refine ⟨?_, trivial⟩
  have h := hW (by simpa [linearCoordImage] using hp)
  rwa [← A.linearCoord_apply_fst hA, ContinuousLinearEquiv.apply_symm_apply] at h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure E') [ν.IsAddHaarMeasure]

/-- Fibre integration along a surjective linear map `A`: `y ↦ c ∫ k, ψ (L⁻¹ (y, k)) dk`. -/
private def linearFiberIntegral : 𝓓(W, ℝ) →L[ℝ] 𝓓(Ω', ℝ) :=
  (A.linearScale hA μ ν : ℝ) •
    (Distribution.ofFun ⊤ (fun _ ↦ (1 : ℝ)) Measure.addHaar ⊤).partialPairing
      (linearCoordImage_subset hA hW) ∘L
    (A.linearCoord hA).transportTestFunction ℝ (mapsTo_linearCoord hA W)

private theorem linearFiberIntegral_apply (ψ : 𝓓(W, ℝ)) (y : E') :
    linearFiberIntegral hA hW μ ν ψ y =
      (A.linearScale hA μ ν : ℝ) * ∫ k, ψ ((A.linearCoord hA).symm (y, k)) ∂Measure.addHaar := by
  simp only [linearFiberIntegral, ContinuousLinearMap.comp_apply, smul_apply,
    Distribution.partialPairing_apply, smul_eq_mul]
  rw [Distribution.ofFun_apply (locallyIntegrableOn_const _)]
  simp

/-- The defining identity of fibre integration along a surjective linear map. -/
private theorem integral_linearFiberIntegral_smul (ψ : 𝓓(W, ℝ)) {g : E' → G}
    (hg : ContinuousOn g Ω') :
    ∫ y, linearFiberIntegral hA hW μ ν ψ y • g y ∂ν = ∫ x, ψ x • g (A x) ∂μ := by
  set L := A.linearCoord hA
  set ψ' := L.transportTestFunction ℝ (mapsTo_linearCoord hA W) ψ
  have hψ' (p : E' × (A : E →ₗ[ℝ] E').ker) : ψ' p = ψ (L.symm p) :=
    ContinuousLinearEquiv.transportTestFunction_apply ..
  -- The integrand on the product is continuous on `Ω' × ker A`, which contains the support of
  -- `ψ'`, so it is integrable.
  have hint : Integrable (fun p : E' × (A : E →ₗ[ℝ] E').ker ↦ ψ' p • g p.1)
      (ν.prod Measure.addHaar) := by
    have hK := ψ'.hasCompactSupport.isCompact
    have hc : ContinuousOn (fun p : E' × (A : E →ₗ[ℝ] E').ker ↦ ψ' p • g p.1) (tsupport ψ') :=
      ψ'.continuous.continuousOn.smul (hg.comp continuous_fst.continuousOn fun p hp ↦
        (linearCoordImage_subset hA hW (ψ'.tsupport_subset hp)).1)
    exact (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left _ _).trans (subset_tsupport _))).1
      (hc.integrableOn_compact hK)
  calc ∫ y, linearFiberIntegral hA hW μ ν ψ y • g y ∂ν
      = (A.linearScale hA μ ν : ℝ) • ∫ y, (∫ k, ψ' (y, k) ∂Measure.addHaar) • g y ∂ν := by
        simp_rw [linearFiberIntegral_apply, mul_smul, integral_smul, hψ', L]
    _ = (A.linearScale hA μ ν : ℝ) • ∫ p, ψ' p • g p.1 ∂(ν.prod Measure.addHaar) := by
        rw [integral_prod _ hint]
        simp_rw [integral_smul_const]
    _ = ∫ p, ψ' p • g p.1 ∂(μ.map L) := by
        rw [A.map_linearCoord hA μ ν, integral_smul_nnreal_measure, NNReal.smul_def]
    _ = ∫ x, ψ x • g (A x) ∂μ := by
        rw [← L.coe_toHomeomorph, ← Homeomorph.toMeasurableEquiv_coe, integral_map_equiv]
        simp [hψ', L]

end Linear

/-! ### Fibre integration along a submersion -/

section Chart

variable {f : E → E'} (hf : ContDiffOn ℝ ∞ f Ω) (hfΩ : MapsTo f Ω Ω')
  (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ f x))

include hf hsurj in
/-- A submersion is, near each point `a` of `Ω`, its derivative at `a` after a change of
variables. -/
private theorem exists_chart (a : Ω) :
    ∃ Θ : OpenPartialHomeomorph E E, (a : E) ∈ Θ.source ∧ Θ.source ⊆ Ω ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target ∧
      EqOn f (fderiv ℝ f a ∘ Θ) Θ.source :=
  hf.exists_openPartialHomeomorph_eqOn_fderiv_comp Ω.isOpen a.property (by simp)
    (LinearMap.range_eq_top.2 (hsurj a a.property)) (.of_finiteDimensional _)

/-- The chart at `a` of `exists_chart`. -/
private def chart (a : Ω) : OpenPartialHomeomorph E E :=
  (exists_chart hf hsurj a).choose

private theorem mem_chart_source (a : Ω) : (a : E) ∈ (chart hf hsurj a).source :=
  (exists_chart hf hsurj a).choose_spec.1

private theorem chart_source_subset (a : Ω) : (chart hf hsurj a).source ⊆ Ω :=
  (exists_chart hf hsurj a).choose_spec.2.1

private theorem contDiffOn_chart (a : Ω) :
    ContDiffOn ℝ ∞ (chart hf hsurj a) (chart hf hsurj a).source :=
  (exists_chart hf hsurj a).choose_spec.2.2.1

private theorem contDiffOn_chart_symm (a : Ω) :
    ContDiffOn ℝ ∞ (chart hf hsurj a).symm (chart hf hsurj a).target :=
  (exists_chart hf hsurj a).choose_spec.2.2.2.1

private theorem eqOn_chart (a : Ω) :
    EqOn f (fderiv ℝ f a ∘ chart hf hsurj a) (chart hf hsurj a).source :=
  (exists_chart hf hsurj a).choose_spec.2.2.2.2

/-- The source of the chart at `a`, as an open set. -/
private def chartSource (a : Ω) : Opens E :=
  ⟨(chart hf hsurj a).source, (chart hf hsurj a).open_source⟩

/-- The open set `Df(a)⁻¹(Ω')`, into which the chart at `a` maps its source. -/
private def chartTarget (a : Ω) : Opens E :=
  ⟨fderiv ℝ f a ⁻¹' Ω', Ω'.isOpen.preimage (fderiv ℝ f a).continuous⟩

include hfΩ in
private theorem mapsTo_chart (a : Ω) :
    MapsTo (chart hf hsurj a) (chartSource hf hsurj a) (chartTarget (f := f) (Ω' := Ω') a) := by
  intro x hx
  have h := eqOn_chart hf hsurj a hx
  simp only [Function.comp_apply] at h
  rw [chartTarget, Opens.coe_mk, mem_preimage, ← h]
  exact hfΩ (chart_source_subset hf hsurj a hx)

private theorem iSup_chartSource : ⨆ a, chartSource hf hsurj a = Ω := by
  refine le_antisymm (iSup_le fun a _ hx ↦ chart_source_subset hf hsurj a hx) fun x hx ↦ ?_
  exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, mem_chart_source hf hsurj ⟨x, hx⟩⟩

end Chart

section Submersion

section Determination

variable [MeasurableSpace E'] [OpensMeasurableSpace E'] (ν : Measure E')
  [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

omit [FiniteDimensional ℝ E'] in
/-- `TestFunction.ext_of_forall_integral_smul_eq` for real-valued tests, with the integrands in
the order `ψ y • g y` of the defining identity of fibre integration. -/
private theorem ext_of_forall_integral_smul_contDiff_eq {ψ₁ ψ₂ : 𝓓(Ω', ℝ)}
    (h : ∀ g : E' → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω' →
      ∫ y, ψ₁ y • g y ∂ν = ∫ y, ψ₂ y • g y ∂ν) :
    ψ₁ = ψ₂ :=
  ext_of_forall_integral_smul_eq (μ := ν) fun g hg hgc hgΩ ↦ by
    simpa only [smul_eq_mul, mul_comm (g _)] using h g hg hgc hgΩ

/-- `IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero` for real-valued functions, with the
integrands in the order `d y • g y` of the defining identity of fibre integration. -/
private theorem eqOn_zero_of_integral_smul_contDiff_eq_zero {U : Set E'} (hU : IsOpen U)
    {d : E' → ℝ} (hd : ContinuousOn d U)
    (h : ∀ g : E' → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ y, d y • g y ∂ν = 0) :
    EqOn d 0 U :=
  hU.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := ν) hd fun g hg hgc hgU ↦ by
    simpa only [smul_eq_mul, mul_comm (g _)] using h g hg hgc hgU

end Determination

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure E') [ν.IsAddHaarMeasure]

variable {f : E → E'} (hf : ContDiffOn ℝ ∞ f Ω) (hfΩ : MapsTo f Ω Ω')
  (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ f x))

/-- Fibre integration of tests supported in the source of the chart at `a`: the pushforward along
the chart followed by fibre integration along `Df(a)`. -/
private def localFiberIntegral (a : Ω) : 𝓓(chartSource hf hsurj a, ℝ) →L[ℝ] 𝓓(Ω', ℝ) :=
  linearFiberIntegral (hsurj a a.property) (W := chartTarget (f := f) (Ω' := Ω') a) (fun _ hx ↦ hx)
      μ ν ∘L
    pushforwardCLM (chart hf hsurj a) (contDiffOn_chart hf hsurj a)
      (contDiffOn_chart_symm hf hsurj a) subset_rfl (mapsTo_chart hf hfΩ hsurj a)

/-- The defining identity of the local fibre integrals. -/
private theorem integral_localFiberIntegral_smul {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (a : Ω) (φ : 𝓓(chartSource hf hsurj a, ℝ))
    {g : E' → G} (hg : ContinuousOn g Ω') :
    ∫ y, localFiberIntegral μ ν hf hfΩ hsurj a φ y • g y ∂ν = ∫ x, φ x • g (f x) ∂μ := by
  set Θ := chart hf hsurj a
  set A := fderiv ℝ f a
  calc ∫ y, localFiberIntegral μ ν hf hfΩ hsurj a φ y • g y ∂ν
      = ∫ z, pushforwardCLM Θ (contDiffOn_chart hf hsurj a) (contDiffOn_chart_symm hf hsurj a)
          subset_rfl (mapsTo_chart hf hfΩ hsurj a) φ z • g (A z) ∂μ :=
        integral_linearFiberIntegral_smul (hsurj a a.property) (fun _ hx ↦ hx) μ ν _ hg
    _ = ∫ x, φ x • g (A (Θ x)) ∂μ := integral_pushforwardCLM_smul μ φ (fun z ↦ g (A z))
    _ = ∫ x, φ x • g (f x) ∂μ := integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ (chart hf hsurj a).source
  · simp only [eqOn_chart hf hsurj a hx, Function.comp_apply, A, Θ]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]

/-- The local fibre integrals agree on tests supported in the overlap of two chart sources. -/
private theorem localFiberIntegral_monoCLM (a b : Ω)
    (φ : 𝓓(chartSource hf hsurj a ⊓ chartSource hf hsurj b, ℝ)) :
    localFiberIntegral μ ν hf hfΩ hsurj a (monoCLM ℝ φ) =
      localFiberIntegral μ ν hf hfΩ hsurj b (monoCLM ℝ φ) :=
  ext_of_forall_integral_smul_contDiff_eq ν fun g hg _ _ ↦ by
    rw [integral_localFiberIntegral_smul μ ν hf hfΩ hsurj a _ hg.continuous.continuousOn,
      integral_localFiberIntegral_smul μ ν hf hfΩ hsurj b _ hg.continuous.continuousOn]
    simp

private theorem existsUnique_fiberIntegral :
    ∃! S : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ),
      ∀ a, S ∘L monoCLM ℝ = localFiberIntegral μ ν hf hfΩ hsurj a :=
  Distribution.existsUnique_gluing (iSup_chartSource hf hsurj)
    (localFiberIntegral_monoCLM μ ν hf hfΩ hsurj)

variable (f) in
/-- **Fibre integration along a submersion.** For `f` smooth on `Ω`, mapping `Ω` into `Ω'`, with
surjective derivative at every point of `Ω`, the continuous linear map sending a test function `φ`
on `Ω` to the test function `f_♯ φ` on `Ω'` with
`∫ y, (f_♯ φ) y • g y ∂ν = ∫ x, φ x • g (f x) ∂μ` for every `g` continuous on `Ω'`
(`TestFunction.integral_fiberIntegralCLM_smul`, `TestFunction.eq_fiberIntegralCLM_iff`): the
density with respect to `ν` of the image under `f` of the measure `φ μ`. -/
def fiberIntegralCLM : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ) :=
  (existsUnique_fiberIntegral μ ν hf hfΩ hsurj).exists.choose

private theorem fiberIntegralCLM_comp_monoCLM (a : Ω) :
    fiberIntegralCLM μ ν f hf hfΩ hsurj ∘L monoCLM ℝ = localFiberIntegral μ ν hf hfΩ hsurj a :=
  (existsUnique_fiberIntegral μ ν hf hfΩ hsurj).exists.choose_spec a

/-- **The defining identity of fibre integration**: integrating against `f_♯ φ` is integrating
against `φ` after composing with `f`. -/
theorem integral_fiberIntegralCLM_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (φ : 𝓓(Ω, ℝ)) {g : E' → G} (hg : ContinuousOn g Ω') :
    ∫ y, fiberIntegralCLM μ ν f hf hfΩ hsurj φ y • g y ∂ν = ∫ x, φ x • g (f x) ∂μ := by
  -- Both sides are continuous linear in `φ`, and they agree on tests supported in each chart.
  have hgf : ContinuousOn (fun x ↦ g (f x)) Ω := hg.comp hf.continuousOn hfΩ
  have h := Distribution.eq_of_forall_comp_monoCLM_eq (iSup_chartSource hf hsurj)
    (S := integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) ν g ∘L
      fiberIntegralCLM μ ν f hf hfΩ hsurj)
    (S' := integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ fun x ↦ g (f x))
    fun a ↦ by
      ext ψ
      rw [ContinuousLinearMap.comp_assoc, fiberIntegralCLM_comp_monoCLM]
      simp only [ContinuousLinearMap.comp_apply]
      rw [integralAgainstBilinCLM_eq_integral (hg.locallyIntegrableOn Ω'.isOpen.measurableSet),
        integralAgainstBilinCLM_eq_integral (hgf.locallyIntegrableOn Ω.isOpen.measurableSet)]
      have hle : chartSource hf hsurj a ≤ Ω := fun x hx ↦ chart_source_subset hf hsurj a hx
      simpa [hle] using integral_localFiberIntegral_smul μ ν hf hfΩ hsurj a ψ hg
  have := congrArg (fun S ↦ S φ) h
  simp only [ContinuousLinearMap.comp_apply] at this
  rwa [integralAgainstBilinCLM_eq_integral (hg.locallyIntegrableOn Ω'.isOpen.measurableSet),
    integralAgainstBilinCLM_eq_integral (hgf.locallyIntegrableOn Ω.isOpen.measurableSet)] at this

/-- **Characterization of fibre integration**: `f_♯ φ` is the only test function on `Ω'` whose
integrals against smooth functions compactly supported in `Ω'` are those of `φ` composed with
`f`. -/
theorem eq_fiberIntegralCLM_iff {φ : 𝓓(Ω, ℝ)} {ψ : 𝓓(Ω', ℝ)} :
    ψ = fiberIntegralCLM μ ν f hf hfΩ hsurj φ ↔
      ∀ g : E' → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω' →
        ∫ y, ψ y • g y ∂ν = ∫ x, φ x • g (f x) ∂μ := by
  refine ⟨?_, fun h ↦ ext_of_forall_integral_smul_contDiff_eq ν fun g hg hgc hgΩ ↦ ?_⟩
  · rintro rfl g hg - -
    exact integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj φ hg.continuous.continuousOn
  · rw [h g hg hgc hgΩ, integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj φ
      hg.continuous.continuousOn]

/-- The fibre integral of `φ` is supported in the image under `f` of the support of `φ`. -/
theorem tsupport_fiberIntegralCLM_subset (φ : 𝓓(Ω, ℝ)) :
    tsupport (fiberIntegralCLM μ ν f hf hfΩ hsurj φ) ⊆ f '' tsupport φ := by
  have hK : IsCompact (f '' tsupport φ) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hf.continuousOn.mono φ.tsupport_subset)
  refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
  by_contra hyK
  -- Off the compact set `f '' supp φ`, the fibre integral has zero integral against every test
  -- function, so it vanishes there.
  refine hy (eqOn_zero_of_integral_smul_contDiff_eq_zero ν hK.isClosed.isOpen_compl
    (fiberIntegralCLM μ ν f hf hfΩ hsurj φ).continuous.continuousOn (fun g hg _ hgK ↦ ?_) hyK)
  rw [integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj φ hg.continuous.continuousOn]
  have h0 : (fun x ↦ φ x • g (f x)) = 0 := funext fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hgK h ⟨x, hx, rfl⟩, smul_zero, Pi.zero_apply]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, Pi.zero_apply]
  rw [h0]
  exact integral_zero E ℝ

/-- Along a change of variables `e`, fibre integration with respect to one Haar measure is the
pushforward of test densities `TestFunction.pushforwardCLM`. -/
theorem fiberIntegralCLM_eq_pushforwardCLM {e : OpenPartialHomeomorph E E}
    (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source) (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    {Ω₁ Ω₂ : Opens E} (hΩ₁ : (Ω₁ : Set E) ⊆ e.source) (hΩ₁₂ : MapsTo e Ω₁ Ω₂)
    {hsurj : ∀ x ∈ Ω₁, Function.Surjective (fderiv ℝ e x)} :
    fiberIntegralCLM μ μ e (he.mono hΩ₁) hΩ₁₂ hsurj = pushforwardCLM e he he' hΩ₁ hΩ₁₂ := by
  ext φ : 1
  refine ((eq_fiberIntegralCLM_iff μ μ _ _ _).2 fun g _ _ _ ↦ ?_).symm
  exact integral_pushforwardCLM_smul μ φ g

/-- Fibre integration only depends on the values of the submersion on `Ω`. -/
theorem fiberIntegralCLM_congr {f₂ : E → E'} (h : EqOn f f₂ Ω)
    {hf₂ : ContDiffOn ℝ ∞ f₂ Ω} {hf₂Ω : MapsTo f₂ Ω Ω'}
    {hsurj₂ : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ f₂ x)} :
    fiberIntegralCLM μ ν f₂ hf₂ hf₂Ω hsurj₂ = fiberIntegralCLM μ ν f hf hfΩ hsurj := by
  ext φ : 1
  refine (eq_fiberIntegralCLM_iff μ ν _ _ _).2 fun g hg _ _ ↦ ?_
  rw [integral_fiberIntegralCLM_smul μ ν hf₂ hf₂Ω hsurj₂ φ hg.continuous.continuousOn]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp only [h hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]

/-- **Restriction of fibre integration**: on tests supported in an open set `U ≤ Ω`, fibre
integration along `f` on `U` is fibre integration along `f` on `Ω`. -/
@[simp]
theorem fiberIntegralCLM_monoCLM {U : Opens E} (hU : U ≤ Ω) (φ : 𝓓(U, ℝ)) :
    fiberIntegralCLM μ ν f hf hfΩ hsurj (monoCLM ℝ φ) =
      fiberIntegralCLM μ ν f (hf.mono hU) (hfΩ.mono_left hU) (fun x hx ↦ hsurj x (hU hx)) φ := by
  refine ((eq_fiberIntegralCLM_iff μ ν _ _ _).2 fun g hg _ _ ↦ ?_).symm
  rw [integral_fiberIntegralCLM_smul μ ν _ _ _ φ hg.continuous.continuousOn]
  simp [monoCLM_apply, hU]

/-- **Fibre integration is functorial**: integrating over the fibres of `f` and then over those of
`g` is integrating over the fibres of `g ∘ f`. -/
theorem fiberIntegralCLM_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] (ρ : Measure E'')
    [ρ.IsAddHaarMeasure] {Ω'' : Opens E''} {g : E' → E''} (hg : ContDiffOn ℝ ∞ g Ω')
    (hgΩ : MapsTo g Ω' Ω'') (hgsurj : ∀ y ∈ Ω', Function.Surjective (fderiv ℝ g y))
    {hgf : ContDiffOn ℝ ∞ (g ∘ f) Ω} {hgfΩ : MapsTo (g ∘ f) Ω Ω''}
    {hgfsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ (g ∘ f) x)} :
    fiberIntegralCLM μ ρ (g ∘ f) hgf hgfΩ hgfsurj =
      (fiberIntegralCLM ν ρ g hg hgΩ hgsurj).comp (fiberIntegralCLM μ ν f hf hfΩ hsurj) := by
  ext φ : 1
  refine ((eq_fiberIntegralCLM_iff μ ρ _ _ _).2 fun u hu _ _ ↦ ?_).symm
  rw [ContinuousLinearMap.comp_apply,
    integral_fiberIntegralCLM_smul ν ρ hg hgΩ hgsurj _ hu.continuous.continuousOn]
  exact integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj φ
    (hu.continuous.comp_continuousOn hg.continuousOn)

/-- **The projection formula**: integrating `(g ∘ f) φ` over the fibres of `f` is multiplying the
fibre integral of `φ` by `g`, for `g` smooth on `Ω'`. -/
theorem fiberIntegralCLM_smulLeftCLMOfContDiffOn {g : E' → ℝ} (hg : ContDiffOn ℝ ∞ g Ω')
    (φ : 𝓓(Ω, ℝ)) :
    fiberIntegralCLM μ ν f hf hfΩ hsurj (smulLeftCLMOfContDiffOn (hg.comp hf hfΩ) φ) =
      smulLeftCLMOfContDiffOn hg (fiberIntegralCLM μ ν f hf hfΩ hsurj φ) := by
  refine ((eq_fiberIntegralCLM_iff μ ν _ _ _).2 fun u hu _ _ ↦ ?_).symm
  have h := integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj φ
    (hg.continuousOn.mul hu.continuous.continuousOn)
  simp only [smulLeftCLMOfContDiffOn_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply] at h ⊢
  convert h using 3 <;> ring

section LineDeriv

open LineDeriv

variable {A : E →L[ℝ] E'} (hA : ContDiffOn ℝ ∞ A Ω) (hAΩ : MapsTo A Ω Ω')
  (hAsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ A x))

/-- **Fibre integration along a linear map commutes with derivatives**: the fibre integral along `A`
of the derivative of `φ` in the direction `v` is the derivative in the direction `A v` of the fibre
integral of `φ`. -/
theorem fiberIntegralCLM_lineDerivOp (φ : 𝓓(Ω, ℝ)) (v : E) :
    fiberIntegralCLM μ ν A hA hAΩ hAsurj (∂_{v} φ) =
      ∂_{A v} (fiberIntegralCLM μ ν A hA hAΩ hAsurj φ) := by
  -- Integrate by parts against a smooth function `g` on `E'` and against `g ∘ A` on `E`.
  refine ((eq_fiberIntegralCLM_iff μ ν hA hAΩ hAsurj).2 fun g hg _ _ ↦ ?_).symm
  have hgA : ContDiff ℝ ∞ fun x ↦ g (A x) := hg.comp A.contDiff
  have hg' : Continuous fun y ↦ fderiv ℝ g y (A v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hibp' := (((hg.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv (Ω := Ω')
    (μ := ν)).hasWeakLineDerivOn (A v)).integral_lineDeriv_smul_eq_neg_integral_smul
      (fiberIntegralCLM μ ν A hA hAΩ hAsurj φ)
  have hibp := (((hgA.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv (Ω := Ω)
    (μ := μ)).hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [lineDerivOp_apply]
  rw [hibp', hibp, integral_fiberIntegralCLM_smul μ ν hA hAΩ hAsurj φ hg'.continuousOn]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h : HasFDerivAt (fun x ↦ g (A x)) ((fderiv ℝ g (A x)).comp A) x :=
    ((hg.differentiable (by simp)) (A x)).hasFDerivAt.comp x A.hasFDerivAt
  simp [h.fderiv]

/-- Fibre integration along a linear map `A` commutes with iterated derivatives: directions `m i` on
the source become directions `A (m i)` on the target. -/
theorem fiberIntegralCLM_iteratedLineDerivOp (φ : 𝓓(Ω, ℝ)) {j : ℕ} (m : Fin j → E) :
    fiberIntegralCLM μ ν A hA hAΩ hAsurj (∂^{m} φ) =
      ∂^{fun i ↦ A (m i)} (fiberIntegralCLM μ ν A hA hAΩ hAsurj φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left,
      fiberIntegralCLM_lineDerivOp, ih]
    simp only [Fin.tail_def]

end LineDeriv

/-- A real test function times a function continuous on its domain is integrable. -/
private theorem integrable_ofReal_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Opens X} (m : Measure X)
    [IsFiniteMeasureOnCompacts m] (g : 𝓓(U, ℝ)) {k : X → ℂ} (hk : ContinuousOn k U) :
    Integrable (fun x ↦ (g x : ℂ) * k x) m := by
  have hK := (tsupport_comp_subset Complex.ofReal_zero g).trans g.tsupport_subset
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left _ _).trans (subset_tsupport _))).1
    (ContinuousOn.integrableOn_compact (g.hasCompactSupport.comp_left Complex.ofReal_zero)
      ((Complex.continuous_ofReal.comp g.continuous).continuousOn.mul (hk.mono hK)))

variable (f) in
/-- **Fibre integration of complex test functions** along a submersion `f`: the fibre integral
`fiberIntegralCLM` of the real part plus `i` times that of the imaginary part. It is the density
with respect to `ν` of the image under `f` of the complex measure `φ μ`:
`∫ y, f_♯ φ y * h y ∂ν = ∫ x, φ x * h (f x) ∂μ` for every complex `h` continuous on `Ω'`
(`TestFunction.integral_complexFiberIntegralCLM_mul`). -/
def complexFiberIntegralCLM : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω', ℂ) :=
  letI T : 𝓓(Ω, ℂ) →L[ℝ] 𝓓(Ω', ℂ) :=
    postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ∘L fiberIntegralCLM μ ν f hf hfΩ hsurj ∘L
        postcompCLM (𝕜 := ℝ) Complex.reCLM +
      postcompCLM (𝕜 := ℝ) (Complex.I • Complex.ofRealCLM) ∘L
        fiberIntegralCLM μ ν f hf hfΩ hsurj ∘L postcompCLM (𝕜 := ℝ) Complex.imCLM
  { toFun := T
    map_add' := map_add T
    map_smul' c φ := by
      ext y
      apply Complex.ext <;> simp [T, postcompCLM_reCLM_smul, postcompCLM_imCLM_smul] <;> ring
    cont := T.continuous }

/-- The complex fibre integral is the fibre integral of the real part plus `i` times that of the
imaginary part. -/
theorem complexFiberIntegralCLM_apply (φ : 𝓓(Ω, ℂ)) (y : E') :
    complexFiberIntegralCLM μ ν f hf hfΩ hsurj φ y =
      (fiberIntegralCLM μ ν f hf hfΩ hsurj (postcompCLM (𝕜 := ℝ) Complex.reCLM φ) y : ℂ) +
        Complex.I * (fiberIntegralCLM μ ν f hf hfΩ hsurj (postcompCLM (𝕜 := ℝ) Complex.imCLM φ) y :
          ℂ) := by
  simp [complexFiberIntegralCLM]

/-- On real test functions, the complex fibre integral is the fibre integral
`fiberIntegralCLM`. -/
@[simp]
theorem complexFiberIntegralCLM_postcompCLM_ofRealCLM (φ : 𝓓(Ω, ℝ)) :
    complexFiberIntegralCLM μ ν f hf hfΩ hsurj (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) =
      postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (fiberIntegralCLM μ ν f hf hfΩ hsurj φ) := by
  ext y
  simp [complexFiberIntegralCLM_apply]

/-- **The defining identity of complex fibre integration**: integrating against `f_♯ φ` is
integrating against `φ` after composing with `f`. -/
theorem integral_complexFiberIntegralCLM_mul (φ : 𝓓(Ω, ℂ)) {h : E' → ℂ} (hh : ContinuousOn h Ω') :
    ∫ y, complexFiberIntegralCLM μ ν f hf hfΩ hsurj φ y * h y ∂ν = ∫ x, φ x * h (f x) ∂μ := by
  set φr : 𝓓(Ω, ℝ) := postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  set φi : 𝓓(Ω, ℝ) := postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  set ψr : 𝓓(Ω', ℝ) := fiberIntegralCLM μ ν f hf hfΩ hsurj φr
  set ψi : 𝓓(Ω', ℝ) := fiberIntegralCLM μ ν f hf hfΩ hsurj φi
  -- A real test function times `h` (on `Ω'`), or times `h ∘ f` (on `Ω`), is integrable.
  have hint' (g : 𝓓(Ω', ℝ)) := integrable_ofReal_mul ν g hh
  have hint (g : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ (g x : ℂ) * h (f x)) μ :=
    integrable_ofReal_mul μ g (hh.comp hf.continuousOn hfΩ)
  -- The defining identity of fibre integration, for the real and imaginary parts.
  have hpart (g : 𝓓(Ω, ℝ)) : ∫ y, (fiberIntegralCLM μ ν f hf hfΩ hsurj g y : ℂ) * h y ∂ν =
      ∫ x, (g x : ℂ) * h (f x) ∂μ := by
    simpa only [Complex.real_smul] using integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj g hh
  have hφ (x : E) : φ x * h (f x) =
      (φr x : ℂ) * h (f x) + Complex.I * ((φi x : ℂ) * h (f x)) := by
    have hx : (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φr +
        Complex.I • postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φi) x = φ x :=
      congrArg (· x) (postcompCLM_re_add_I_smul_im φ)
    simp only [add_apply, smul_apply, postcompCLM_apply, Function.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul] at hx
    rw [← hx]
    ring
  have hψh (y : E') : complexFiberIntegralCLM μ ν f hf hfΩ hsurj φ y * h y =
      (ψr y : ℂ) * h y + Complex.I * ((ψi y : ℂ) * h y) := by
    rw [complexFiberIntegralCLM_apply]
    ring
  simp_rw [hψh, hφ]
  rw [integral_add (hint' ψr) ((hint' ψi).const_mul _), integral_const_mul, hpart, hpart,
    integral_add (hint φr) ((hint φi).const_mul _), integral_const_mul]

/-- **Characterization of complex fibre integration**: `f_♯ φ` is the only complex test function on
`Ω'` whose integrals against real smooth functions compactly supported in `Ω'` are those of `φ`
composed with `f`. -/
theorem eq_complexFiberIntegralCLM_iff {φ : 𝓓(Ω, ℂ)} {ψ : 𝓓(Ω', ℂ)} :
    ψ = complexFiberIntegralCLM μ ν f hf hfΩ hsurj φ ↔
      ∀ g : E' → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω' →
        ∫ y, ψ y * (g y : ℂ) ∂ν = ∫ x, φ x * (g (f x) : ℂ) ∂μ := by
  have key (g : E' → ℝ) (hg : ContDiff ℝ ∞ g) :=
    integral_complexFiberIntegralCLM_mul μ ν hf hfΩ hsurj φ (h := fun y ↦ (g y : ℂ))
      (Complex.continuous_ofReal.comp hg.continuous).continuousOn
  refine ⟨?_, fun h ↦ ext_of_forall_integral_smul_eq (μ := ν) fun g hg hgc hgΩ ↦ ?_⟩
  · rintro rfl g hg - -
    exact key g hg
  · simpa only [Complex.real_smul, mul_comm (g _ : ℂ)] using
      (h g hg hgc hgΩ).trans (key g hg).symm

/-- The complex fibre integral of `φ` is supported in the image under `f` of the support of `φ`. -/
theorem tsupport_complexFiberIntegralCLM_subset (φ : 𝓓(Ω, ℂ)) :
    tsupport (complexFiberIntegralCLM μ ν f hf hfΩ hsurj φ) ⊆ f '' tsupport φ := by
  -- Off `f '' supp φ`, the fibre integrals of the real and imaginary parts both vanish.
  have hsub (g : 𝓓(Ω, ℝ)) (hg : ∀ x, φ x = 0 → g x = 0) :
      tsupport (fiberIntegralCLM μ ν f hf hfΩ hsurj g) ⊆ f '' tsupport φ :=
    (tsupport_fiberIntegralCLM_subset μ ν hf hfΩ hsurj g).trans (image_mono (closure_mono
      fun x hx h0 ↦ hx (hg x h0)))
  have hr := hsub (postcompCLM (𝕜 := ℝ) Complex.reCLM φ) fun x h0 ↦ by simp [h0]
  have hi := hsub (postcompCLM (𝕜 := ℝ) Complex.imCLM φ) fun x h0 ↦ by simp [h0]
  refine closure_minimal (fun y hy ↦ ?_) (φ.hasCompactSupport.isCompact.image_of_continuousOn
    (hf.continuousOn.mono φ.tsupport_subset)).isClosed
  by_contra hyK
  refine hy ?_
  rw [complexFiberIntegralCLM_apply, image_eq_zero_of_notMem_tsupport fun h ↦ hyK (hr h),
    image_eq_zero_of_notMem_tsupport fun h ↦ hyK (hi h)]
  simp

/-- **The fibre integral of a product along `(x, z) ↦ Φ x + z`.** Let `e` identify `E` with
`X × E'`, carrying `μ` to `μX.prod ν`, and let `f` be `v ↦ Φ x + z` on `Ω` for `e v = (x, z)`. If a
test function `Θ` on `Ω` is the product `Ψ x σ z`, then its fibre integral along `f` is

`f_♯ Θ (w) = ∫ Ψ x σ (w - Φ x) dμX(x)`.

The map `Φ` need not be a submersion, so the right side is in general not the mollification of a
test function on `E'`. -/
theorem fiberIntegralCLM_apply_eq_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μX : Measure X}
    [μX.IsAddHaarMeasure] (e : E ≃ᵐ X × E') (he : MeasurePreserving e μ (μX.prod ν))
    {Ψ : X → ℝ} (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) {O : Set X} (hO : IsOpen O)
    (hΨO : tsupport Ψ ⊆ O) {Φ : X → E'} (hΦ : ContinuousOn Φ O) {σ : E' → ℝ}
    (hσ : Continuous σ) (hσc : HasCompactSupport σ) {Θ : 𝓓(Ω, ℝ)}
    (hΘ : ∀ v, Θ v = Ψ (e v).1 * σ (e v).2) (hfe : ∀ v ∈ Ω, f v = Φ (e v).1 + (e v).2)
    (w : E') :
    fiberIntegralCLM μ ν f hf hfΩ hsurj Θ w = ∫ x, Ψ x * σ (w - Φ x) ∂μX := by
  set h : E' → ℝ := fun w ↦ ∫ x, Ψ x * σ (w - Φ x) ∂μX
  -- Products of `Ψ x` with functions continuous on `O × E'` are continuous.
  have hcont {G : X × E' → ℝ} (hG : ContinuousOn G (O ×ˢ univ)) :
      Continuous fun q : X × E' ↦ Ψ q.1 * G q :=
    ContinuousOn.continuous_of_tsupport_subset ((hΨ.comp continuous_fst).continuousOn.mul hG)
      (hO.prod isOpen_univ) (tsupport_mul_subset_left.trans
        ((tsupport_comp_subset_preimage Ψ continuous_fst).trans fun q hq ↦ ⟨hΨO hq, trivial⟩))
  have hΦO : ContinuousOn (fun q : X × E' ↦ Φ q.1) (O ×ˢ univ) :=
    hΦ.comp continuousOn_fst fun q hq ↦ hq.1
  have hh : Continuous h := by
    have hset : h = fun w ↦ ∫ x in tsupport Ψ, Ψ x * σ (w - Φ x) ∂μX := by
      ext w
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]).symm
    rw [hset]
    exact continuous_parametric_integral_of_continuous (f := fun w x ↦ Ψ x * σ (w - Φ x))
      ((hcont (hσ.comp_continuousOn (continuousOn_snd.sub hΦO))).comp continuous_swap)
      hΨc.isCompact
  set φ := fiberIntegralCLM μ ν f hf hfΩ hsurj Θ
  suffices hφ : (φ : E' → ℝ) = h from congrFun hφ w
  refine (Continuous.ae_eq_iff_eq ν φ.continuous hh).1 ?_
  refine ae_eq_of_integral_contDiff_smul_eq φ.continuous.locallyIntegrable hh.locallyIntegrable
    fun g hg hgc ↦ ?_
  -- Integrability of the continuous compactly supported integrands below: the products of
  -- `Ψ q.1` with functions continuous on `O × E'` vanishing for `q.2` off a compact set `K`.
  have hint {G : X × E' → ℝ} (hG : ContinuousOn G (O ×ˢ univ)) {K : Set E'} (hK : IsCompact K)
      (hGK : ∀ q : X × E', q.2 ∉ K → G q = 0) :
      Integrable (fun q : X × E' ↦ Ψ q.1 * G q) (μX.prod ν) := by
    refine (hcont hG).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hΨc.isCompact.prod hK) fun q hq ↦ ?_)
    rcases not_and_or.1 hq with hq | hq
    · simp [image_eq_zero_of_notMem_tsupport hq]
    · simp [hGK q hq]
  have hint₁ : Integrable (fun q : X × E' ↦ Ψ q.1 * (σ q.2 * g (Φ q.1 + q.2))) (μX.prod ν) :=
    hint ((hσ.comp continuous_snd).continuousOn.mul (hg.continuous.comp_continuousOn
      (hΦO.add continuousOn_snd))) hσc.isCompact fun q hq ↦ by
        simp [image_eq_zero_of_notMem_tsupport hq]
  have hint₂ : Integrable (fun q : X × E' ↦ Ψ q.1 * (σ (q.2 - Φ q.1) * g q.2)) (μX.prod ν) :=
    hint ((hσ.comp_continuousOn (continuousOn_snd.sub hΦO)).mul
      (hg.continuous.comp continuous_snd).continuousOn) hgc.isCompact fun q hq ↦ by
        simp [image_eq_zero_of_notMem_tsupport hq]
  calc ∫ w, g w • φ w ∂ν = ∫ v, Θ v • g (f v) ∂μ := by
        rw [← integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj Θ hg.continuous.continuousOn]
        simp only [φ, smul_eq_mul, mul_comm]
    _ = ∫ q, Ψ q.1 * (σ q.2 * g (Φ q.1 + q.2)) ∂(μX.prod ν) := by
        rw [← he.integral_comp' (g := fun q : X × E' ↦ Ψ q.1 * (σ q.2 * g (Φ q.1 + q.2)))]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only
        by_cases hv : v ∈ Ω
        · simp only [smul_eq_mul, hΘ, hfe v hv]
          ring
        · have h0 : Θ v = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hv (Θ.tsupport_subset h)
          rw [h0, zero_smul, ← mul_assoc, ← hΘ, h0, zero_mul]
    _ = ∫ x, ∫ z, Ψ x * (σ z * g (Φ x + z)) ∂ν ∂μX := integral_prod _ hint₁
    _ = ∫ x, ∫ w, Ψ x * (σ (w - Φ x) * g w) ∂ν ∂μX := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_sub_right_eq_self (fun z ↦ Ψ x * (σ z * g (Φ x + z))) (Φ x)]
        simp only [add_sub_cancel]
    _ = ∫ w, ∫ x, Ψ x * (σ (w - Φ x) * g w) ∂μX ∂ν := integral_integral_swap hint₂
    _ = ∫ w, g w • h w ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        simp only [h, smul_eq_mul, ← integral_const_mul]
        congr 1
        ext x
        ring

end Submersion

end TestFunction

/-! ### Fibre integrals along products of submersions -/

section Prod

open Function MeasureTheory Set TopologicalSpace TestFunction TauCeti

variable {E₀ D₀ E D : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  [FiniteDimensional ℝ D₀] [MeasurableSpace D₀] [BorelSpace D₀] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω₀ : Opens E₀} {O₀ : Opens D₀} {Ω : Opens E} {O : Opens D}
  {V₀ : Opens (E₀ × D₀)} {V : Opens (E × D)} {k₁ : E₀ → E} {k₂ : D₀ → D}

/-- **Fibre integrals of tensor products.** Integrating `(x, y) ↦ φ x ψ y` over the fibres of
`k₁ × k₂`, with the product measures, gives `(x', y') ↦ (k₁_♯ φ) x' (k₂_♯ ψ) y'`. -/
theorem TestFunction.fiberIntegralCLM_prodMap_prodSMulCLM
    (μ₁ : Measure E₀) [μ₁.IsAddHaarMeasure] (μ₂ : Measure D₀) [μ₂.IsAddHaarMeasure]
    (ν₁ : Measure E) [ν₁.IsAddHaarMeasure] (ν₂ : Measure D) [ν₂.IsAddHaarMeasure]
    (hk₁ : ContDiffOn ℝ ∞ k₁ Ω₀) (hk₁Ω : MapsTo k₁ Ω₀ Ω)
    (hk₁s : ∀ x ∈ Ω₀, Surjective (fderiv ℝ k₁ x))
    (hk₂ : ContDiffOn ℝ ∞ k₂ O₀) (hk₂O : MapsTo k₂ O₀ O)
    (hk₂s : ∀ x ∈ O₀, Surjective (fderiv ℝ k₂ x))
    (hV₀ : (Ω₀ : Set E₀) ×ˢ (O₀ : Set D₀) ⊆ V₀) (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V)
    {hk : ContDiffOn ℝ ∞ (Prod.map k₁ k₂) V₀} {hkV : MapsTo (Prod.map k₁ k₂) V₀ V}
    {hks : ∀ p ∈ V₀, Surjective (fderiv ℝ (Prod.map k₁ k₂) p)}
    (φ : 𝓓(Ω₀, ℝ)) (ψ : 𝓓(O₀, ℝ)) :
    fiberIntegralCLM (μ₁.prod μ₂) (ν₁.prod ν₂) (Prod.map k₁ k₂) hk hkV hks
        (prodSMulCLM ψ hV₀ φ) =
      prodSMulCLM (fiberIntegralCLM μ₂ ν₂ k₂ hk₂ hk₂O hk₂s ψ) hV
        (fiberIntegralCLM μ₁ ν₁ k₁ hk₁ hk₁Ω hk₁s φ) := by
  set φ' := fiberIntegralCLM μ₁ ν₁ k₁ hk₁ hk₁Ω hk₁s φ
  set ψ' := fiberIntegralCLM μ₂ ν₂ k₂ hk₂ hk₂O hk₂s ψ
  set Θ := prodSMulCLM ψ' hV φ'
  set Θ₀ := prodSMulCLM ψ hV₀ φ
  symm
  refine (eq_fiberIntegralCLM_iff _ _ _ _ _).2 fun g hg hgc _ ↦ ?_
  -- The partial integral `h y₁ = ∫ ψ'(y₂) g(y₁, y₂) dy₂` is continuous in `y₁`.
  set h : E → ℝ := fun y₁ ↦ ∫ y₂, ψ' y₂ * g (y₁, y₂) ∂ν₂ with h_def
  have hh : Continuous h :=
    continuous_integral_of_hasCompactSupport_uncurry (f := fun y₁ y₂ ↦ ψ' y₂ * g (y₁, y₂))
      ((ψ'.continuous.comp continuous_snd).mul hg.continuous) hgc.mul_left
  -- Both sides are iterated integrals; the inner integrals are computed by fibre integration.
  have hint₁ : Integrable (fun q ↦ Θ q • g q) (ν₁.prod ν₂) :=
    (Θ.continuous.smul hg.continuous).integrable_of_hasCompactSupport
      Θ.hasCompactSupport.smul_right
  have hint₂ : Integrable (fun q ↦ Θ₀ q • g (Prod.map k₁ k₂ q)) (μ₁.prod μ₂) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun q hq ↦ ?_)
      Θ₀.hasCompactSupport.smul_right
    have hq' : q ∈ (Ω₀ : Set E₀) ×ˢ (O₀ : Set D₀) :=
      prod_mono φ.tsupport_subset ψ.tsupport_subset
        (tsupport_prodSMulCLM_subset φ (tsupport_smul_subset_left _ _ hq))
    have hKq : ContinuousAt (Prod.map k₁ k₂) q :=
      ((hk₁.continuousOn.prodMap hk₂.continuousOn) q hq').continuousAt
        ((Ω₀.isOpen.prod O₀.isOpen).mem_nhds hq')
    exact Θ₀.continuous.continuousAt.smul (hg.continuous.continuousAt.comp hKq)
  rw [integral_prod _ hint₁, integral_prod _ hint₂]
  simp only [Θ, Θ₀, prodSMulCLM_apply, smul_eq_mul, Prod.map_apply]
  have hin (x₁ : E₀) :
      ∫ x₂, ψ x₂ * φ x₁ * g (k₁ x₁, k₂ x₂) ∂μ₂ = φ x₁ * h (k₁ x₁) := by
    have := integral_fiberIntegralCLM_smul μ₂ ν₂ hk₂ hk₂O hk₂s ψ
      (g := fun y₂ ↦ g (k₁ x₁, y₂))
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    simp only [smul_eq_mul] at this
    rw [h_def]
    dsimp only
    rw [this, ← integral_const_mul]
    congr 1
    funext x₂
    ring
  have hout : ∫ y₁, φ' y₁ * h y₁ ∂ν₁ = ∫ x₁, φ x₁ * h (k₁ x₁) ∂μ₁ := by
    simpa only [smul_eq_mul] using
      integral_fiberIntegralCLM_smul μ₁ ν₁ hk₁ hk₁Ω hk₁s φ hh.continuousOn
  simp only [hin]
  rw [← hout]
  congr 1
  funext y₁
  rw [h_def]
  dsimp only
  rw [← integral_const_mul]
  congr 1
  funext y₂
  ring

end Prod

/-! ### Fibre integrals along projections -/

section Projection

open Function MeasureTheory Set TopologicalSpace TestFunction TauCeti

variable {E₁ E D : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D]
  [NormedSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- **Fibre integrals along a projection.** Let `e` identify `E₁` with `E × D`, carrying `μ₁` to
`μ.prod ν`, and let `f` be the first coordinate of `e` on `Ω₁`. Then the fibre integral of a test
function `φ` along `f` integrates `φ` over the second coordinate:

`f_♯ φ (x) = ∫ y, φ (e⁻¹ (x, y)) ∂ν`. -/
theorem TestFunction.fiberIntegralCLM_apply_eq_integral_of_measurePreserving {Ω₁ : Opens E₁}
    {Ω : Opens E} {f : E₁ → E} (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ : Measure E)
    [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure] (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hfΩ : MapsTo f Ω₁ Ω)
    (hsurj : ∀ p ∈ Ω₁, Surjective (fderiv ℝ f p)) (e : E₁ ≃ₜ E × D)
    (he : MeasurePreserving e μ₁ (μ.prod ν)) (hfe : ∀ p ∈ Ω₁, f p = (e p).1) (φ : 𝓓(Ω₁, ℝ))
    (x : E) :
    fiberIntegralCLM μ₁ μ f hf hfΩ hsurj φ x = ∫ y, φ (e.symm (x, y)) ∂ν := by
  set h : E → ℝ := fun x ↦ ∫ y, φ (e.symm (x, y)) ∂ν
  have hφe : Continuous fun q : E × D ↦ φ (e.symm q) := φ.continuous.comp e.symm.continuous
  have hφec : HasCompactSupport fun q : E × D ↦ φ (e.symm q) :=
    φ.hasCompactSupport.comp_homeomorph e.symm
  have hh : Continuous h :=
    TauCeti.continuous_integral_of_hasCompactSupport_uncurry (f := fun x y ↦ φ (e.symm (x, y))) hφe
      hφec
  set ψ := fiberIntegralCLM μ₁ μ f hf hfΩ hsurj φ
  suffices hψ : (ψ : E → ℝ) = h from congrFun hψ x
  -- Both sides are continuous, and they integrate in the same way against smooth compactly
  -- supported functions, by the defining identity of `f_♯` and Fubini's theorem.
  refine (Continuous.ae_eq_iff_eq μ ψ.continuous hh).1 ?_
  refine ae_eq_of_integral_contDiff_smul_eq ψ.continuous.locallyIntegrable hh.locallyIntegrable
    fun g hg _ ↦ ?_
  have hint : Integrable (fun q : E × D ↦ φ (e.symm q) * g q.1) (μ.prod ν) :=
    (hφe.mul (hg.continuous.comp continuous_fst)).integrable_of_hasCompactSupport
      hφec.mul_right
  calc ∫ x, g x • ψ x ∂μ = ∫ p, φ p • g (f p) ∂μ₁ := by
        rw [← integral_fiberIntegralCLM_smul μ₁ μ hf hfΩ hsurj φ hg.continuous.continuousOn]
        simp only [ψ, smul_eq_mul, mul_comm]
    _ = ∫ p, φ (e.symm (e p)) * g (e p).1 ∂μ₁ := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ Ω₁
        · simp [hfe p hp]
        · have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hp (φ.tsupport_subset h)
          simp [h0]
    _ = ∫ q, φ (e.symm q) * g q.1 ∂(μ.prod ν) :=
        he.integral_comp e.measurableEmbedding fun q ↦ φ (e.symm q) * g q.1
    _ = ∫ x, ∫ y, φ (e.symm (x, y)) * g x ∂ν ∂μ := integral_prod _ hint
    _ = ∫ x, g x • h x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [h, smul_eq_mul, ← integral_const_mul, mul_comm]

/-- **Fibre integrals along the first projection.** The fibre integral of a test function `φ` on
`V ⊆ E × D` along `(x, y) ↦ x`, for the product measure `μ.prod ν`, is
`x ↦ ∫ y, φ (x, y) ∂ν`. -/
@[simp]
theorem TestFunction.fiberIntegralCLM_fst_apply {V : Opens (E × D)} {Ω : Opens E}
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
    {hf : ContDiffOn ℝ ∞ Prod.fst (V : Set (E × D))} {hfΩ : MapsTo Prod.fst (V : Set (E × D)) Ω}
    {hsurj : ∀ p ∈ V, Surjective (fderiv ℝ Prod.fst p)} (φ : 𝓓(V, ℝ)) (x : E) :
    fiberIntegralCLM (μ.prod ν) μ Prod.fst hf hfΩ hsurj φ x = ∫ y, φ (x, y) ∂ν :=
  fiberIntegralCLM_apply_eq_integral_of_measurePreserving _ μ ν hf hfΩ hsurj (Homeomorph.refl _)
    (MeasurePreserving.id _) (fun _ _ ↦ rfl) φ x

/-- **Fibre integrals along the second projection.** The fibre integral of a test function `φ` on
`V ⊆ E × D` along `(x, y) ↦ y`, for the product measure `μ.prod ν`, is
`y ↦ ∫ x, φ (x, y) ∂μ`. -/
@[simp]
theorem TestFunction.fiberIntegralCLM_snd_apply {V : Opens (E × D)} {O : Opens D}
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
    {hf : ContDiffOn ℝ ∞ Prod.snd (V : Set (E × D))} {hfO : MapsTo Prod.snd (V : Set (E × D)) O}
    {hsurj : ∀ p ∈ V, Surjective (fderiv ℝ Prod.snd p)} (φ : 𝓓(V, ℝ)) (y : D) :
    fiberIntegralCLM (μ.prod ν) ν Prod.snd hf hfO hsurj φ y = ∫ x, φ (x, y) ∂μ := by
  have he : MeasurePreserving (Homeomorph.prodComm E D) (μ.prod ν) (ν.prod μ) := by
    rw [Homeomorph.coe_prodComm]
    exact Measure.measurePreserving_swap
  simpa [Homeomorph.prodComm_symm, Homeomorph.coe_prodComm] using
    fiberIntegralCLM_apply_eq_integral_of_measurePreserving _ ν μ hf hfO hsurj
      (Homeomorph.prodComm E D) he (fun _ _ ↦ by simp [Homeomorph.coe_prodComm]) φ y

/-- **Fibre integrals along `(x, y) ↦ x - y`.** The fibre integral of a test function `φ` on
`V ⊆ E × E` along `(x, y) ↦ x - y`, for the product measure `μ.prod μ`, is
`v ↦ ∫ y, φ (v + y, y) ∂μ`. -/
@[simp]
theorem TestFunction.fiberIntegralCLM_sub_apply {V : Opens (E × E)} {Ω : Opens E}
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {hf : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.1 - p.2) V}
    {hfΩ : MapsTo (fun p : E × E ↦ p.1 - p.2) V Ω}
    {hsurj : ∀ p ∈ V, Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p)} (φ : 𝓓(V, ℝ)) (v : E) :
    fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hf hfΩ hsurj φ v =
      ∫ y, φ (v + y, y) ∂μ := by
  -- The shear `(x, y) ↦ (x - y, y)` is the inverse of `(v, y) ↦ (y + v, y)`.
  set e := (ContinuousLinearMap.id ℝ E).prodSliceCoords.symm
  have he : MeasurePreserving e.toHomeomorph (μ.prod μ) (μ.prod μ) := by
    convert measurePreserving_sub_prod μ μ using 1
    ext <;> simp [e]
  simpa [e, add_comm] using fiberIntegralCLM_apply_eq_integral_of_measurePreserving _ μ μ hf hfΩ
    hsurj e.toHomeomorph he (fun _ _ ↦ by simp [e]) φ v

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A test function on an open subset of `E × E` is integrable along each line
`y ↦ (c + y, y)`. -/
theorem TestFunction.integrable_apply_add_self [OpensMeasurableSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {V : Opens (E × E)} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ]
    (ψ : 𝓓^{n}(V, F)) (c : E) :
    Integrable (fun y ↦ ψ (c + y, y)) μ :=
  (ψ.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
    (ψ.hasCompactSupport.comp_isClosedEmbedding
      ((show LeftInverse Prod.snd fun y : E ↦ (c + y, y) from fun _ ↦ rfl).isClosedEmbedding
        continuous_snd (by fun_prop)))

section Taylor

open LineDeriv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The terms of the Taylor polynomial of `φ` at `(y, y)`, evaluated at `(c + y, y)`, are the
values at `(y, y)` of iterated derivatives of `φ` in the direction `(c, 0)`. -/
private theorem iteratedFDeriv_apply_add_self_eq {V : Opens (E × E)} (φ : 𝓓(V, ℝ)) (c y : E)
    (j : ℕ) : iteratedFDeriv ℝ j φ (y, y) (fun _ ↦ (c + y, y) - (y, y)) =
      (∂^{fun _ : Fin j ↦ ((c, 0) : E × E)} φ) (0 + y, y) := by
  rw [iteratedLineDerivOp_apply_eq_iteratedFDeriv, zero_add]
  simp

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The Taylor polynomial of a test function `φ` on an open subset of `E × E` at the point `(y, y)`,
evaluated at `(c + y, y)`, is integrable in `y`. -/
theorem TestFunction.integrable_taylorPolynomial_apply_add_self [OpensMeasurableSpace E]
    {V : Opens (E × E)}
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] (φ : 𝓓(V, ℝ)) (k : ℕ) (c : E) :
    Integrable (fun y ↦ taylorPolynomial k φ (y, y) (c + y, y)) μ := by
  simp only [taylorPolynomial_apply, iteratedFDeriv_apply_add_self_eq]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_apply_add_self _ 0).fun_smul _

/-- **Taylor polynomials of fibre integrals along `(x, y) ↦ x - y`.** The Taylor polynomial at the
origin of the fibre integral of `φ` along `(x, y) ↦ x - y` is the integral over `y` of the Taylor
polynomials of `φ` at the points `(y, y)`. -/
theorem TestFunction.taylorPolynomial_fiberIntegralCLM_sub_zero_apply {V : Opens (E × E)}
    {Ω : Opens E} (μ : Measure E) [μ.IsAddHaarMeasure]
    {hf : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.1 - p.2) V}
    {hfΩ : MapsTo (fun p : E × E ↦ p.1 - p.2) V Ω}
    {hsurj : ∀ p ∈ V, Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p)} (φ : 𝓓(V, ℝ)) (k : ℕ)
    (v : E) :
    taylorPolynomial k (fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hf hfΩ hsurj φ)
      0 v = ∫ y, taylorPolynomial k φ (y, y) (v + y, y) ∂μ := by
  -- Fibre integration along `p ↦ p.1 - p.2` is fibre integration along the linear map `fst - snd`,
  -- which turns the derivative in the direction `(v, 0)` into the derivative in the direction `v`.
  set A := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  have hAsurj : ∀ p ∈ V, Surjective (fderiv ℝ A p) :=
    fun p _ ↦ A.surjective_fderiv_of_surjective (fun v ↦ ⟨(v, 0), by simp [A]⟩) p
  have hAΩ : MapsTo A V Ω := fun p hp ↦ by simpa [A] using hfΩ hp
  have hA := fiberIntegralCLM_congr (μ.prod μ) μ A.contDiff.contDiffOn hAΩ hAsurj
    (f₂ := fun p : E × E ↦ p.1 - p.2) (fun p _ ↦ by simp [A]) (hf₂ := hf) (hf₂Ω := hfΩ)
    (hsurj₂ := hsurj)
  have hderiv (j : ℕ) : ∂^{fun _ : Fin j ↦ v}
      (fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hf hfΩ hsurj φ) =
      fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hf hfΩ hsurj
        (∂^{fun _ : Fin j ↦ ((v, 0) : E × E)} φ) := by
    rw [hA, fiberIntegralCLM_iteratedLineDerivOp]
    simp [A]
  have hint (j : ℕ) : Integrable
      (fun y ↦ (∂^{fun _ : Fin j ↦ ((v, 0) : E × E)} φ) (0 + y, y)) μ :=
    integrable_apply_add_self _ 0
  simp only [taylorPolynomial_apply, iteratedFDeriv_apply_add_self_eq]
  rw [integral_finsetSum _ fun j _ ↦ (hint j).fun_smul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul, ← fiberIntegralCLM_sub_apply μ (hf := hf) (hfΩ := hfΩ) (hsurj := hsurj),
    ← hderiv, iteratedLineDerivOp_apply_eq_iteratedFDeriv, sub_zero]

end Taylor

end Projection
