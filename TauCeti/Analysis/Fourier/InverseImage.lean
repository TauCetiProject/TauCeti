/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.Fourier.ZeroAtInfty
import TauCeti.MeasureTheory.Function.Lp.Operator.BoundedContinuousMultiplication

/-!
# The inverse Fourier image of `L¹` as a Banach space

Let `V` be a finite-dimensional real inner product space and `E` a complex Banach space. The
functions `𝓕⁻ v : V → E` with `v` integrable form a space `𝓕⁻(L¹(V; E))` of continuous functions
vanishing at infinity. The inverse Fourier transform is injective on `L¹`, so such a function `f`
has a unique *datum* `v ∈ L¹(V; E)` with `f = 𝓕⁻ v`, and `‖f‖ = ‖v‖₁` defines a norm. This file
constructs the resulting Banach space `TauCeti.FourierInvL1 V E`.

This norm dominates the supremum norm. Convolution with an integrable function is bounded in it,
since it multiplies the datum by a bounded function. It is also one of the two norms in which
functions in `Lᵖ ∩ 𝓕⁻¹(L¹)` are approximated by test functions
(`TauCeti.Analysis.Fourier.TestFunctionDensity`).

## Main declarations

* `TauCeti.FourierInvL1`: the space, with its `NormedSpace ℂ` and `CompleteSpace` instances. Its
  elements are functions `V → E` through a `FunLike` instance, and they are continuous and vanish at
  infinity (`ZeroAtInftyContinuousMapClass`).
* `TauCeti.FourierInvL1.datum`: the linear equivalence onto `L¹(V; E)` that induces the norm, and
  `TauCeti.FourierInvL1.datumₗᵢ`, the same map as a linear isometry equivalence. An element is the
  inverse Fourier transform of its datum (`TauCeti.FourierInvL1.fourierInv_datum`).
* `TauCeti.FourierInvL1.fourier_ae_eq_datum`: the datum of an integrable element is its Fourier
  integral.
* `TauCeti.FourierInvL1.exists_coe_eq_iff`: the elements are the functions `𝓕⁻ v` with `v`
  integrable. By `MeasureTheory.Integrable.exists_fourierInvL1_coe_eq_iff`, an integrable function
  belongs to the space exactly when it is continuous and has an integrable Fourier transform.
* `ContinuousLinearMap.convolutionFourierInvL1`: convolution with `L¹` functions through a bounded
  bilinear map `B : F → E → G`, as a continuous bilinear map. The datum of `u ⋆[B] f` is
  `ξ ↦ 𝓕 (B ∘ u) ξ (datum f ξ)`, which is `ξ ↦ B (𝓕 u ξ) (datum f ξ)` when `F` is complete.
* `TauCeti.FourierInvL1.dense_contDiff_hasCompactSupport`,
  `TauCeti.FourierInvL1.dense_fourierInv_contDiff_hasCompactSupport`: smooth compactly supported
  functions, and functions with a smooth compactly supported datum, are dense.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Section 2.4.
-/

public section

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal FourierTransform SchwartzMap
  Topology ZeroAtInfty

namespace TauCeti

variable {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

variable (V E) in
/-- **The inverse Fourier image of `L¹(V; E)`**: the functions `𝓕⁻ v : V → E` with `v` integrable
(`TauCeti.FourierInvL1.exists_coe_eq_iff`). For complete `E` it is a Banach space in the norm
`‖𝓕⁻ v‖ = ‖v‖₁`; see `TauCeti.FourierInvL1.datum`. -/
def FourierInvL1 : Type _ := LinearMap.range (Real.Lp.fourierTransformInvCLM V E).toLinearMap

namespace FourierInvL1

instance : AddCommGroup (FourierInvL1 V E) :=
  inferInstanceAs (AddCommGroup (LinearMap.range (Real.Lp.fourierTransformInvCLM V E).toLinearMap))

instance : Module ℂ (FourierInvL1 V E) :=
  inferInstanceAs (Module ℂ (LinearMap.range (Real.Lp.fourierTransformInvCLM V E).toLinearMap))

/-- The bounded continuous function underlying an element of `𝓕⁻(L¹(V; E))`, as a linear map. -/
def toBCF : FourierInvL1 V E →ₗ[ℂ] V →ᵇ E :=
  (LinearMap.range (Real.Lp.fourierTransformInvCLM V E).toLinearMap).subtype

/-- An element is determined by its underlying bounded continuous function. -/
theorem toBCF_injective : Function.Injective (toBCF : FourierInvL1 V E →ₗ[ℂ] V →ᵇ E) :=
  Subtype.val_injective

instance : FunLike (FourierInvL1 V E) V E where
  coe f := toBCF f
  coe_injective := DFunLike.coe_injective.comp toBCF_injective

@[simp]
theorem coe_toBCF (f : FourierInvL1 V E) : ⇑(toBCF f) = f := (rfl)

@[ext]
theorem ext {f g : FourierInvL1 V E} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

instance : IsZeroApply (FourierInvL1 V E) where
  zero_apply x := DFunLike.congr_fun (map_zero toBCF) x

instance : IsAddApply (FourierInvL1 V E) where
  add_apply f g x := DFunLike.congr_fun (map_add toBCF f g) x

instance : IsNegApply (FourierInvL1 V E) where
  neg_apply f x := DFunLike.congr_fun (map_neg toBCF f) x

instance : IsSubApply (FourierInvL1 V E) where
  sub_apply f g x := DFunLike.congr_fun (map_sub toBCF f g) x

instance : IsSMulApply ℂ (FourierInvL1 V E) where
  smul_apply f c x := DFunLike.congr_fun (map_smul toBCF c f) x

/-- **Membership.** A function belongs to `𝓕⁻(L¹(V; E))` if and only if it is the inverse Fourier
transform of an integrable function. -/
theorem exists_coe_eq_iff {g : V → E} :
    (∃ f : FourierInvL1 V E, ⇑f = g) ↔ ∃ v : V → E, Integrable v ∧ 𝓕⁻ v = g := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, Real.Lp.fourierTransformInvCLM V E v = toBCF f :=
      Subtype.property
        (p := (· ∈ LinearMap.range (Real.Lp.fourierTransformInvCLM V E).toLinearMap)) f
    exact ⟨v, L1.integrable_coeFn v, by
      rw [← Real.Lp.coe_fourierTransformInv, ← Real.Lp.fourierTransformInvCLM_apply, hv, coe_toBCF]⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' := memLp_one_iff_integrable.2 hv
    -- `toBCF` is the inclusion of the range, so every value of the transform is attained.
    obtain ⟨f, hf⟩ : ∃ f, toBCF f = Real.Lp.fourierTransformInvCLM V E hv'.toLp :=
      ⟨(Real.Lp.fourierTransformInvCLM V E).toLinearMap.rangeRestrict hv'.toLp, rfl⟩
    exact ⟨f, by
      rw [← coe_toBCF, hf, Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_toLp]⟩

/-- Elements of `𝓕⁻(L¹(V; E))` are continuous and, by the Riemann–Lebesgue lemma, vanish at
infinity. -/
instance : ZeroAtInftyContinuousMapClass (FourierInvL1 V E) V E where
  map_continuous f := (toBCF f).continuous
  zero_at_infty f := by
    obtain ⟨v, hv, hvf⟩ := exists_coe_eq_iff.1 ⟨f, rfl⟩
    have h := (zero_at_infty (fourierL1ToC0 V E (memLp_one_iff_integrable.2 hv).toLp)).comp
      (Homeomorph.neg V).isClosedEmbedding.tendsto_cocompact
    rw [coe_fourierL1ToC0_toLp] at h
    exact h.congr fun x ↦ by simp [← hvf, Real.fourierInv_eq_fourier_neg]

variable [CompleteSpace E]

/-- **The datum.** An element `f` of `𝓕⁻(L¹(V; E))` is the inverse Fourier transform of a unique
`v ∈ L¹(V; E)`, its datum. The norm of `f` is defined as `‖v‖₁`, so that this linear equivalence
is isometric; see `TauCeti.FourierInvL1.datumₗᵢ`. -/
def datum : FourierInvL1 V E ≃ₗ[ℂ] Lp E 1 (volume : Measure V) :=
  (LinearEquiv.ofInjective (Real.Lp.fourierTransformInvCLM V E).toLinearMap
    Real.Lp.fourierTransformInvCLM_injective).symm

/-- The norm of an element of `𝓕⁻(L¹(V; E))` is the `L¹` norm of its datum. -/
instance : NormedAddCommGroup (FourierInvL1 V E) :=
  NormedAddCommGroup.induced _ _ (datum (V := V) (E := E)) datum.injective

instance : NormedSpace ℂ (FourierInvL1 V E) :=
  NormedSpace.induced ℂ _ _ (datum (V := V) (E := E))

@[simp]
theorem norm_datum (f : FourierInvL1 V E) : ‖datum f‖ = ‖f‖ := (rfl)

variable (V E) in
/-- The datum as a linear isometry equivalence from `𝓕⁻(L¹(V; E))` onto `L¹(V; E)`. -/
def datumₗᵢ : FourierInvL1 V E ≃ₗᵢ[ℂ] Lp E 1 (volume : Measure V) := ⟨datum, norm_datum⟩

@[simp]
theorem datumₗᵢ_apply (f : FourierInvL1 V E) : datumₗᵢ V E f = datum f := (rfl)

@[simp]
theorem _root_.MeasureTheory.Lp.fourierInvL1Datumₗᵢ_symm_apply (v : Lp E 1 (volume : Measure V)) :
    (datumₗᵢ V E).symm v = datum.symm v := (rfl)

/-- The element with datum `v` has norm `‖v‖₁`. -/
@[simp]
theorem _root_.MeasureTheory.Lp.norm_fourierInvL1Datum_symm (v : Lp E 1 (volume : Measure V)) :
    ‖datum.symm v‖ = ‖v‖ := by
  rw [← norm_datum, LinearEquiv.apply_symm_apply]

instance : CompleteSpace (FourierInvL1 V E) := (datumₗᵢ V E).toIsometryEquiv.completeSpace

/-- The element with datum `v` is the inverse Fourier transform of `v`. -/
@[simp]
theorem _root_.MeasureTheory.Lp.coe_fourierInvL1Datum_symm (v : Lp E 1 (volume : Measure V)) :
    ⇑(datum.symm v) = 𝓕⁻ (v : V → E) := by
  have h : toBCF (datum.symm v) = Real.Lp.fourierTransformInvCLM V E v :=
    LinearEquiv.ofInjective_apply (Real.Lp.fourierTransformInvCLM V E).toLinearMap
      (h := Real.Lp.fourierTransformInvCLM_injective) v
  rw [← coe_toBCF, h, Real.Lp.fourierTransformInvCLM_apply, Real.Lp.coe_fourierTransformInv]

/-- Every element is the inverse Fourier transform of its datum. -/
@[simp]
theorem fourierInv_datum (f : FourierInvL1 V E) : 𝓕⁻ (datum f : V → E) = f := by
  rw [← Lp.coe_fourierInvL1Datum_symm, LinearEquiv.symm_apply_apply]

/-- **Uniqueness of the datum.** An integrable function `v` represents the datum of `f` exactly
when `f = 𝓕⁻ v`. -/
theorem datum_ae_eq_iff (f : FourierInvL1 V E) {v : V → E} (hv : Integrable v) :
    datum f =ᵐ[volume] v ↔ 𝓕⁻ v = f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← fourierInv_datum f]
    exact (funext (Real.fourierInv_congr_ae h)).symm
  · exact (L1.integrable_coeFn _).ae_eq_of_fourierInv_eq hv (by rw [fourierInv_datum, h])

/-- **The norm** of `𝓕⁻ v` is the `L¹` norm of `v`, as an extended nonnegative real. -/
theorem eNorm_eq_eLpNorm_of_fourierInv_eq (f : FourierInvL1 V E) {v : V → E} (hv : Integrable v)
    (h : 𝓕⁻ v = f) : ‖f‖ₑ = eLpNorm v 1 volume := by
  rw [← (datumₗᵢ V E).eNorm_map f, datumₗᵢ_apply, Lp.eNorm_def,
    eLpNorm_congr_ae ((datum_ae_eq_iff f hv).2 h)]

/-- **The norm** of `𝓕⁻ v` is `∫ ‖v‖`. -/
theorem norm_eq_integral_norm_of_fourierInv_eq (f : FourierInvL1 V E) {v : V → E}
    (hv : Integrable v) (h : 𝓕⁻ v = f) : ‖f‖ = ∫ ξ, ‖v ξ‖ := by
  rw [← norm_datum, L1.norm_eq_integral_norm]
  exact integral_congr_ae (((datum_ae_eq_iff f hv).2 h).fun_comp norm)

/-- The norm of `𝓕⁻(L¹(V; E))` dominates the supremum norm. -/
theorem norm_apply_le (f : FourierInvL1 V E) (x : V) : ‖f x‖ ≤ ‖f‖ := by
  rw [f.norm_eq_integral_norm_of_fourierInv_eq (L1.integrable_coeFn _) (fourierInv_datum f),
    ← fourierInv_datum f, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

variable (V E) in
/-- The contractive inclusion of `𝓕⁻(L¹(V; E))` into the continuous functions vanishing at
infinity with the supremum norm. -/
def toC0 : FourierInvL1 V E →L[ℂ] C₀(V, E) :=
  LinearMap.mkContinuous
    { toFun f := ⟨⟨f, map_continuous f⟩, zero_at_infty f⟩
      map_add' f g := by ext x; exact add_apply f g x
      map_smul' c f := by ext x; exact smul_apply f c x }
    1 fun f ↦ by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, one_mul,
        BoundedContinuousFunction.norm_le (norm_nonneg _)]
      exact norm_apply_le f

@[simp]
theorem coe_toC0 (f : FourierInvL1 V E) : ⇑(toC0 V E f) = f := (rfl)

/-- The inclusion into `C₀(V, E)` has operator norm at most one. -/
theorem norm_toC0_le : ‖toC0 V E‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The inclusion into `C₀(V, E)` is injective. -/
theorem toC0_injective : Function.Injective (toC0 V E) := fun f g h ↦
  DFunLike.coe_injective (by rw [← coe_toC0 f, h, coe_toC0])

/-! ### Agreement with the Fourier integral -/

/-- **Fourier inversion.** If an element `f` of `𝓕⁻(L¹(V; E))` is itself integrable, its datum is
its Fourier integral. -/
theorem fourier_ae_eq_datum (f : FourierInvL1 V E) (hf : Integrable f) :
    𝓕 (f : V → E) =ᵐ[volume] datum f := by
  have h := (L1.integrable_coeFn (datum f)).fourier_fourierInv_ae_eq (by rwa [fourierInv_datum])
  rwa [fourierInv_datum] at h

/-- The norm of an integrable element is the `L¹` norm of its Fourier integral. -/
theorem norm_eq_integral_norm_fourier (f : FourierInvL1 V E) (hf : Integrable f) :
    ‖f‖ = ∫ ξ, ‖𝓕 (f : V → E) ξ‖ := by
  have h := f.fourier_ae_eq_datum hf
  have hv : Integrable (𝓕 (f : V → E)) := (L1.integrable_coeFn (datum f)).congr h.symm
  exact f.norm_eq_integral_norm_of_fourierInv_eq hv ((datum_ae_eq_iff f hv).1 h.symm)

/-- An integrable function belongs to `𝓕⁻(L¹(V; E))` if and only if it is continuous and its
Fourier transform is integrable. -/
theorem _root_.MeasureTheory.Integrable.exists_fourierInvL1_coe_eq_iff {g : V → E}
    (hg : Integrable g) :
    (∃ f : FourierInvL1 V E, ⇑f = g) ↔ Continuous g ∧ Integrable (𝓕 g) := by
  refine ⟨?_, fun ⟨hc, hg'⟩ ↦ exists_coe_eq_iff.2 ⟨𝓕 g, hg', hc.fourierInv_fourier_eq hg hg'⟩⟩
  rintro ⟨f, rfl⟩
  exact ⟨map_continuous f, (L1.integrable_coeFn (datum f)).congr (f.fourier_ae_eq_datum hg).symm⟩

/-! ### Convolution with integrable functions -/

section Convolution

variable [CompleteSpace G]

/-- **Convolution on `𝓕⁻(L¹)`.** For a bounded bilinear map `B`, the convolution `u ⋆[B] f` of
`u ∈ L¹(V; F)` with `f ∈ 𝓕⁻(L¹(V; E))` belongs to `𝓕⁻(L¹(V; G))`
(`ContinuousLinearMap.coe_convolutionFourierInvL1`). Its datum is `ξ ↦ 𝓕 (B ∘ u) ξ (datum f ξ)`
(`ContinuousLinearMap.datum_convolutionFourierInvL1_ae_eq_fourier_comp`), where the Fourier integral
of `B ∘ u` is taken in the Banach space `E →L[ℂ] G`, so that `F` need not be complete. For complete
`F` the datum is `ξ ↦ B (𝓕 u ξ) (datum f ξ)`
(`ContinuousLinearMap.datum_convolutionFourierInvL1_ae_eq`). -/
def _root_.ContinuousLinearMap.convolutionFourierInvL1 (B : F →L[ℂ] E →L[ℂ] G) :
    Lp F 1 (volume : Measure V) →L[ℂ] FourierInvL1 V E →L[ℂ] FourierInvL1 V G :=
  (compL ℂ _ _ _ (datumₗᵢ V G).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (BoundedContinuousFunction.operatorMulLpL volume 1).bilinearComp
      (Real.Lp.fourierTransformCLM V (E →L[ℂ] G) ∘L B.compLpL 1 volume)
      (datumₗᵢ V E).toContinuousLinearEquiv.toContinuousLinearMap

private theorem datum_convolution (B : F →L[ℂ] E →L[ℂ] G) (u : Lp F 1 (volume : Measure V))
    (f : FourierInvL1 V E) :
    datum (B.convolutionFourierInvL1 u f) = BoundedContinuousFunction.operatorMulLpL volume 1
      (Real.Lp.fourierTransformCLM V (E →L[ℂ] G) (B.compLp u)) (datum f) := by
  simp [ContinuousLinearMap.convolutionFourierInvL1]

/-- The datum of `B.convolutionFourierInvL1 u f` applies the Fourier integral of the operator-valued
function `B ∘ u` to the datum of `f`. -/
theorem _root_.ContinuousLinearMap.datum_convolutionFourierInvL1_ae_eq_fourier_comp
    (B : F →L[ℂ] E →L[ℂ] G) (u : Lp F 1 (volume : Measure V)) (f : FourierInvL1 V E) :
    datum (B.convolutionFourierInvL1 u f) =ᵐ[volume]
      fun ξ ↦ 𝓕 (fun x ↦ B (u x)) ξ (datum f ξ) := by
  rw [datum_convolution]
  filter_upwards [BoundedContinuousFunction.coeFn_operatorMulLpL volume 1
    (Real.Lp.fourierTransformCLM V (E →L[ℂ] G) (B.compLp u)) (datum f)] with ξ hξ
  rw [hξ, Real.Lp.fourierTransformCLM_apply, Real.Lp.fourierTransform_apply,
    Real.fourier_congr_ae (B.coeFn_compLp' u)]

/-- For complete `F`, the datum of `B.convolutionFourierInvL1 u f` pairs `𝓕 u` with the datum of
`f`. -/
theorem _root_.ContinuousLinearMap.datum_convolutionFourierInvL1_ae_eq [CompleteSpace F]
    (B : F →L[ℂ] E →L[ℂ] G) (u : Lp F 1 (volume : Measure V)) (f : FourierInvL1 V E) :
    datum (B.convolutionFourierInvL1 u f) =ᵐ[volume] fun ξ ↦ B (𝓕 (u : V → F) ξ) (datum f ξ) := by
  simpa only [B.fourier_comp (L1.integrable_coeFn u)] using
    B.datum_convolutionFourierInvL1_ae_eq_fourier_comp u f

/-- `B.convolutionFourierInvL1 u f` is the convolution `u ⋆[B] f`. -/
@[simp]
theorem _root_.ContinuousLinearMap.coe_convolutionFourierInvL1 (B : F →L[ℂ] E →L[ℂ] G)
    (u : Lp F 1 (volume : Measure V)) (f : FourierInvL1 V E) :
    ⇑(B.convolutionFourierInvL1 u f) = (u : V → F) ⋆[B] (f : V → E) := by
  ext x
  -- `u ⋆[B] f` is the convolution of `B ∘ u` with `f` through the evaluation pairing.
  change _ = ((fun y ↦ B (u y)) ⋆[ContinuousLinearMap.id ℂ (E →L[ℂ] G)] (f : V → E)) x
  rw [← fourierInv_datum (B.convolutionFourierInvL1 u f), ← fourierInv_datum f,
    Real.convolution_fourierInv_eq _ (B.integrable_comp (L1.integrable_coeFn u))
      (L1.integrable_coeFn _)]
  exact Real.fourierInv_congr_ae (B.datum_convolutionFourierInvL1_ae_eq_fourier_comp u f) x

/-- Convolution is bounded: `‖u ⋆[B] f‖ ≤ ‖B‖ ‖u‖₁ ‖f‖`. -/
theorem _root_.ContinuousLinearMap.norm_convolutionFourierInvL1_apply_le (B : F →L[ℂ] E →L[ℂ] G)
    (u : Lp F 1 (volume : Measure V)) (f : FourierInvL1 V E) :
    ‖B.convolutionFourierInvL1 u f‖ ≤ ‖B‖ * ‖u‖ * ‖f‖ := by
  have hu : ‖BoundedContinuousFunction.toLpTop volume ℂ
      (Real.Lp.fourierTransformCLM V (E →L[ℂ] G) (B.compLp u))‖ ≤ ‖B‖ * ‖u‖ := by
    refine (BoundedContinuousFunction.norm_toLpTop_le volume _).trans
      (((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun ξ ↦ ?_).trans
        (B.norm_compLp_le u))
    rw [L1.norm_eq_integral_norm, Real.Lp.fourierTransformCLM_apply, Real.Lp.fourierTransform_apply]
    exact Real.norm_fourier_le_integral_norm _ _
  rw [← norm_datum, datum_convolution, ← norm_datum f,
    BoundedContinuousFunction.operatorMulLpL_apply]
  grw [Lp.norm_operatorMultiplication_apply_le, hu]

end Convolution

/-! ### Density of test functions -/

/-- Inverse Fourier transforms of smooth compactly supported functions are dense in
`𝓕⁻(L¹(V; E))`. -/
theorem dense_fourierInv_contDiff_hasCompactSupport :
    Dense {f : FourierInvL1 V E |
      ∃ ψ : V → E, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 𝓕⁻ ψ = f} := by
  have h := (Lp.dense_hasCompactSupport_contDiff (E := V) (F := E) (μ := volume)
    ENNReal.one_ne_top).preimage (datumₗᵢ V E).toHomeomorph.isOpenMap
  refine h.mono ?_
  rintro f ⟨ψ, hψ, hψc, hψd⟩
  exact ⟨ψ, hψd, hψc, (datum_ae_eq_iff f (hψd.continuous.integrable_of_hasCompactSupport hψc)).1
    (by simpa using hψ)⟩

/-- Smooth compactly supported functions are dense in `𝓕⁻(L¹(V; E))`. -/
theorem dense_contDiff_hasCompactSupport :
    Dense {f : FourierInvL1 V E | ContDiff ℝ ∞ f ∧ HasCompactSupport f} := by
  have h := (SchwartzMap.dense_image_fourierInv_toLp_hasCompactSupport (V := V) (X := E) (p := 1)
    ENNReal.one_ne_top).preimage (datumₗᵢ V E).toHomeomorph.isOpenMap
  refine h.mono ?_
  rintro f ⟨φ, hφ, hφf⟩
  have hd : (𝓕⁻ φ).toLp 1 volume = datum f := by simpa using hφf
  -- The datum of `f` is `𝓕⁻ φ`, so `f = 𝓕⁻ (𝓕⁻ φ)`.
  have hinv : 𝓕⁻ ((𝓕⁻ φ : 𝓢(V, E)) : V → E) = f := by
    have hae := (𝓕⁻ φ).coeFn_toLp (p := 1) one_ne_zero volume
    rw [hd] at hae
    exact (datum_ae_eq_iff f (𝓕⁻ φ).integrable).1 hae
  -- Applying `𝓕⁻` twice reflects `φ`.
  have hf : ⇑f = φ ∘ Homeomorph.neg V := by
    ext x
    simp [← hinv, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe]
  refine ⟨?_, ?_⟩ <;> rw [hf]
  · exact (φ.smooth ⊤).comp contDiff_neg
  · exact HasCompactSupport.comp_homeomorph hφ _

end FourierInvL1

end TauCeti
