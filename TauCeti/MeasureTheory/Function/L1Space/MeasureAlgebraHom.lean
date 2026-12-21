/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.SetToL1.L1
public import TauCeti.MeasureTheory.Measure.MeasureAlgebraHom
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Transport of `L¹` along homomorphisms of measure algebras

Let `θ` represent a measure-preserving homomorphism of measure algebras from `μ` on `S` to `ν` on
`T` (`TauCeti.IsMeasureAlgebraHom θ μ ν`): it sends measurable sets of finite measure to measurable
sets, and `ν (θ s ∩ θ t) = μ (s ∩ t)`. For a Banach space `X` over `𝕜`, this file constructs the
linear isometry

`TauCeti.IsMeasureAlgebraHom.transportL1 𝕜 hθ : L¹(μ; X) →ₗᵢ[𝕜] L¹(ν; X)`,

sending the indicator class `𝟙_s x` to `𝟙_{θ s} x`
(`TauCeti.IsMeasureAlgebraHom.transportL1_indicatorConstLp`). The scalar case is `X = 𝕜`.

The map on indicator classes is additive on disjoint sets, because `θ` commutes with unions up to
null sets and sends disjoint sets to almost disjoint sets; it has norm `ν (θ s) = μ s`. Mathlib's
extension of dominated finitely additive set functions, `MeasureTheory.L1.setToL1'`, therefore
gives a continuous linear map of norm at most one. It is isometric: a simple function is a sum of
indicator classes of disjoint fibres, whose images are almost disjoint sets of the same measures,
so both sides have the same `L¹` norm, and simple functions are dense.

The transport depends only on the classes of the values of `θ` modulo null sets
(`TauCeti.IsMeasureAlgebraHom.transportL1_congr`). It is functorial
(`TauCeti.IsMeasureAlgebraHom.transportL1_id` and `TauCeti.IsMeasureAlgebraHom.transportL1_comp`),
and for the preimage map of a measure-preserving map it is composition with that map
(`TauCeti.IsMeasureAlgebraHom.transportL1_preimage`). It preserves the integral of `φ ∘ f` for every
Lipschitz map `φ` vanishing at `0` (`TauCeti.IsMeasureAlgebraHom.integral_comp_transportL1`), as it
does for simple functions, and integrals over a set `s` of finite measure become integrals over
`θ s` (`TauCeti.IsMeasureAlgebraHom.setIntegral_transportL1`). It preserves essential bounds
(`TauCeti.IsMeasureAlgebraHom.eLpNorm_top_transportL1`): for `c ≥ 0` it preserves the integral of
`max (‖f‖ - c) 0`, which vanishes exactly when `‖f‖ ≤ c` almost everywhere.

If every measurable set of finite `ν`-measure agrees up to a null set with an image `θ s`, the
transport is onto, and so a linear isometric equivalence
`TauCeti.IsMeasureAlgebraHom.transportL1Equiv 𝕜 hθ hsurj : L¹(μ; X) ≃ₗᵢ[𝕜] L¹(ν; X)`. Its inverse
is the transport along any map representing the inverse homomorphism. In this way a measure algebra
isomorphism, for instance one between a separable atomless probability measure algebra and that
of the unit interval, transports `L¹` functions, their set integrals and their essential bounds,
although it need not come from a map of points.

On a finite measure space every essentially bounded function is integrable, and its transport is
essentially bounded with the same bound. This gives the linear isometry
`TauCeti.IsMeasureAlgebraHom.transportLinfty 𝕜 hθ : L∞(μ; X) →ₗᵢ[𝕜] L∞(ν; X)`, again sending
`𝟙_s x` to `𝟙_{θ s} x` and integrals over `s` to integrals over `θ s`
(`TauCeti.IsMeasureAlgebraHom.setIntegral_transportLinfty`).

## Main declarations

* `TauCeti.IsMeasureAlgebraHom.transportL1`: the linear isometry of `L¹` spaces induced by a
  measure-preserving homomorphism of measure algebras.
* `TauCeti.IsMeasureAlgebraHom.transportL1Equiv`: the linear isometric equivalence induced by a
  homomorphism that is onto up to null sets.
* `TauCeti.IsMeasureAlgebraHom.integral_comp_transportL1`,
  `TauCeti.IsMeasureAlgebraHom.integral_transportL1` and
  `TauCeti.IsMeasureAlgebraHom.setIntegral_transportL1`: preservation of integrals.
* `TauCeti.IsMeasureAlgebraHom.eLpNorm_top_transportL1`: preservation of essential bounds.
* `TauCeti.IsMeasureAlgebraHom.transportLinfty`: the linear isometry of `L∞` spaces induced by a
  measure-preserving homomorphism of measure algebras out of a finite measure.

## References

* D. H. Fremlin, *Measure Theory*, Volume 3, Torres Fremlin, 2002, §365 (`L¹` of a measure
  algebra).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, proof of Theorem 1.3.26.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti

namespace IsMeasureAlgebraHom

variable {S T U 𝕜 X F : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  {μ : Measure S} {ν : Measure T} {ρ : Measure U} {θ : Set S → Set T}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

section Construction

variable (hθ : IsMeasureAlgebraHom θ μ ν)
include hθ

omit [CompleteSpace X] in
open Classical in
/-- The indicator map of `θ`: a measurable set `s` of finite measure goes to `x ↦ 𝟙_{θ s} x`. -/
private noncomputable def indicatorL1 (s : Set S) : X →L[ℝ] Lp X 1 ν :=
  if h : MeasurableSet s ∧ μ s ≠ ∞ then
    indicatorConstLpL ℝ 1 (hθ.measurableSet h.1 h.2) (hθ.measure_ne_top h.1 h.2)
  else 0

omit [CompleteSpace X] in
private theorem indicatorL1_apply {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : X) :
    hθ.indicatorL1 s x = indicatorConstLp 1 (hθ.measurableSet hs hμs).nullMeasurableSet
      (hθ.measure_ne_top hs hμs) x := by
  simp [indicatorL1, hs, hμs]

omit [CompleteSpace X] in
private theorem dominatedFinMeasAdditive_indicatorL1 :
    DominatedFinMeasAdditive μ (hθ.indicatorL1 (X := X)) 1 := by
  refine ⟨fun s t hs ht hμs hμt hst ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun s hs hμs ↦ ?_⟩
  · have hst' := hs.union ht
    have hμst : μ (s ∪ t) ≠ ∞ := measure_union_ne_top hμs hμt
    have hθs := hθ.measurableSet hs hμs
    have hθt := hθ.measurableSet ht hμt
    -- `θ t` is almost `θ t \ θ s`, which is disjoint from `θ s`.
    have hd : θ t \ θ s =ᵐ[ν] θ t :=
      (hθ.aedisjoint hs hμs ht hμt hst.aedisjoint).sdiff_ae_eq_right
    have hνd : ν (θ t \ θ s) ≠ ∞ := by rw [measure_congr hd]; exact hθ.measure_ne_top ht hμt
    rw [add_apply, hθ.indicatorL1_apply hst' hμst,
      hθ.indicatorL1_apply hs hμs, hθ.indicatorL1_apply ht hμt,
      (indicatorConstLp_congr_ae (hθt.diff hθs) hθt hνd _ hd x).symm,
      ← indicatorConstLp_disjoint_union hθs.nullMeasurableSet
        (hθt.diff hθs).nullMeasurableSet _ hνd disjoint_sdiff_right]
    refine indicatorConstLp_congr_ae (hθ.measurableSet hst' hμst) (hθs.union (hθt.diff hθs)) _ _
      ?_ x
    rw [union_sdiff_self]
    exact hθ.union_ae_eq hs hμs ht hμt
  · simp only [indicatorL1, hs, hμs.ne, ne_eq, not_false_eq_true, and_self, dite_true, one_mul]
    refine (norm_indicatorConstLpL_le ℝ X _ _).trans_eq ?_
    rw [ENNReal.toReal_one, div_one, Real.rpow_one, hθ.measureReal_eq hs hμs.ne]

end Construction

variable (𝕜) [NormedField 𝕜] [NormedSpace 𝕜 X]

omit [CompleteSpace X] in
private theorem indicatorL1_smul (hθ : IsMeasureAlgebraHom θ μ ν) (c : 𝕜) (s : Set S) (x : X) :
    hθ.indicatorL1 s (c • x) = c • hθ.indicatorL1 s x := by
  by_cases h : MeasurableSet s ∧ μ s ≠ ∞
  · rw [hθ.indicatorL1_apply h.1 h.2, hθ.indicatorL1_apply h.1 h.2,
      indicatorConstLp_smul (hθ.measurableSet h.1 h.2)]
  · simp [indicatorL1, h]

/-- The continuous linear map `L¹(μ; X) → L¹(ν; X)` extending `𝟙_s x ↦ 𝟙_{θ s} x`. -/
private noncomputable def transportL1CLM (hθ : IsMeasureAlgebraHom θ μ ν) :
    Lp X 1 μ →L[𝕜] Lp X 1 ν :=
  L1.setToL1' 𝕜 hθ.dominatedFinMeasAdditive_indicatorL1 (hθ.indicatorL1_smul 𝕜)

private theorem transportL1CLM_indicatorConstLp (hθ : IsMeasureAlgebraHom θ μ ν) {s : Set S}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : X) :
    hθ.transportL1CLM 𝕜 (indicatorConstLp 1 hs.nullMeasurableSet hμs x) =
      indicatorConstLp 1 (hθ.measurableSet hs hμs).nullMeasurableSet
        (hθ.measure_ne_top hs hμs) x := by
  rw [transportL1CLM, ← L1.setToL1_eq_setToL1', L1.setToL1_indicatorConstLp _ hs,
    hθ.indicatorL1_apply hs hμs]

/-- The transport preserves integrals of `φ ∘ f` for simple functions `f` and maps `φ` vanishing
at `0`: a simple function is a sum of indicator classes of disjoint fibres, whose images are almost
disjoint sets of the same measures. -/
private theorem integral_comp_transportL1CLM_simpleFunc (hθ : IsMeasureAlgebraHom θ μ ν)
    {φ : X → F} (hφ : φ 0 = 0) (f : Lp.simpleFunc X 1 μ) :
    ∫ t, φ (hθ.transportL1CLM 𝕜 (f : Lp X 1 μ) t) ∂ν = ∫ a, φ ((f : Lp X 1 μ) a) ∂μ := by
  classical
  set G := Lp.simpleFunc.toSimpleFunc f
  have hG : Integrable G μ := memLp_one_iff_integrable.1 (Lp.simpleFunc.memLp f)
  let R := G.range.filter (· ≠ 0)
  have hA (w : R) : MeasurableSet (G ⁻¹' {w.val}) := G.measurableSet_fiber _
  have hμA (w : R) : μ (G ⁻¹' {w.val}) ≠ ∞ :=
    (G.measure_preimage_lt_top_of_integrable hG (Finset.mem_filter.1 w.property).2).ne
  have hd : Pairwise (Function.onFun Disjoint fun w : R ↦ G ⁻¹' {w.val}) := fun w w' hww' ↦
    (disjoint_singleton.2 (Subtype.coe_injective.ne hww')).preimage G
  have hdec : (f : Lp X 1 μ) = ∑ w : R, indicatorConstLp 1 (hA w).nullMeasurableSet (hμA w) w.val :=
    eq_sum_indicatorConstLp_fiber (φ := id)
      (fun a ha ↦ by_contra fun h0 ↦ ha (Finset.mem_filter.2 ⟨G.mem_range_self a, h0⟩)) hμA
      (Lp.simpleFunc.toSimpleFunc_eq_toFun f).symm
  -- Replace the almost disjoint images of the fibres by disjoint sets.
  obtain ⟨n, hn, hn0, hnd⟩ := exists_null_pairwise_disjoint_sdiff (μ := ν)
    (s := fun w : R ↦ θ (G ⁻¹' {w.val}))
    fun w w' hww' ↦ hθ.aedisjoint (hA w) (hμA w) (hA w') (hμA w') (hd hww').aedisjoint
  have hD (w : R) : θ (G ⁻¹' {w.val}) \ n w =ᵐ[ν] θ (G ⁻¹' {w.val}) :=
    sdiff_null_ae_eq_self (hn0 w)
  have hDm (w : R) : MeasurableSet (θ (G ⁻¹' {w.val}) \ n w) :=
    (hθ.measurableSet (hA w) (hμA w)).diff (hn w)
  have hνD (w : R) : ν (θ (G ⁻¹' {w.val}) \ n w) ≠ ∞ := by
    rw [measure_congr (hD w)]
    exact hθ.measure_ne_top (hA w) (hμA w)
  have himage : hθ.transportL1CLM 𝕜 (f : Lp X 1 μ) =
      ∑ w : R, indicatorConstLp 1 (hDm w).nullMeasurableSet (hνD w) w.val := by
    rw [hdec, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [transportL1CLM_indicatorConstLp _ _ (hA w)]
      exact indicatorConstLp_congr_ae (hθ.measurableSet (hA w) (hμA w)) (hDm w) _ _ (hD w).symm _
  rw [himage, integral_comp_sum_indicatorConstLp hDm hνD hnd _ hφ, hdec,
    integral_comp_sum_indicatorConstLp hA hμA hd _ hφ]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [measureReal_congr (hD w), hθ.measureReal_eq (hA w) (hμA w)]

/-- The transport preserves the norm of simple functions. -/
private theorem norm_transportL1CLM_simpleFunc (hθ : IsMeasureAlgebraHom θ μ ν)
    (f : Lp.simpleFunc X 1 μ) : ‖hθ.transportL1CLM 𝕜 (f : Lp X 1 μ)‖ = ‖(f : Lp X 1 μ)‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  exact hθ.integral_comp_transportL1CLM_simpleFunc 𝕜 (φ := fun x ↦ ‖x‖) norm_zero f

/-- The transport preserves norms, by density of simple functions. -/
private theorem norm_transportL1CLM (hθ : IsMeasureAlgebraHom θ μ ν) (f : Lp X 1 μ) :
    ‖hθ.transportL1CLM 𝕜 f‖ = ‖f‖ :=
  (Lp.simpleFunc.denseRange (E := X) (μ := μ) ENNReal.one_ne_top).induction_on
    (p := fun f ↦ ‖hθ.transportL1CLM 𝕜 f‖ = ‖f‖) f
    (isClosed_eq (hθ.transportL1CLM 𝕜).continuous.norm continuous_norm)
    (hθ.norm_transportL1CLM_simpleFunc 𝕜)

/-- **Transport of `L¹` along a homomorphism of measure algebras.** A map `θ` representing a
measure-preserving homomorphism of measure algebras from `μ` to `ν` induces a linear isometry
`L¹(μ; X) → L¹(ν; X)` sending the indicator class `𝟙_s x` of a measurable set of finite measure
to `𝟙_{θ s} x`. -/
noncomputable def transportL1 (hθ : IsMeasureAlgebraHom θ μ ν) : Lp X 1 μ →ₗᵢ[𝕜] Lp X 1 ν where
  toLinearMap := (hθ.transportL1CLM 𝕜).toLinearMap
  norm_map' f := hθ.norm_transportL1CLM 𝕜 f

variable {𝕜} (hθ : IsMeasureAlgebraHom θ μ ν)

/-- The transport sends `𝟙_s x` to `𝟙_{θ s} x`. -/
@[simp]
theorem transportL1_indicatorConstLp {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : X) :
    hθ.transportL1 𝕜 (indicatorConstLp 1 hs.nullMeasurableSet hμs x) =
      indicatorConstLp 1 (hθ.measurableSet hs hμs).nullMeasurableSet
        (hθ.measure_ne_top hs hμs) x :=
  hθ.transportL1CLM_indicatorConstLp 𝕜 hs hμs x

/-- The transport only depends on the classes of the values of `θ` modulo null sets. -/
theorem transportL1_congr {θ' : Set S → Set T} (hθ' : IsMeasureAlgebraHom θ' μ ν)
    (h : ∀ s, MeasurableSet s → μ s ≠ ∞ → θ s =ᵐ[ν] θ' s) :
    hθ.transportL1 𝕜 = (hθ'.transportL1 𝕜 : Lp X 1 μ →ₗᵢ[𝕜] Lp X 1 ν) :=
  LinearIsometry.ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs x ↦ by
    simp only [transportL1_indicatorConstLp _ hs]
    exact indicatorConstLp_congr_ae (hθ.measurableSet hs hμs) (hθ'.measurableSet hs hμs) _ _
      (h s hs hμs) x

/-- The transport along the identity is the identity. -/
@[simp]
theorem transportL1_id :
    (IsMeasureAlgebraHom.id μ).transportL1 𝕜 = LinearIsometry.id (E := Lp X 1 μ) :=
  LinearIsometry.ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs x ↦ by
    simp [transportL1_indicatorConstLp _ hs]

/-- The transport along a composite is the composite of the transports. -/
theorem transportL1_comp {θ' : Set T → Set U} (hθ' : IsMeasureAlgebraHom θ' ν ρ) :
    (hθ'.comp hθ).transportL1 𝕜 =
      (hθ'.transportL1 𝕜).comp (hθ.transportL1 𝕜 : Lp X 1 μ →ₗᵢ[𝕜] Lp X 1 ν) :=
  LinearIsometry.ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs x ↦ by
    simp [Function.comp_def, transportL1_indicatorConstLp _ hs,
      transportL1_indicatorConstLp _ (hθ.measurableSet hs hμs)]

/-- If `η` represents a left inverse of the homomorphism represented by `θ`, the transport along
`η` is a left inverse of the transport along `θ`. -/
theorem transportL1_transportL1 {η : Set T → Set S} (hη : IsMeasureAlgebraHom η ν μ)
    (hηθ : ∀ s, MeasurableSet s → μ s ≠ ∞ → η (θ s) =ᵐ[μ] s) (f : Lp X 1 μ) :
    hη.transportL1 𝕜 (hθ.transportL1 𝕜 f) = f := by
  have h : (hη.transportL1 𝕜).comp (hθ.transportL1 𝕜) = LinearIsometry.id (E := Lp X 1 μ) := by
    rw [← transportL1_comp, transportL1_congr _ (IsMeasureAlgebraHom.id μ) hηθ, transportL1_id]
  simpa using DFunLike.congr_fun h f

/-- For the preimage map of a measure-preserving map `f`, the transport is composition with `f`. -/
theorem transportL1_preimage {f : T → S} (hf : MeasurePreserving f ν μ) :
    hf.isMeasureAlgebraHom_preimage.transportL1 𝕜 =
      (Lp.compMeasurePreservingₗᵢ 𝕜 f hf : Lp X 1 μ →ₗᵢ[𝕜] Lp X 1 ν) :=
  LinearIsometry.ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs x ↦ by
    rw [transportL1_indicatorConstLp _ hs]
    exact (Lp.indicatorConstLp_compMeasurePreserving hs.nullMeasurableSet hμs x hf).symm

section Integral

/-- The transport preserves integrals of `φ ∘ f` for every Lipschitz map `φ` vanishing at `0`, by
density of simple functions. -/
theorem integral_comp_transportL1 {φ : X → F} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hφ0 : φ 0 = 0) (f : Lp X 1 μ) : ∫ t, φ (hθ.transportL1 𝕜 f t) ∂ν = ∫ a, φ (f a) ∂μ := by
  have hT (g : Lp X 1 ν) : ∫ t, φ (g t) ∂ν = ∫ t, hφ.compLp hφ0 g t ∂ν :=
    integral_congr_ae (hφ.coeFn_compLp hφ0 g).symm
  have hS (g : Lp X 1 μ) : ∫ a, φ (g a) ∂μ = ∫ a, hφ.compLp hφ0 g a ∂μ :=
    integral_congr_ae (hφ.coeFn_compLp hφ0 g).symm
  rw [hT, hS]
  refine (Lp.simpleFunc.denseRange (E := X) (μ := μ) ENNReal.one_ne_top).induction_on
    (p := fun f ↦ ∫ t, hφ.compLp hφ0 (hθ.transportL1 𝕜 f) t ∂ν = ∫ a, hφ.compLp hφ0 f a ∂μ) f
    (isClosed_eq (continuous_integral.comp
      ((hφ.continuous_compLp hφ0).comp (hθ.transportL1 𝕜).continuous))
      (continuous_integral.comp (hφ.continuous_compLp hφ0))) fun g ↦ ?_
  rw [← hT, ← hS]
  exact hθ.integral_comp_transportL1CLM_simpleFunc 𝕜 hφ0 g

/-- The transport preserves integrals. -/
theorem integral_transportL1 (f : Lp X 1 μ) :
    ∫ t, hθ.transportL1 𝕜 f t ∂ν = ∫ s, f s ∂μ :=
  hθ.integral_comp_transportL1 LipschitzWith.id rfl f

/-- The transport sends integrals over a set `s` of finite measure to integrals over `θ s`. -/
theorem setIntegral_transportL1 {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (f : Lp X 1 μ) : ∫ t in θ s, hθ.transportL1 𝕜 f t ∂ν = ∫ a in s, f a ∂μ := by
  induction f using Lp.induction ENNReal.one_ne_top with
  | indicatorConst c ht hμt =>
    rw [Lp.simpleFunc.coe_indicatorConst, transportL1_indicatorConstLp _ ht,
      setIntegral_indicatorConstLp, setIntegral_indicatorConstLp,
      measureReal_def, measureReal_def, hθ.measure_inter ht hμt.ne hs hμs]
  | add hf hg _ hfP hgP =>
    rw [map_add, setIntegral_congr_ae (hθ.measurableSet hs hμs)
        ((Lp.coeFn_add _ _).mono fun _ h _ ↦ h), setIntegral_congr_ae hs
        ((Lp.coeFn_add _ _).mono fun _ h _ ↦ h),
      integral_add' (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn,
      integral_add' (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn,
      hfP, hgP]
  | isClosed =>
    exact isClosed_eq ((continuous_setIntegral _).comp (hθ.transportL1 𝕜).continuous)
      (continuous_setIntegral _)

/-- The transport preserves almost everywhere bounds of the norm: the integral of the excess
`max (‖f‖ - c) 0` is preserved, and it vanishes exactly when `‖f‖ ≤ c` almost everywhere. -/
private theorem ae_enorm_transportL1_le_iff (f : Lp X 1 μ) {B : ℝ≥0∞} (hB : B ≠ ∞) :
    (∀ᵐ t ∂ν, ‖hθ.transportL1 𝕜 f t‖ₑ ≤ B) ↔ ∀ᵐ a ∂μ, ‖f a‖ₑ ≤ B := by
  set c := B.toReal
  have hφ : LipschitzWith 1 fun x : X ↦ max (‖x‖ - c) 0 := by
    simpa using (lipschitzWith_one_norm.sub (LipschitzWith.const c)).max_const 0
  have hφ0 : max (‖(0 : X)‖ - c) 0 = 0 := by simp [c]
  have hle (x : X) : ‖x‖ₑ ≤ B ↔ max (‖x‖ - c) 0 = 0 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hB, max_eq_right_iff, sub_nonpos]
  have hT := integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _)
    ((L1.integrable_coeFn (hφ.compLp hφ0 (hθ.transportL1 𝕜 f))).congr (hφ.coeFn_compLp hφ0 _))
  have hS := integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _)
    ((L1.integrable_coeFn (hφ.compLp hφ0 f)).congr (hφ.coeFn_compLp hφ0 _))
  simp only [EventuallyEq, Pi.zero_apply] at hT hS
  simp only [hle]
  rw [← hT, ← hS, hθ.integral_comp_transportL1 hφ hφ0]

/-- The transport preserves essential bounds. -/
theorem eLpNorm_top_transportL1 (f : Lp X 1 μ) :
    eLpNorm (hθ.transportL1 𝕜 f) ∞ ν = eLpNorm f ∞ μ := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (eLpNormEssSup f μ) ∞ with h | h
    · rw [h]
      exact le_top
    · exact essSup_le_of_ae_le _ ((hθ.ae_enorm_transportL1_le_iff f h).2 ae_le_eLpNormEssSup)
  · rcases eq_or_ne (eLpNormEssSup (hθ.transportL1 𝕜 f) ν) ∞ with h | h
    · rw [h]
      exact le_top
    · exact essSup_le_of_ae_le _ ((hθ.ae_enorm_transportL1_le_iff f h).1 ae_le_eLpNormEssSup)

end Integral

section Equiv

/-- If every measurable set of finite `ν`-measure is almost an image under `θ`, the transport is
onto. -/
theorem transportL1_surjective
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t) :
    Function.Surjective (hθ.transportL1 𝕜 : Lp X 1 μ → Lp X 1 ν) := by
  have hrange : LinearMap.range (hθ.transportL1 𝕜 (X := X)).toLinearMap = ⊤ := by
    refine Lp.eq_top_of_forall_indicatorConstLp_mem ENNReal.one_ne_top (D := univ)
      (by rw [Submodule.span_univ]; exact eq_top_iff.2 (Submodule.le_topologicalClosure _))
      (hθ.transportL1 𝕜).isometry.isClosedEmbedding.isClosed_range
      fun t ht hνt x _ ↦ ?_
    obtain ⟨s, hs, hμs, hst⟩ := hsurj t ht hνt
    exact ⟨indicatorConstLp 1 hs.nullMeasurableSet hμs x, by
      simpa [transportL1_indicatorConstLp _ hs] using
        indicatorConstLp_congr_ae (hθ.measurableSet hs hμs) ht _ hνt hst x⟩
  exact LinearMap.range_eq_top.1 hrange

variable (𝕜) in
/-- **Transport of `L¹` along an isomorphism of measure algebras.** If `θ` represents a
measure-preserving homomorphism of measure algebras from `μ` to `ν` and every measurable set of
finite `ν`-measure is almost an image under `θ`, the transport is a linear isometric equivalence
`L¹(μ; X) ≃ L¹(ν; X)`. -/
noncomputable def transportL1Equiv
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t) :
    Lp X 1 μ ≃ₗᵢ[𝕜] Lp X 1 ν :=
  LinearIsometryEquiv.ofSurjective (hθ.transportL1 𝕜) (hθ.transportL1_surjective hsurj)

variable
  (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t)

@[simp]
theorem transportL1Equiv_apply (f : Lp X 1 μ) :
    hθ.transportL1Equiv 𝕜 hsurj f = hθ.transportL1 𝕜 f := by
  simp [transportL1Equiv]

/-- The inverse of the transport is the transport along any map representing the inverse
homomorphism. -/
theorem transportL1Equiv_symm_apply {η : Set T → Set S} (hη : IsMeasureAlgebraHom η ν μ)
    (hηθ : ∀ s, MeasurableSet s → μ s ≠ ∞ → η (θ s) =ᵐ[μ] s) (g : Lp X 1 ν) :
    (hθ.transportL1Equiv 𝕜 hsurj).symm g = hη.transportL1 𝕜 g := by
  conv_rhs => rw [← (hθ.transportL1Equiv 𝕜 hsurj).apply_symm_apply g,
    transportL1Equiv_apply]
  exact (hθ.transportL1_transportL1 hη hηθ _).symm

end Equiv

section Linfty

/-- The transport of an integrable function is essentially bounded exactly when the function
is. -/
theorem memLp_top_transportL1_iff (f : Lp X 1 μ) :
    MemLp (hθ.transportL1 𝕜 f) ∞ ν ↔ MemLp f ∞ μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero,
    memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, hθ.eLpNorm_top_transportL1]

variable [IsFiniteMeasure μ]

private theorem memLp_top_transportL1_ofExponentLEL (g : Lp X ∞ μ) :
    MemLp (hθ.transportL1 𝕜 (Lp.ofExponentLEL 𝕜 X le_top g)) ∞ ν :=
  (hθ.memLp_top_transportL1_iff _).2 (by simpa using Lp.memLp g)

variable (𝕜) in
/-- The underlying map of `TauCeti.IsMeasureAlgebraHom.transportLinfty`. -/
private noncomputable def transportLinftyFun (g : Lp X ∞ μ) : Lp X ∞ ν :=
  (hθ.memLp_top_transportL1_ofExponentLEL (𝕜 := 𝕜) g).toLp _

private theorem coeFn_transportLinftyFun (g : Lp X ∞ μ) :
    (hθ.transportLinftyFun 𝕜 g : T → X) =ᵐ[ν]
      hθ.transportL1 𝕜 (Lp.ofExponentLEL 𝕜 X le_top g) :=
  MemLp.coeFn_toLp _

private theorem norm_transportLinftyFun (g : Lp X ∞ μ) : ‖hθ.transportLinftyFun 𝕜 g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hθ.coeFn_transportLinftyFun g),
    hθ.eLpNorm_top_transportL1, Lp.coeFn_ofExponentLEL]

variable (𝕜) in
/-- **Transport of `L∞` along a homomorphism of measure algebras.** For a finite measure `μ`, a
map `θ` representing a measure-preserving homomorphism of measure algebras from `μ` to `ν`
induces a linear isometry `L∞(μ; X) → L∞(ν; X)`: an essentially bounded function is integrable,
and its `L¹` transport is essentially bounded with the same bound. It sends the indicator class
`𝟙_s x` to `𝟙_{θ s} x`. -/
noncomputable def transportLinfty : Lp X ∞ μ →ₗᵢ[𝕜] Lp X ∞ ν where
  toFun := hθ.transportLinftyFun 𝕜
  map_add' g h := Lp.ext <| (hθ.coeFn_transportLinftyFun (g + h)).trans <| by
    rw [map_add, map_add]
    exact (Lp.coeFn_add _ _).trans (((hθ.coeFn_transportLinftyFun g).add
      (hθ.coeFn_transportLinftyFun h)).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c g := Lp.ext <| (hθ.coeFn_transportLinftyFun (c • g)).trans <| by
    rw [map_smul, map_smul, RingHom.id_apply]
    exact (Lp.coeFn_smul _ _).trans (((hθ.coeFn_transportLinftyFun g).const_smul c).symm.trans
      (Lp.coeFn_smul _ _).symm)
  norm_map' := hθ.norm_transportLinftyFun

/-- The transport of `g ∈ L∞(μ; X)` is almost everywhere the `L¹` transport of any integrable
class almost everywhere equal to `g`. -/
theorem coeFn_transportLinfty {g : Lp X ∞ μ} {f : Lp X 1 μ} (hfg : (f : S → X) =ᵐ[μ] g) :
    (hθ.transportLinfty 𝕜 g : T → X) =ᵐ[ν] hθ.transportL1 𝕜 f := by
  rw [← Lp.ext (by simpa using hfg.symm : (Lp.ofExponentLEL 𝕜 X le_top g : S → X) =ᵐ[μ] f)]
  exact hθ.coeFn_transportLinftyFun g

/-- The transport sends `𝟙_s x` to `𝟙_{θ s} x`. -/
@[simp]
theorem transportLinfty_indicatorConstLp {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (x : X) :
    hθ.transportLinfty 𝕜 (indicatorConstLp ∞ hs.nullMeasurableSet hμs x) =
      indicatorConstLp ∞ (hθ.measurableSet hs hμs).nullMeasurableSet
        (hθ.measure_ne_top hs hμs) x := by
  refine Lp.ext ?_
  refine (hθ.coeFn_transportLinfty (f := indicatorConstLp 1 hs.nullMeasurableSet hμs x)
    (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)).trans ?_
  rw [transportL1_indicatorConstLp _ hs]
  exact indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm

/-- The transport sends integrals over a set `s` of finite measure to integrals over `θ s`. -/
theorem setIntegral_transportLinfty {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (g : Lp X ∞ μ) : ∫ t in θ s, hθ.transportLinfty 𝕜 g t ∂ν = ∫ a in s, g a ∂μ := by
  rw [integral_congr_ae (ae_restrict_of_ae (hθ.coeFn_transportLinfty
    (Lp.coeFn_ofExponentLEL (𝕜 := 𝕜) le_top g).eventuallyEq)), hθ.setIntegral_transportL1 hs hμs,
    Lp.coeFn_ofExponentLEL]

end Linfty

end IsMeasureAlgebraHom

end TauCeti
