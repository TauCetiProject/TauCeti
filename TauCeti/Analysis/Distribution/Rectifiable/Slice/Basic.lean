/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Slice.Basic
public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
import TauCeti.Analysis.Distribution.Mass.Measurable
import TauCeti.Analysis.Distribution.Mass.Slice.Level
import TauCeti.Analysis.Distribution.Rectifiable.Restriction
import TauCeti.Analysis.Distribution.Rectifiable.Slice.Formula
import TauCeti.Geometry.MeasureTheory.Rectifiable.CoareaIntegral
import TauCeti.Geometry.MeasureTheory.Rectifiable.FibreTangent
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Compactness.SigmaCompact
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Slices of integer-rectifiable and integral currents

Let `T` be a locally normal, integer-rectifiable `(k + 1)`-current on an open subset `Ω` of a
Euclidean space, with multiplicity `θ` and orientation frame `τ`, and let `u` be a function that is
locally Lipschitz on `Ω`. For almost every `t`, the slice `⟨T, u, t⟩` is an integer-rectifiable
`k`-current: it is carried by the level set `{θ ≠ 0} ∩ u⁻¹{t}`, with multiplicity `±θ`, and it is
oriented by a frame of vectors tangent to `T` (`Distribution.exists_slice_eq_frameCurrent`).

By the boundary law `∂⟨T, u, t⟩ = -⟨∂T, u, t⟩`, almost every slice of a locally integral current is
locally integral, and by the slicing inequality almost every slice of an integral current by a
Lipschitz function is an integral current. The sublevel restriction `T ⌞ {u < t}` has boundary
`⟨T, u, t⟩ + (∂T) ⌞ {u < t}`, so it is locally integral for almost every `t`; this fails for general
Borel restrictions.

## Main declarations

* `Distribution.exists_slice_eq_frameCurrent`: the multiplicity and the frame
  of almost every slice.
* `Distribution.IsIntegerRectifiable.ae_isIntegerRectifiable_slice`: almost every slice of a locally
  normal integer-rectifiable current is integer-rectifiable.
* `Distribution.IsLocallyIntegral.ae_isLocallyIntegral_slice`,
  `Distribution.IsIntegralCurrent.ae_isIntegralCurrent_slice` and
  `Distribution.IsCompactlySupportedIntegralCurrent.ae_isCompactlySupportedIntegralCurrent_slice`:
  the same for the three classes of integral currents.
* `Distribution.IsIntegerRectifiable.massRestrict`: Borel restrictions of integer-rectifiable
  currents are integer-rectifiable.
* `Distribution.IsLocallyIntegral.ae_isLocallyIntegral_massRestrict_lt`: almost every sublevel
  restriction of a locally integral current is locally integral.

## References

* H. Federer, *Geometric Measure Theory*, §4.2.1 (slicing normal currents by a Lipschitz
  function).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §5 (slicing).
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Module Set TauCeti TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

/-! ### The multiplicity and frame of a slice

The hypotheses of `Distribution.IsIntegerRectifiable`, localized to an open set `U` contained in a
compact subset `C` of `Ω`, on which `u` agrees with a Lipschitz function `w` on `V`. -/

section Local

variable {θ : V → ℤ} {τ : V → Fin (k + 1) → V} {U C : Set V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The data of the current near `U`: the support of the multiplicity in `U` has finite measure
and the multiplicity is integrable there. -/
private theorem measure_ne_top_and_integrableOn_inter
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k + 1]) (hUC : U ⊆ C) (hC : IsCompact C)
    (hCΩ : C ⊆ Ω) :
    μHE[k + 1] ({x | θ x ≠ 0} ∩ U) ≠ ∞ ∧
      IntegrableOn (fun x ↦ (θ x : ℝ)) ({x | θ x ≠ 0} ∩ U) μHE[k + 1] :=
  ⟨ne_top_of_le_ne_top (hθ.measure_setOf_intCast_ne_zero_inter_ne_top hC hCΩ)
      (measure_mono (inter_subset_inter_right _ hUC)),
    (hθ.integrableOn_compact_subset hCΩ hC).mono_set (inter_subset_right.trans hUC)⟩

/-- The frame spans the approximate tangent plane of the support in `U`. -/
private theorem ae_approximateTangentPlane_inter_eq {E : Set V}
    (hE : CountablyRectifiable (k + 1) E) (hEm : NullMeasurableSet E μHE[k + 1])
    (hEfin : μHE[k + 1] E ≠ ∞)
    (hτo : ∀ x ∈ E, Orthonormal ℝ (τ x))
    (hc : ∀ᵐ x ∂μHE[k + 1], x ∈ E →
      DensityZeroOutsideCones (k + 1) E x (Submodule.span ℝ (range (τ x)))) :
    ∀ᵐ x ∂μHE[k + 1], x ∈ E →
      approximateTangentPlane (k + 1) E x = Submodule.span ℝ (range (τ x)) := by
  have : IsFiniteMeasure (μHE[k + 1].restrict E) := isFiniteMeasure_restrict.2 hEfin
  filter_upwards [hc, hE.ae_isApproximateTangentPlane_approximateTangentPlane hEm,
    hE.ae_eq_of_densityZeroOutsideCones hEm] with x hx hP heq hxE
  refine heq hxE _ _ (hP hxE).finrank_eq ?_ (hP hxE).densityZeroOutsideCones (hx hxE)
  rw [finrank_span_eq_card (hτo x hxE).linearIndependent, Fintype.card_fin]

/-- Where the tangential derivative `a` of `w` is onto, its gradient along the orthonormal frame `τ`
of the approximate tangent plane is not zero. -/
private theorem frameGradient_ne_zero_of_surjective {E : Set V} {w : V → ℝ} {a : V →L[ℝ] ℝ} {x : V}
    {τ : Fin (k + 1) → V} (hτ : Orthonormal ℝ τ)
    (hP : approximateTangentPlane (k + 1) E x = Submodule.span ℝ (range τ))
    (ha : a = tangentialFDeriv (k + 1) E w x)
    (hs : Surjective (tangentialFDeriv (k + 1) E w x)) : frameGradient τ a ≠ 0 := fun h0 ↦ by
  -- Otherwise `a` vanishes on the tangent plane, hence everywhere.
  have ha0 : a = 0 := by
    rw [ha, ← tangentialFDeriv_comp_approximateTangentProjection,
      approximateTangentProjection_eq, hP, ← ha]
    ext v
    rw [ContinuousLinearMap.comp_apply, ← hτ.inner_frameGradient a
      (Submodule.starProjection_apply_mem _ _), h0]
    simp
  obtain ⟨v, hv⟩ := hs 1
  rw [← ha, ha0] at hv
  simp at hv

/-- **Almost every fibre of a rectifiable piece.** Let `E` be a countably `(k + 1)`-rectifiable set
of finite measure with orienting frame `τ`, and `w` a Lipschitz function with tangential derivative
`a` along `E`. On almost every fibre of `w` in `E`, an integrable weight on `E` is integrable, and
the kernel frame of `a` along `τ` spans the approximate tangent plane of the fibre. -/
private theorem ae_integrableOn_and_densityZeroOutsideCones_fiber {E : Set V}
    (hE : CountablyRectifiable (k + 1) E) (hEm : NullMeasurableSet E μHE[k + 1])
    (hEfin : μHE[k + 1] E ≠ ∞) (hτo : ∀ x ∈ E, Orthonormal ℝ (τ x))
    (hP : ∀ᵐ x ∂μHE[k + 1], x ∈ E →
      approximateTangentPlane (k + 1) E x = Submodule.span ℝ (range (τ x)))
    {f : V → ℝ} (hf : IntegrableOn f E μHE[k + 1]) {K : ℝ≥0} {w : V → ℝ} (hw : LipschitzWith K w)
    {a : V → V →L[ℝ] ℝ}
    (haw : ∀ᵐ x ∂μHE[k + 1], x ∈ E → a x = tangentialFDeriv (k + 1) E w x) :
    ∀ᵐ t : ℝ, IntegrableOn f (E ∩ w ⁻¹' {t}) μHE[k] ∧
      ∀ᵐ x ∂μHE[k], x ∈ E ∩ w ⁻¹' {t} → DensityZeroOutsideCones k (E ∩ w ⁻¹' {t}) x
        (Submodule.span ℝ (range (kernelFrame (τ x) (a x)))) := by
  have : IsFiniteMeasure (μHE[k + 1].restrict E) := isFiniteMeasure_restrict.2 hEfin
  have hwE : LocallyLipschitzOn E w := hw.locallyLipschitz.locallyLipschitzOn
  have hdim : k + 1 - finrank ℝ ℝ = k := by simp
  have hJm : AEStronglyMeasurable (tangentialCoareaJacobian (k + 1) E w)
      (μHE[k + 1].restrict E) :=
    (hwE.aemeasurable_tangentialCoareaJacobian hE hEm).aestronglyMeasurable
  have hJ : ∀ᵐ x ∂μHE[k + 1].restrict E, ‖tangentialCoareaJacobian (k + 1) E w x‖ ≤
      (K : ℝ) ^ finrank ℝ ℝ :=
    ((ae_restrict_iff'₀ hEm).2 ((hw.lipschitzOnWith (s := E)).ae_tangentialCoareaJacobian_le hE
      hEm)).mono fun x hx ↦ by rwa [Real.norm_of_nonneg (tangentialCoareaJacobian_nonneg _ _ _ _)]
  have hfib := hwE.ae_integrableOn_inter_preimage hE hEm (hf.bdd_smul _ hJm hJ)
  have hfin :=
    hwE.ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_countablyRectifiable_of_integrableOn
    hE hEm ((integrable_const _).mono' hJm hJ)
  have hnull := hwE.ae_nullMeasurableSet_inter_preimage hEm
  have htan := hwE.ae_isTangentPlaneField_inter_preimage hE hEm
  have hsurj := hwE.ae_ae_tangentialFDeriv_surjective_fiber hE hEm
  have hPt := hwE.ae_ae_mem_inter_preimage_of_ae volume (m := k) (by simp [add_comm]) hP
  have hat := hwE.ae_ae_mem_inter_preimage_of_ae volume (m := k) (by simp [add_comm]) haw
  rw [hdim] at hfib hfin hnull htan hsurj
  filter_upwards [hfib, hfin, hnull, htan, hsurj, hPt, hat] with t h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1, ?_⟩
  filter_upwards [isTangentPlaneField_iff.1 h4 _ subset_rfl h3 h2.ne, h5, h6, h7]
    with x hx hs hPx hax hxt
  rw [(hτo x hxt.1).span_range_kernelFrame
    (frameGradient_ne_zero_of_surjective (hτo x hxt.1) (hPx hxt) (hax hxt) (hs hxt)),
    ← hPx hxt, hax hxt]
  exact (hx hxt).densityZeroOutsideCones

end Local

section Global

variable {θ : V → ℤ} {τ : V → Fin (k + 1) → V} {u : V → ℝ}

/-- A measurable field that is almost everywhere the tangential derivative of `u` along the support
of the multiplicity in `Ω`, and along each piece of the support in an open subset of `Ω` on which
`u` agrees with a function `w`. The support has finite measure in each of the open sets `Wₘ` that
exhaust `Ω`, but its measure need not be finite near the frontier of `Ω`. -/
private theorem exists_measurable_tangentialFDeriv {S : Set V} (hS : CountablyRectifiable (k + 1) S)
    (hSm : MeasurableSet S) (hu : LocallyLipschitzOn (Ω : Set V) u) {W : ℕ → Set V}
    (hWo : ∀ m, IsOpen (W m)) (hWΩ : ⋃ m, W m = Ω) (hSW : ∀ m, μHE[k + 1] (S ∩ W m) ≠ ∞) :
    ∃ a : V → V →L[ℝ] ℝ, Measurable a ∧ ∀ (U : Set V) (w : V → ℝ), IsOpen U → U ⊆ Ω →
      EqOn u w U → ∀ᵐ x ∂μHE[k + 1], x ∈ S ∩ U → a x = tangentialFDeriv (k + 1) (S ∩ U) w x := by
  have hsub (m : ℕ) : W m ⊆ Ω := (subset_iUnion W m).trans_eq hWΩ
  have hEm : MeasurableSet (S ∩ (Ω : Set V)) := hSm.inter Ω.isOpen.measurableSet
  have ha : AEMeasurable (tangentialFDeriv (k + 1) (S ∩ Ω) u) (μHE[k + 1].restrict (S ∩ Ω)) := by
    rw [← hWΩ, inter_iUnion, aemeasurable_iUnion_iff]
    intro m
    have : IsFiniteMeasure (μHE[k + 1].restrict (S ∩ W m)) := isFiniteMeasure_restrict.2 (hSW m)
    have hm : MeasurableSet (S ∩ W m) := hSm.inter (hWo m).measurableSet
    refine ((hu.mono (inter_subset_right.trans (hsub m))).aemeasurable_tangentialFDeriv
      (hS.mono inter_subset_left) hm.nullMeasurableSet).congr
      ((ae_restrict_iff' hm).2 (.of_forall fun x hx ↦ tangentialFDeriv_congr_nhds_set ?_ u))
    rw [← inter_iUnion, hWΩ]
    filter_upwards [(hWo m).mem_nhds hx.2] with y hy
    simp [hy, hsub m hy]
  refine ⟨ha.mk _, ha.measurable_mk, fun U w hU hUΩ hw ↦ ?_⟩
  filter_upwards [(ae_restrict_iff' hEm).1 ha.ae_eq_mk] with x hx hxU
  rw [← hx ⟨hxU.1, hUΩ hxU.2⟩, ← tangentialFDeriv_congr_of_eqOn (hw.mono inter_subset_right) hxU]
  refine tangentialFDeriv_congr_nhds_set ?_ u
  filter_upwards [hU.mem_nhds hxU.2] with y hy
  simp [hy, hUΩ hy]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- A sign does not change the support of a multiplicity. -/
private theorem setOf_indicator_mul_ne_zero {ε : V → ℤ} (hε : ∀ x, |ε x| = 1) (A : Set V) :
    {x | A.indicator (fun x ↦ ε x * θ x) x ≠ 0} = {x | θ x ≠ 0} ∩ A := by
  ext x
  have hεx : ε x ≠ 0 := fun h0 ↦ by simpa [h0] using hε x
  by_cases hx : x ∈ A <;> simp [hx, hεx]

section Pieces

variable (hθm : Measurable θ) (hτ : Measurable τ)
  (hS : CountablyRectifiable (k + 1) {x | θ x ≠ 0})
  (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k + 1])
  (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
  (hc : ∀ᵐ x ∂μHE[k + 1], x ∈ Ω → θ x ≠ 0 →
    DensityZeroOutsideCones (k + 1) {x | θ x ≠ 0} x (Submodule.span ℝ (range (τ x))))
include hθm hτ hS hθ hτo hc

/-- Near a test form supported in an open set `U`, relatively compact in `Ω`, the frame current of
`(θ, τ)` is integration over the rectifiable set `{θ ≠ 0} ∩ U` of finite measure. -/
private theorem isFrameIntegral_frameCurrent {U C : Set V} (hU : IsOpen U) (hUC : U ⊆ C)
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) {φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)} (hφ : tsupport φ ⊆ U) :
    IsFrameIntegral (frameCurrent (fun x ↦ (θ x : ℝ)) τ) φ ({x | θ x ≠ 0} ∩ U)
      (fun x ↦ (θ x : ℝ)) τ := by
  have hE : CountablyRectifiable (k + 1) ({x | θ x ≠ 0} ∩ U) := hS.mono inter_subset_left
  have hEm : MeasurableSet ({x | θ x ≠ 0} ∩ U) :=
    (hθm (measurableSet_singleton 0).compl).inter hU.measurableSet
  obtain ⟨hfin, hint⟩ := measure_ne_top_and_integrableOn_inter hθ hUC hC hCΩ
  have hτE : ∀ x ∈ {x | θ x ≠ 0} ∩ U, Orthonormal ℝ (τ x) := fun x hx ↦ hτo x hx.1
  refine ⟨hE, hEm.nullMeasurableSet, hfin, hint, hτ, hτE,
    ae_approximateTangentPlane_inter_eq hE hEm.nullMeasurableSet hfin hτE
      (hc.mono fun x hx hxE ↦ (hx (hCΩ (hUC hxE.2)) hxE.1).mono inter_subset_left),
    fun ψ hψ ↦ ?_⟩
  rw [frameCurrent_apply hθ hτ fun x hx ↦ hτo x (by exact_mod_cast hx),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
  by_cases hθx : θ x = 0
  · simp [hθx]
  · have hψx : ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨hθx, hφ (hψ h)⟩
    simp [hψx]

/-- **The slices near an open set relatively compact in `Ω`.** On almost every level set in `U` the
multiplicity is integrable and the kernel frame spans the approximate tangent planes; and for a
test form supported in `U` almost every slice is an integral over the level set in `U`. -/
private theorem ae_piece (hT : IsLocallyNormal (frameCurrent (fun x ↦ (θ x : ℝ)) τ :
      𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ)) (hum : Measurable u)
    (hu : LocallyLipschitzOn (Ω : Set V) u) {a : V → V →L[ℝ] ℝ} {U C : Set V}
    (hU : IsOpen U) (hUC : U ⊆ C) (hC : IsCompact C) (hCΩ : C ⊆ Ω)
    (ha : ∀ w : V → ℝ, EqOn u w U → ∀ᵐ x ∂μHE[k + 1], x ∈ {x | θ x ≠ 0} ∩ U →
      a x = tangentialFDeriv (k + 1) ({x | θ x ≠ 0} ∩ U) w x) :
    (∀ᵐ t : ℝ, IntegrableOn (fun x ↦ (θ x : ℝ)) ({x | θ x ≠ 0} ∩ U ∩ u ⁻¹' {t}) μHE[k] ∧
      ∀ᵐ x ∂μHE[k], x ∈ {x | θ x ≠ 0} ∩ U ∩ u ⁻¹' {t} →
        DensityZeroOutsideCones k ({x | θ x ≠ 0} ∩ U ∩ u ⁻¹' {t}) x
          (Submodule.span ℝ (range (kernelFrame (τ x) (a x))))) ∧
    ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ), tsupport φ ⊆ U → ∀ᵐ t : ℝ,
      slice (frameCurrent (fun x ↦ (θ x : ℝ)) τ) u t φ =
        ∫ x in {x | θ x ≠ 0} ∩ U ∩ u ⁻¹' {t}, kernelFrameSign (τ x) (a x) * (θ x : ℝ) *
          φ x (kernelFrame (τ x) (a x)) ∂μHE[k] := by
  obtain ⟨K, hK⟩ := (hu.mono hCΩ).exists_lipschitzOnWith_of_compact hC
  obtain ⟨w, hw, hwu⟩ := hK.extend_real
  have hwU : EqOn u w U := hwu.mono hUC
  have hfibre (t : ℝ) : {x | θ x ≠ 0} ∩ U ∩ w ⁻¹' {t} = {x | θ x ≠ 0} ∩ U ∩ u ⁻¹' {t} :=
    (hwU.mono inter_subset_right).inter_preimage_eq {t} |>.symm
  have hframe {φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)} (hφ : tsupport φ ⊆ U) :=
    isFrameIntegral_frameCurrent hθm hτ hS hθ hτo hc hU hUC hC hCΩ hφ
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · have h0 := hframe (φ := 0) (by simp)
    simpa only [hfibre] using ae_integrableOn_and_densityZeroOutsideCones_fiber
      h0.countablyRectifiable h0.nullMeasurableSet h0.measure_ne_top h0.orthonormal
      h0.approximateTangentPlane_eq h0.integrableOn hw (ha w hwU)
  · filter_upwards [(hframe hφ).ae_slice_apply_eq hT hw (ha w hwU)] with t ht
    rw [slice_apply_congr _ hum hw.continuous.measurable (hwU.mono hφ), ht, hfibre]

end Pieces

/-- **Assembling a slice from its pieces.** If the multiplicity is integrable on the level set in
each of the open sets `Uₘ` that exhaust `Ω`, its restriction to the level set, with a sign, is
locally integrable on `Ω`. -/
private theorem locallyIntegrableOn_indicator_level (hθm : Measurable θ) (hum : Measurable u)
    {ε : V → ℤ} (hεm : Measurable ε) (hε : ∀ x, |ε x| = 1) {U : ℕ → Set V}
    (hUo : ∀ m, IsOpen (U m)) (hUsup : ∀ K : Set V, IsCompact K → K ⊆ Ω → ∃ m, K ⊆ U m) {t : ℝ}
    (hint : ∀ m, IntegrableOn (fun x ↦ (θ x : ℝ)) ({x | θ x ≠ 0} ∩ U m ∩ u ⁻¹' {t}) μHE[k]) :
    LocallyIntegrableOn
      (fun x ↦ ((((Ω : Set V) ∩ u ⁻¹' {t}).indicator (fun x ↦ ε x * θ x) x : ℤ) : ℝ))
      Ω μHE[k] := by
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK ↦ ?_
  obtain ⟨m, hm⟩ := hUsup K hK hKΩ
  have hcast : Measurable fun n : ℤ ↦ (n : ℝ) := measurable_from_top
  have hlevel : MeasurableSet (u ⁻¹' {t}) := hum (measurableSet_singleton t)
  have hAm : MeasurableSet ({x | θ x ≠ 0} ∩ U m ∩ u ⁻¹' {t}) :=
    ((hθm (measurableSet_singleton 0).compl).inter (hUo m).measurableSet).inter hlevel
  have hmeas : Measurable fun x ↦
      ((((Ω : Set V) ∩ u ⁻¹' {t}).indicator (fun x ↦ ε x * θ x) x : ℤ) : ℝ) :=
    hcast.comp ((hεm.mul hθm).indicator (Ω.isOpen.measurableSet.inter hlevel))
  refine ((integrable_indicator_iff hAm).2 (hint m)).norm.integrableOn.mono'
    hmeas.aestronglyMeasurable ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun x hxK ↦ ?_))
  have hεx : |(ε x : ℝ)| = 1 := by exact_mod_cast hε x
  by_cases hx : u x = t
  · by_cases hθx : θ x = 0
    · simp [indicator, hθx]
    · simp [indicator, hx, hθx, hm hxK, hKΩ hxK, hεx]
  · simp [indicator, hx]

/-- The value of the frame current of the assembled multiplicity on a test form supported in a piece
`U ⊆ Ω` is the integral over the level set in this piece. -/
private theorem frameCurrent_indicator_level_apply (hθm : Measurable θ) (hum : Measurable u)
    {ε : V → ℤ} {σ : V → Fin k → V} (hσm : Measurable σ)
    (hσo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (σ x)) {U : Set V} (hU : IsOpen U) (hUΩ : U ⊆ Ω) {t : ℝ}
    (hloc : LocallyIntegrableOn
      (fun x ↦ ((((Ω : Set V) ∩ u ⁻¹' {t}).indicator (fun x ↦ ε x * θ x) x : ℤ) : ℝ)) Ω μHE[k])
    {φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)} (hφ : tsupport φ ⊆ U) :
    frameCurrent (fun x ↦
        ((((Ω : Set V) ∩ u ⁻¹' {t}).indicator (fun x ↦ ε x * θ x) x : ℤ) : ℝ)) σ φ =
      ∫ x in {x | θ x ≠ 0} ∩ U ∩ u ⁻¹' {t}, ε x * (θ x : ℝ) * φ x (σ x) ∂μHE[k] := by
  have hSm : MeasurableSet {x | θ x ≠ 0} := hθm (measurableSet_singleton 0).compl
  rw [frameCurrent_apply hloc hσm fun x hx ↦ hσo x fun h0 ↦ hx (by simp [indicator, h0]),
    ← integral_indicator ((hSm.inter hU.measurableSet).inter (hum (measurableSet_singleton t)))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hθx : θ x = 0
  · simp [indicator, hθx]
  by_cases hxU : x ∈ U
  · have hxΩ : x ∈ Ω := hUΩ hxU
    by_cases hxt : u x = t <;> simp [indicator, hθx, hxU, hxΩ, hxt]
  · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hφ h)
    simp [indicator, hxU, hφx]

/-- **The slices of an integer-rectifiable current.** Let `T` be a locally normal
`(k + 1)`-current on `Ω` that is the frame current of an integer multiplicity `θ` and frame `τ` as
in `Distribution.IsIntegerRectifiable`, and let `u` be a measurable function, locally Lipschitz on
`Ω`. There are a measurable sign `ε` and a measurable frame `σ`, such that for almost every `t` the
slice `⟨T, u, t⟩` is the frame current of the multiplicity `ε θ` restricted to the level set
`Ω ∩ u⁻¹{t}` and the frame `σ`, and these satisfy the conditions of
`Distribution.IsIntegerRectifiable`. The vectors of `σ` are tangent to `T`. -/
theorem exists_slice_eq_frameCurrent (hθm : Measurable θ) (hτ : Measurable τ)
    (hS : CountablyRectifiable (k + 1) {x | θ x ≠ 0})
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k + 1])
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (hc : ∀ᵐ x ∂μHE[k + 1], x ∈ Ω → θ x ≠ 0 →
      DensityZeroOutsideCones (k + 1) {x | θ x ≠ 0} x (Submodule.span ℝ (range (τ x))))
    (hT : IsLocallyNormal (frameCurrent (fun x ↦ (θ x : ℝ)) τ :
      𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ))
    (hum : Measurable u) (hu : LocallyLipschitzOn (Ω : Set V) u) :
    ∃ (ε : V → ℤ) (σ : V → Fin k → V), Measurable ε ∧ (∀ x, |ε x| = 1) ∧ Measurable σ ∧
      (∀ x, θ x ≠ 0 → Orthonormal ℝ (σ x)) ∧ (∀ x j, σ x j ∈ Submodule.span ℝ (range (τ x))) ∧
      ∀ᵐ t : ℝ,
        CountablyRectifiable k ({x | θ x ≠ 0} ∩ ((Ω : Set V) ∩ u ⁻¹' {t})) ∧
        LocallyIntegrableOn
          (fun x ↦ ((((Ω : Set V) ∩ u ⁻¹' {t}).indicator (fun x ↦ ε x * θ x) x : ℤ) : ℝ))
          Ω μHE[k] ∧
        (∀ᵐ x ∂μHE[k], x ∈ {x | θ x ≠ 0} ∩ ((Ω : Set V) ∩ u ⁻¹' {t}) →
          DensityZeroOutsideCones k ({x | θ x ≠ 0} ∩ ((Ω : Set V) ∩ u ⁻¹' {t})) x
            (Submodule.span ℝ (range (σ x)))) ∧
        slice (frameCurrent (fun x ↦ (θ x : ℝ)) τ :
            𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) u t =
          frameCurrent (fun x ↦
            ((((Ω : Set V) ∩ u ⁻¹' {t}).indicator (fun x ↦ ε x * θ x) x : ℤ) : ℝ)) σ := by
  have hSm : MeasurableSet {x | θ x ≠ 0} := hθm (measurableSet_singleton 0).compl
  have := Ω.isOpen.locallyCompactSpace
  -- Exhaust `Ω` by open sets whose closures `C m` are compact subsets of `Ω`.
  obtain ⟨U, hUo, hC, hCΩ, hUmono, hUΩ⟩ := Ω.isOpen.exists_iUnion_isOpen_isCompact_closure
  have hUC (m : ℕ) : U m ⊆ closure (U m) := subset_closure
  have hUsup (K : Set V) (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ m, K ⊆ U m :=
    hK.elim_directed_cover U hUo (hKΩ.trans_eq hUΩ.symm) hUmono.directed_le
  obtain ⟨a, ham, ha⟩ := exists_measurable_tangentialFDeriv hS hSm hu hUo hUΩ fun m ↦
    (measure_ne_top_and_integrableOn_inter hθ (hUC m) (hC m) (hCΩ m)).1
  obtain ⟨D, hD, hDext⟩ :=
    exists_countable_forall_eq_imp_eq (Ω := Ω) (n := ⊤) (F := V [⋀^Fin k]→L[ℝ] ℝ)
  have hpiece (m : ℕ) := ae_piece hθm hτ hS hθ hτo hc hT hum hu (hUo m) (hUC m) (hC m)
    (hCΩ m) fun w hw ↦ ha (U m) w (hUo m) ((hUC m).trans (hCΩ m)) hw
  choose M hM using fun φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) ↦
    hUsup (tsupport φ) φ.hasCompactSupport φ.tsupport_subset
  have hrect := LocallyLipschitzOn.ae_countablyRectifiable_inter_preimage_of_countablyRectifiable
    volume (hu.mono (inter_subset_right (s := {x | θ x ≠ 0}))) (hS.mono inter_subset_left)
  rw [show k + 1 - finrank ℝ ℝ = k by simp] at hrect
  have hσo (x : V) (hx : θ x ≠ 0) := (hτo x hx).kernelFrame (a x)
  have hσm : Measurable fun x ↦ kernelFrame (τ x) (a x) := hτ.kernelFrame ham
  refine ⟨fun x ↦ kernelFrameSign (τ x) (a x), fun x ↦ kernelFrame (τ x) (a x),
    hτ.kernelFrameSign ham, fun x ↦ abs_kernelFrameSign _ _, hσm, hσo,
    fun x j ↦ kernelFrame_mem_span _ _ j, ?_⟩
  filter_upwards [ae_all_iff.2 fun m ↦ (hpiece m).1,
    (ae_ball_iff hD).2 fun φ _ ↦ (hpiece (M φ)).2 φ (hM φ), hrect] with t h1 h2 h3
  have hloc := locallyIntegrableOn_indicator_level (k := k) hθm hum (hτ.kernelFrameSign ham)
    (fun x ↦ abs_kernelFrameSign (τ x) (a x)) hUo hUsup fun m ↦ (h1 m).1
  have hinter (m : ℕ) : {x | θ x ≠ 0} ∩ ((Ω : Set V) ∩ u ⁻¹' {t}) ∩ U m =
      {x | θ x ≠ 0} ∩ U m ∩ u ⁻¹' {t} := by
    ext x
    have hx : x ∈ U m → x ∈ Ω := fun h ↦ hCΩ m (hUC m h)
    simp only [mem_inter_iff, SetLike.mem_coe]
    tauto
  refine ⟨by rwa [← inter_assoc], hloc, ?_, hDext _ _ fun φ hφ ↦ ?_⟩
  · -- Near a point of the level set, the support is that of one of the pieces.
    filter_upwards [ae_all_iff.2 fun m ↦ (h1 m).2] with x hx hxA
    obtain ⟨m, hm⟩ := hUsup {x} isCompact_singleton (singleton_subset_iff.2 hxA.2.1)
    rw [singleton_subset_iff] at hm
    obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 ((hUo m).mem_nhds hm)
    rw [← densityZeroOutsideCones_inter_iff hδ hδU, hinter]
    exact hx m ⟨⟨hxA.1, hm⟩, hxA.2.2⟩
  · rw [h2 φ hφ, frameCurrent_indicator_level_apply hθm hum hσm hσo (hUo (M φ))
      ((hUC _).trans (hCΩ _)) hloc (hM φ)]

/-- **Almost every slice of an integer-rectifiable current is integer-rectifiable.** Let `T` be a
locally normal, integer-rectifiable `(k + 1)`-current on `Ω` and let `u` be locally Lipschitz on
`Ω`. Then `⟨T, u, t⟩` is integer-rectifiable for almost every `t`. -/
theorem IsIntegerRectifiable.ae_isIntegerRectifiable_slice
    {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiable T)
    (hTn : IsLocallyNormal T) (hu : LocallyLipschitzOn (Ω : Set V) u) :
    ∀ᵐ t : ℝ, IsIntegerRectifiable (slice T u t) := by
  by_cases hum : Measurable u
  swap
  · simp [slice_of_not_measurable _ hum, isIntegerRectifiable_zero]
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, rfl⟩ := isIntegerRectifiable_iff.1 hT
  obtain ⟨ε, σ, hεm, hε, hσm, hσo, -, h⟩ :=
    exists_slice_eq_frameCurrent hθm hτ hS hθ hτo hc hTn hum hu
  filter_upwards [h] with t ⟨h1, h2, h3, h4⟩
  have hset := setOf_indicator_mul_ne_zero (θ := θ) hε ((Ω : Set V) ∩ u ⁻¹' {t})
  refine isIntegerRectifiable_iff.2 ⟨((Ω : Set V) ∩ u ⁻¹' {t}).indicator fun x ↦ ε x * θ x, σ,
    (hεm.mul hθm).indicator (Ω.isOpen.measurableSet.inter (hum (measurableSet_singleton t))), hσm,
    by rwa [hset], h2, fun x hx ↦ hσo x (hset.subset hx).1, ?_, h4⟩
  filter_upwards [h3] with x hx _ hxt
  rw [hset]
  exact hx (hset.subset hxt)

/-- **Almost every slice of a locally integral current is locally integral.** -/
theorem IsLocallyIntegral.ae_isLocallyIntegral_slice
    {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsLocallyIntegral T)
    (hu : LocallyLipschitzOn (Ω : Set V) u) : ∀ᵐ t : ℝ, IsLocallyIntegral (slice T u t) := by
  have h1 := (isLocallyIntegral_succ_iff.1 hT).1.ae_isIntegerRectifiable_slice hT.isLocallyNormal hu
  cases k with
  | zero => exact h1.mono fun t ht ↦ isLocallyIntegral_finZero_iff.2 ht
  | succ k =>
    have h2 := (isLocallyIntegral_succ_iff.1 hT).2.ae_isIntegerRectifiable_slice
      hT.comp_extDerivCLM.isLocallyNormal hu
    filter_upwards [h1, h2] with t ht₁ ht₂
    refine isLocallyIntegral_succ_iff.2 ⟨ht₁, ?_⟩
    rw [slice_comp_extDerivCLM]
    exact ht₂.neg

/-- **Almost every slice of an integral current by a Lipschitz function is an integral current.** -/
theorem IsIntegralCurrent.ae_isIntegralCurrent_slice
    {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrent T) {L : ℝ≥0}
    (hu : LipschitzOnWith L u Ω) : ∀ᵐ t : ℝ, IsIntegralCurrent (slice T u t) := by
  obtain ⟨hTi, hTn⟩ := isIntegralCurrent_iff.1 hT
  filter_upwards [hTi.ae_isLocallyIntegral_slice hu.locallyLipschitzOn,
    ae_isNormal_slice_of_lipschitzOnWith hTn hu] with t h1 h2
  exact isIntegralCurrent_iff.2 ⟨h1, h2⟩

/-- **Almost every slice of a compactly supported integral current is one.** Only local Lipschitz
bounds for `u` on `Ω` are needed. -/
theorem IsCompactlySupportedIntegralCurrent.ae_isCompactlySupportedIntegralCurrent_slice
    {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsCompactlySupportedIntegralCurrent T)
    (hu : LocallyLipschitzOn (Ω : Set V) u) :
    ∀ᵐ t : ℝ, IsCompactlySupportedIntegralCurrent (slice T u t) := by
  obtain ⟨hTi, hTc, hTΩ⟩ := isCompactlySupportedIntegralCurrent_iff.1 hT
  have hTl := (isIntegralCurrent_iff.1 hTi).1
  filter_upwards [hTl.ae_isLocallyIntegral_slice hu] with t ht
  have hsub := dsupport_slice_subset_dsupport T u t
  exact ht.isCompactlySupportedIntegralCurrent (hTc.of_isClosed_subset isClosed_dsupport hsub)
    (hsub.trans hTΩ)

end Global

/-! ### Sublevel restrictions -/

/-- A Borel restriction of an integer-rectifiable current is integer-rectifiable. -/
theorem IsIntegerRectifiable.massRestrict {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiable T) {A : Set Ω} (hA : MeasurableSet A) :
    IsIntegerRectifiable (Distribution.massRestrict T hA) := by
  obtain ⟨B, hB, rfl⟩ := hA
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, rfl⟩ := isIntegerRectifiable_iff.1 hT
  have hsub : {x | B.indicator θ x ≠ 0} ⊆ {x | θ x ≠ 0} := fun x hx ↦
    fun h0 ↦ hx (by simp [indicator, h0])
  have hcast : (fun x ↦ ((B.indicator θ x : ℤ) : ℝ)) = B.indicator fun x ↦ (θ x : ℝ) := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  refine isIntegerRectifiable_iff.2 ⟨B.indicator θ, τ, hθm.indicator hB, hτ, hS.mono hsub, ?_,
    fun x hx ↦ hτo x (hsub hx), ?_, ?_⟩
  · rw [hcast]
    exact (hθ.mono_set inter_subset_left).indicator_of_closure hB.nullMeasurableSet
  · filter_upwards [hc] with x hx hxΩ hxB
    exact (hx hxΩ (hsub hxB)).mono hsub
  · rw [hcast]
    exact massRestrict_frameCurrent hθ hτ (fun x hx ↦ hτo x (by exact_mod_cast hx)) hB

omit [FiniteDimensional ℝ V] in
/-- The boundary of a sublevel restriction is the slice plus the sublevel restriction of the
boundary: `∂(T ⌞ {u < t}) = ⟨T, u, t⟩ + (∂T) ⌞ {u < t}`. -/
theorem massRestrict_lt_comp_extDerivCLM (T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) {u : V → ℝ}
    (hu : Measurable u) (t : ℝ) :
    massRestrict T (measurableSet_lt (hu.comp measurable_subtypeVal) (measurable_const (a := t))) ∘L
        extDerivCLM =
      slice T u t + massRestrict (T ∘L extDerivCLM)
        (measurableSet_lt (hu.comp measurable_subtypeVal) (measurable_const (a := t))) := by
  ext φ
  simp [slice_apply T hu]

/-- **Almost every sublevel restriction of a locally integral current is locally integral.** For
almost every `t`, both `T ⌞ {u < t}` and its boundary are integer-rectifiable. -/
theorem IsLocallyIntegral.ae_isLocallyIntegral_massRestrict_lt
    {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsLocallyIntegral T) {u : V → ℝ}
    (hu : LocallyLipschitzOn (Ω : Set V) u) :
    ∀ᵐ t : ℝ, IsLocallyIntegral (massRestrict T (A := {x : Ω | u x < t})
      (measurableSet_lt hu.continuousOn.domRestrict.measurable measurable_const)) := by
  obtain ⟨hT₁, hT₂⟩ := isLocallyIntegral_succ_iff.1 hT
  -- Extend `u` by zero from `Ω`, to have a measurable function on `V`.
  have hv : EqOn ((Ω : Set V).indicator u) u Ω := eqOn_indicator
  have hvm : Measurable ((Ω : Set V).indicator u) := by
    classical
    rw [← piecewise_eq_indicator]
    exact hu.continuousOn.measurable_piecewise continuousOn_const Ω.isOpen.measurableSet
  have hvL : LocallyLipschitzOn (Ω : Set V) ((Ω : Set V).indicator u) := fun x hx ↦ by
    obtain ⟨K, s, hs, h⟩ := hu hx
    exact ⟨K, s ∩ Ω, inter_mem hs self_mem_nhdsWithin,
      (h.mono inter_subset_left).congr (hv.mono inter_subset_right)⟩
  have hset (t : ℝ) : {x : Ω | u x < t} = {x : Ω | (Ω : Set V).indicator u x < t} := by
    ext x
    simp
  simp only [hset]
  filter_upwards [hT₁.ae_isIntegerRectifiable_slice hT.isLocallyNormal hvL] with t ht
  refine isLocallyIntegral_succ_iff.2 ⟨hT₁.massRestrict _, ?_⟩
  rw [massRestrict_lt_comp_extDerivCLM T hvm t]
  exact ht.add (hT₂.massRestrict _)

end Distribution
