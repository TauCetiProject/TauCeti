/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.GrassmannBundle
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Exhaustion
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The rectifiable varifold of a subset of a Riemannian manifold and a multiplicity

Let `M` be a second countable Riemannian manifold without boundary, with its Riemannian distance,
let `S ⊆ M` be countably `k`-rectifiable and `μHE[k]`-null-measurable, and let `θ : M → ℝ≥0∞` be a
multiplicity. The varifold `v(S, θ)`, `TauCeti.grassmannBundle.rectifiableVarifold I k S θ`, is the
image of the measure `θ μHE[k]⌞S` under `x ↦ (x, T_x S)`, a measure on the Grassmann bundle
`G_k(TM)`. The planes `T_x S` are those of a measurable tangent plane field of `S`, in the sense of
`TauCeti.Manifold.IsTangentPlaneField`; the varifold does not depend on the field
(`TauCeti.grassmannBundle.rectifiableVarifold_eq_map`). In a `C¹` chart `e` with values in a
Euclidean space the differential of `e` carries them to the approximate tangent planes of `e(S)`
(`TauCeti.grassmannBundle.ae_map_mfderiv_range_rectifiableVarifold`), whatever the chart.

As in the Euclidean case (`Euclidean.rectifiableVarifold`), neither local finiteness of `θ μHE[k]⌞S`
nor positivity of `θ` is required. For an almost everywhere measurable `θ`, `v(S, θ)` determines
`θ`, extended by zero off `S`, up to null sets
(`TauCeti.grassmannBundle.rectifiableVarifold_eq_iff`). Its weight is `θ μHE[k]⌞S`
(`TauCeti.grassmannBundle.weight_rectifiableVarifold`), and it is the only varifold with this weight
almost all of whose planes are tangent planes of `S`
(`TauCeti.grassmannBundle.eq_rectifiableVarifold_iff`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §15 and §38.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Measure Module Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {k : ℕ} {S S₁ S₂ A : Set M} {θ θ₁ θ₂ : M → ℝ≥0∞}

/-! ### The varifold -/

variable (I k S θ) in
/-- The varifold `v(S, θ)` on `M` of a countably `k`-rectifiable null-measurable set `S` with
multiplicity `θ`: the image of `θ μHE[k]⌞S` under `x ↦ (x, T_x S)`, for a tangent plane field `T` of
`S` that is a measurable section of the Grassmann bundle. It is `0` when there is no such field. If
`M` is second countable and without boundary and `k ≤ dim M`, then every countably `k`-rectifiable
null-measurable `S` has one
(`TauCeti.CountablyRectifiable.exists_measurable_isTangentPlaneField_grassmannBundle`), and the
varifold does not depend on its choice (`TauCeti.grassmannBundle.rectifiableVarifold_eq_map`). -/
def rectifiableVarifold : Measure (grassmannBundle E (TangentSpace I : M → Type _) k) :=
  open scoped Classical in
  if h : ∃ P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k,
      (Measurable fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x)) ∧
        Manifold.IsTangentPlaneField I k S
          fun x ↦ (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range then
    ((μHE[k].restrict S).withDensity θ).map
      fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (h.choose x)
  else 0

/-- The varifold of a null set is zero. -/
theorem rectifiableVarifold_eq_zero_of_null (hS : μHE[k] S = 0) :
    rectifiableVarifold I k S θ = 0 := by
  rw [rectifiableVarifold, Measure.restrict_eq_zero.2 hS, withDensity_zero_left]
  split_ifs
  · exact Measure.map_zero _
  · rfl

/-! ### Linearity in the multiplicity

For a fixed set `S`, which need not be rectifiable, `v(S, θ)` is linear in `θ`, as long as the
multiplicities are almost everywhere measurable on `S`. -/

/-- The varifold `v(S, θ)` is additive in the multiplicity, if the first summand is almost
everywhere measurable on `S`. -/
theorem rectifiableVarifold_add_left (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S)) :
    rectifiableVarifold I k S (θ₁ + θ₂) =
      rectifiableVarifold I k S θ₁ + rectifiableVarifold I k S θ₂ := by
  simp only [rectifiableVarifold]
  split_ifs with h
  · rw [withDensity_add_left₀ hθ₁, Measure.map_add _ _ h.choose_spec.1]
  · rw [add_zero]

/-- Scaling the multiplicity by a finite constant scales the varifold. -/
theorem rectifiableVarifold_smul {c : ℝ≥0∞} (hc : c ≠ ∞) :
    rectifiableVarifold I k S (c • θ) = c • rectifiableVarifold I k S θ := by
  simp only [rectifiableVarifold]
  split_ifs with h
  · rw [withDensity_smul' _ _ hc, Measure.map_smul _ h.choose_spec.1.aemeasurable]
  · rw [smul_zero]

/-- Scaling a multiplicity that is almost everywhere measurable on `S` by any `c`, finite or not,
scales the varifold. -/
theorem rectifiableVarifold_smul_of_aemeasurable (hθ : AEMeasurable θ (μHE[k].restrict S))
    (c : ℝ≥0∞) : rectifiableVarifold I k S (c • θ) = c • rectifiableVarifold I k S θ := by
  simp only [rectifiableVarifold]
  split_ifs with h
  · rw [withDensity_congr_ae (hθ.ae_eq_mk.const_smul c), withDensity_smul c hθ.measurable_mk,
      withDensity_congr_ae hθ.ae_eq_mk.symm, Measure.map_smul _ h.choose_spec.1.aemeasurable]
  · rw [smul_zero]

/-! ### Bound for the weight -/

/-- The weight of `v(S, θ)` is at most `θ μHE[k]⌞S`, for every set `S`. For a countably
`k`-rectifiable null-measurable `S` in a second countable manifold without boundary the two are
equal (`TauCeti.grassmannBundle.weight_rectifiableVarifold`). -/
theorem weight_rectifiableVarifold_le :
    weight (rectifiableVarifold I k S θ) ≤ (μHE[k].restrict S).withDensity θ := by
  rw [rectifiableVarifold]
  split_ifs with h
  · rw [weight_def, Measure.map_map measurable_proj h.choose_spec.1]
    simp only [Function.comp_def, proj_fiberIncl]
    exact Measure.map_id.le
  · rw [weight_zero]
    exact Measure.zero_le _

/-! ### Independence of the tangent plane field, and the weight

From here on `M` is second countable and without boundary, and the sets `S` are countably
`k`-rectifiable and null-measurable. -/

variable [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SecondCountableTopology M] [I.Boundaryless]

/-- **Independence of the tangent plane field.** The varifold `v(S, θ)` is the image of `θ μHE[k]⌞S`
under `x ↦ (x, P x)` for every measurable tangent plane field `P` of a countably `k`-rectifiable
null-measurable set `S`. -/
theorem rectifiableVarifold_eq_map (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k])
    {P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k}
    (hPm : Measurable fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x))
    (hP : Manifold.IsTangentPlaneField I k S
      fun x ↦ (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range) :
    rectifiableVarifold I k S θ = ((μHE[k].restrict S).withDensity θ).map
      fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x) := by
  have h : ∃ P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k,
      (Measurable fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x)) ∧
        Manifold.IsTangentPlaneField I k S
          fun x ↦ (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range := ⟨P, hPm, hP⟩
  rw [rectifiableVarifold, dite_eq_left h]
  refine Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_iff'₀ hSm).2 ?_))
  exact (h.choose_spec.2.ae_eq hP hS hSm).mono fun x hx hxS ↦
    congrArg _ (Euclidean.grassmannian.ext_range (hx hxS))

variable (I) in
/-- The varifold `v(S, θ)` is given by a measurable tangent plane field of `S`, or there are no
`k`-planes and `μHE[k]⌞S` vanishes. -/
private theorem rectifiableVarifold_cases (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    (∃ P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k,
      (Measurable fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x)) ∧
        Manifold.IsTangentPlaneField I k S
          fun x ↦ (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range) ∨
    (IsEmpty (grassmannBundle E (TangentSpace I : M → Type _) k) ∧
      (μHE[k] : Measure M).restrict S = 0) := by
  rcases le_or_gt k (finrank ℝ E) with hk | hk
  · exact .inl (hS.exists_measurable_isTangentPlaneField_grassmannBundle I hSm hk)
  refine .inr ⟨isEmpty_iff.2 fun p ↦ ?_, ?_⟩
  · have h : finrank ℝ (p.val.snd.range : Submodule ℝ E) = k :=
      Euclidean.grassmannian.finrank_range (mem_grassmannBundle.1 p.property)
    exact hk.not_ge (h ▸ Submodule.finrank_le _)
  · obtain ⟨T, hT⟩ := Manifold.exists_isTangentPlaneField I hS hSm
    rw [Measure.restrict_eq_zero, measure_eq_zero_iff_ae_notMem]
    refine (hT.ae_finrank_eq hS hSm).mono fun x hx hxS ↦ hk.not_ge ?_
    -- The tangent space at `x` is `E`.
    let P : Submodule ℝ E := T x
    exact (hx hxS).symm.trans_le P.finrank_le

/-- The weight of `v(S, θ)` is `θ μHE[k]⌞S`, for a countably `k`-rectifiable null-measurable `S`. -/
theorem weight_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    weight (rectifiableVarifold I k S θ) = (μHE[k].restrict S).withDensity θ := by
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, h0⟩
  · rw [rectifiableVarifold_eq_map hS hSm hPm hP, weight_def, Measure.map_map measurable_proj hPm]
    simp only [Function.comp_def, proj_fiberIncl]
    exact Measure.map_id
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S θ), h0]
    simp

/-- The mass of `v(S, θ)` is the integral of `θ` over `S`, for a countably `k`-rectifiable
null-measurable `S`. -/
theorem rectifiableVarifold_univ (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    rectifiableVarifold I k S θ univ = ∫⁻ x in S, θ x ∂μHE[k] := by
  rw [← weight_univ, weight_rectifiableVarifold hS hSm, withDensity_apply _ .univ,
    Measure.restrict_univ]

/-- For a countably `k`-rectifiable null-measurable `S`, the varifold `v(S, θ)` is finite on compact
sets exactly when `θ` has finite integral over the intersection of `S` with every compact set. -/
theorem isFiniteMeasureOnCompacts_rectifiableVarifold_iff (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    IsFiniteMeasureOnCompacts (rectifiableVarifold I k S θ) ↔
      ∀ K, IsCompact K → ∫⁻ x in S ∩ K, θ x ∂μHE[k] ≠ ∞ := by
  have hw {K : Set M} (hK : IsCompact K) :
      weight (rectifiableVarifold I k S θ) K = ∫⁻ x in S ∩ K, θ x ∂μHE[k] := by
    rw [weight_rectifiableVarifold hS hSm, withDensity_apply _ hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, inter_comm]
  refine ⟨fun h K hK ↦ hw hK ▸ hK.measure_lt_top.ne, fun h ↦ ⟨fun K hK ↦ ?_⟩⟩
  have hK' := hK.image continuous_proj
  refine (measure_mono (subset_preimage_image proj K)).trans_lt ?_
  rw [← weight_apply hK'.measurableSet, hw hK']
  exact (h _ hK').lt_top

/-- Let `S` be countably `k`-rectifiable and null-measurable. If `θ` is almost everywhere measurable
on `S` and `v(S, θ)` is finite on compact sets, then `θ` is finite at almost every point of `S`. -/
theorem ae_lt_top_of_isFiniteMeasureOnCompacts (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S))
    [IsFiniteMeasureOnCompacts (rectifiableVarifold I k S θ)] :
    ∀ᵐ x ∂μHE[k], x ∈ S → θ x < ∞ := by
  have hfin := (isFiniteMeasureOnCompacts_rectifiableVarifold_iff hS hSm).1 ‹_›
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have h := isSigmaCompact_univ.ae_restrict_inter_lt_top hθ fun K hK _ ↦ hfin K hK
  rwa [inter_univ, ae_restrict_iff'₀ hSm] at h

/-- **Characterisation of `v(S, θ)`.** Let `T` be a tangent plane field of a countably
`k`-rectifiable null-measurable set `S`. A varifold `V` is
`v(S, θ)` exactly when it has the weight of `v(S, θ)` and the plane of `V`-almost every point of the
Grassmann bundle is the plane of `T` at its base point. -/
theorem eq_rectifiableVarifold_iff (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {T : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hT : Manifold.IsTangentPlaneField I k S T)
    {V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)} :
    V = rectifiableVarifold I k S θ ↔ weight V = (μHE[k].restrict S).withDensity θ ∧
      ∀ᵐ p ∂V, p.val.snd.range = T p.val.proj := by
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, h0⟩
  · -- For a varifold with the weight of `v(S, θ)` the two fields agree at almost every base point.
    have hPT (hw : weight V = (μHE[k].restrict S).withDensity θ) : ∀ᵐ p ∂V,
        T p.val.proj = (P p.val.proj : TangentSpace I p.val.proj →L[ℝ] _).range := by
      have h : ∀ᵐ x ∂weight V, T x = (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range :=
        hw ▸ (withDensity_absolutelyContinuous _ _).ae_le
          ((ae_restrict_iff'₀ hSm).2 (hT.ae_eq hP hS hSm))
      exact ae_proj_of_ae_weight h
    constructor
    · rintro rfl
      refine ⟨weight_rectifiableVarifold hS hSm, ?_⟩
      have h := hPT (weight_rectifiableVarifold hS hSm)
      have h' : ∀ᵐ p ∂rectifiableVarifold I k S θ,
          p = fiberIncl E (TangentSpace I : M → Type _) k (proj p) (P (proj p)) := by
        rw [rectifiableVarifold_eq_map hS hSm hPm hP]
        have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
        refine (ae_map_iff hPm.aemeasurable (measurableSet_eq_fun measurable_id
          (hPm.comp measurable_proj))).2 (.of_forall fun x ↦ ?_)
        exact (congrArg (fun y ↦ fiberIncl E (TangentSpace I : M → Type _) k y (P y))
          (proj_fiberIncl x (P x))).symm
      filter_upwards [h, h'] with p hp hp'
      rw [hp]
      exact eq_fiberIncl_iff_range_eq.1 hp'
    · rintro ⟨hw, hV⟩
      have h : id =ᵐ[V] (fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x)) ∘ proj := by
        filter_upwards [hV, hPT hw] with p hp hp'
        exact eq_fiberIncl_iff_range_eq.2 (hp.trans hp')
      rw [rectifiableVarifold_eq_map hS hSm hPm hP, ← hw, weight_def,
        Measure.map_map hPm measurable_proj, ← Measure.map_congr h, Measure.map_id]
  · have hV := Measure.eq_zero_of_isEmpty V
    refine ⟨fun _ ↦ ⟨by rw [hV, h0]; simp, .of_forall fun p ↦ hE.elim p⟩, fun _ ↦ ?_⟩
    rw [hV, Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S θ)]

/-- The planes of `v(S, θ)` are almost everywhere those of any tangent plane field of `S`, for a
countably `k`-rectifiable null-measurable `S`. -/
theorem ae_range_eq_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {T : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hT : Manifold.IsTangentPlaneField I k S T) :
    ∀ᵐ p ∂rectifiableVarifold I k S θ, p.val.snd.range = T p.val.proj :=
  ((eq_rectifiableVarifold_iff hS hSm hT).1 rfl).2

/-- **The planes of `v(S, θ)` in a chart.** Let `e` be a `C¹` chart of `M` with values in a
Euclidean space `V`, let `S` be countably `k`-rectifiable and null-measurable, and let `T'` be a
field of approximate tangent planes of the image under `e` of the part of `S` in the chart. Almost
everywhere over the domain of `e`, the differential of `e` maps the planes of `v(S, θ)` onto those
of `T'`. -/
theorem ae_map_mfderiv_range_rectifiableVarifold {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {e : OpenPartialHomeomorph M V} (he : ContMDiffOn I 𝓘(ℝ, V) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, V) I 1 e.symm e.target) (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {T' : V → Submodule ℝ V}
    (hT' : TauCeti.IsTangentPlaneField k (e '' (S ∩ e.source)) T') :
    ∀ᵐ p ∂rectifiableVarifold I k S θ, p.val.proj ∈ e.source →
      p.val.snd.range.map (mfderiv I 𝓘(ℝ, V) e p.val.proj).toLinearMap = T' (e p.val.proj) := by
  have hd : e.MDifferentiable I 𝓘(ℝ, V) :=
    ⟨he.mdifferentiableOn one_ne_zero, he'.mdifferentiableOn one_ne_zero⟩
  have hSe : NullMeasurableSet (S ∩ e.source) μHE[k] :=
    hSm.inter e.open_source.measurableSet.nullMeasurableSet
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, -, hP⟩ | ⟨hE, -⟩
  · -- The preimage of `T'` under the differential of `e` is a tangent plane field of `S`.
    let T (x : M) : Submodule ℝ (TangentSpace I x) :=
      (T' (e x)).comap (mfderiv I 𝓘(ℝ, V) e x).toLinearMap
    have hTe (x) (hx : x ∈ S ∩ e.source) :
        T' (e x) = (T x).map (mfderiv I 𝓘(ℝ, V) e x).toLinearMap :=
      (Submodule.map_comap_eq_of_surjective (hd.mfderiv_surjective hx.2) _).symm
    have hT := (Manifold.isTangentPlaneField_iff_chart he he' (hS.mono inter_subset_left)
      inter_subset_right hTe).2 hT'
    have hae := hT.ae_eq_of_mem_inter hP (hS.mono inter_subset_left) hSe hSm
    have hw : weight (rectifiableVarifold I k S θ) ≪ μHE[k].restrict S := by
      rw [weight_rectifiableVarifold hS hSm]
      exact withDensity_absolutelyContinuous _ _
    have h₁ : ∀ᵐ x ∂weight (rectifiableVarifold I k S θ), x ∈ e.source →
        T x = (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range :=
      hw.ae_le ((ae_restrict_iff'₀ hSm).2 (hae.mono fun x hx hxS hxe ↦ hx ⟨hxS, hxe⟩ hxS))
    filter_upwards [ae_range_eq_rectifiableVarifold hS hSm hP, ae_proj_of_ae_weight h₁]
      with p hp hp' hpe
    rw [hp, ← hp' hpe]
    exact Submodule.map_comap_eq_of_surjective (hd.mfderiv_surjective hpe) _
  · exact .of_forall fun p ↦ hE.elim p

/-! ### Almost everywhere uniqueness -/

/-- The varifold of a null-measurable subset of a countably `k`-rectifiable null-measurable set is
that of the larger set with the multiplicity extended by zero. -/
theorem rectifiableVarifold_eq_indicator (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hS₁m : NullMeasurableSet S₁ μHE[k]) (h : S₁ ⊆ S) :
    rectifiableVarifold I k S₁ θ = rectifiableVarifold I k S (S₁.indicator θ) := by
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · rw [rectifiableVarifold_eq_map (hS.mono h) hS₁m hPm (hP.mono h),
      rectifiableVarifold_eq_map hS hSm hPm hP]
    have hS₁m' : NullMeasurableSet S₁ (μHE[k].restrict S) :=
      hS₁m.mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [withDensity_indicator₀ hS₁m', Measure.restrict_restrict₀ hS₁m', inter_eq_left.2 h]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S₁ θ), Measure.eq_zero_of_isEmpty
      (rectifiableVarifold I k S _)]

/-- For a fixed set, the weight determines the multiplicity almost everywhere, and conversely. -/
private theorem weight_eq_iff_of_same (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S))
    (hθ₂ : AEMeasurable θ₂ (μHE[k].restrict S)) :
    weight (rectifiableVarifold I k S θ₁) = weight (rectifiableVarifold I k S θ₂) ↔
      ∀ᵐ x ∂μHE[k], x ∈ S → θ₁ x = θ₂ x := by
  have := hS.sigmaFinite_restrict
  rw [weight_rectifiableVarifold hS hSm, weight_rectifiableVarifold hS hSm,
    withDensity_eq_iff_of_sigmaFinite hθ₁ hθ₂, EventuallyEq, ae_restrict_iff'₀ hSm]

/-- A varifold `v(S, θ)` of a countably `k`-rectifiable null-measurable set is determined by its
weight: `v(S₁, θ₁) = v(S₂, θ₂)` as soon as the two have the same weight. -/
theorem rectifiableVarifold_eq_of_weight_eq (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS₂ : CountablyRectifiable k S₂)
    (hS₂m : NullMeasurableSet S₂ μHE[k])
    (h : weight (rectifiableVarifold I k S₁ θ₁) = weight (rectifiableVarifold I k S₂ θ₂)) :
    rectifiableVarifold I k S₁ θ₁ = rectifiableVarifold I k S₂ θ₂ := by
  have hS := hS₁.union hS₂
  have hSm := hS₁m.union hS₂m
  rw [rectifiableVarifold_eq_indicator hS hSm hS₁m subset_union_left,
    rectifiableVarifold_eq_indicator hS hSm hS₂m subset_union_right] at h ⊢
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, -, hP⟩ | ⟨hE, -⟩
  · exact (eq_rectifiableVarifold_iff hS hSm hP).2
      ⟨h.trans (weight_rectifiableVarifold hS hSm), ae_range_eq_rectifiableVarifold hS hSm hP⟩
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k _ (S₁.indicator θ₁)),
      Measure.eq_zero_of_isEmpty (rectifiableVarifold I k _ (S₂.indicator θ₂))]

/-- **Almost everywhere uniqueness of the set and the multiplicity.** Let `S₁` and `S₂` be countably
`k`-rectifiable and null-measurable, and let `θ₁` and `θ₂` be almost everywhere measurable on them.
Then `v(S₁, θ₁)` and `v(S₂, θ₂)` are equal exactly when the multiplicities, extended by zero off
`S₁` and off `S₂`, agree almost everywhere. -/
theorem rectifiableVarifold_eq_iff (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S₁))
    (hS₂ : CountablyRectifiable k S₂) (hS₂m : NullMeasurableSet S₂ μHE[k])
    (hθ₂ : AEMeasurable θ₂ (μHE[k].restrict S₂)) :
    rectifiableVarifold I k S₁ θ₁ = rectifiableVarifold I k S₂ θ₂ ↔
      S₁.indicator θ₁ =ᵐ[μHE[k]] S₂.indicator θ₂ := by
  have hS := hS₁.union hS₂
  have hSm := hS₁m.union hS₂m
  have hiff : rectifiableVarifold I k S₁ θ₁ = rectifiableVarifold I k S₂ θ₂ ↔
      weight (rectifiableVarifold I k S₁ θ₁) = weight (rectifiableVarifold I k S₂ θ₂) :=
    ⟨congrArg weight, rectifiableVarifold_eq_of_weight_eq hS₁ hS₁m hS₂ hS₂m⟩
  rw [hiff, rectifiableVarifold_eq_indicator hS hSm hS₁m subset_union_left,
    rectifiableVarifold_eq_indicator hS hSm hS₂m subset_union_right,
    weight_eq_iff_of_same hS hSm (((aemeasurable_indicator_iff₀ hS₁m).2 hθ₁).restrict)
      (((aemeasurable_indicator_iff₀ hS₂m).2 hθ₂).restrict)]
  refine eventually_congr (.of_forall fun x ↦ ⟨fun h ↦ ?_, fun h _ ↦ h⟩)
  by_cases hx : x ∈ S₁ ∪ S₂
  · exact h hx
  · rw [indicator_of_notMem fun h ↦ hx (.inl h), indicator_of_notMem fun h ↦ hx (.inr h)]

/-- If `S₁` is countably `k`-rectifiable and null-measurable, `S₂` differs from it by a null set and
`θ₁ = θ₂` almost everywhere on `S₁ ∩ S₂`, then `v(S₁, θ₁) = v(S₂, θ₂)`. The multiplicities need not
be measurable. -/
theorem rectifiableVarifold_congr (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS : S₁ =ᵐ[μHE[k]] S₂)
    (hθ : ∀ᵐ x ∂μHE[k], x ∈ S₁ ∩ S₂ → θ₁ x = θ₂ x) :
    rectifiableVarifold I k S₁ θ₁ = rectifiableVarifold I k S₂ θ₂ := by
  have hθ' : θ₁ =ᵐ[μHE[k].restrict S₁] θ₂ := (ae_restrict_iff'₀ hS₁m).2 <| by
    filter_upwards [hθ, hS.mem_iff] with x hx hxS hx₁ using hx ⟨hx₁, hxS.1 hx₁⟩
  rcases rectifiableVarifold_cases I hS₁ hS₁m with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · rw [rectifiableVarifold_eq_map hS₁ hS₁m hPm hP, rectifiableVarifold_eq_map (hS₁.congr hS)
      (hS₁m.congr hS) hPm (hP.mono_ae (hS.mem_iff.mono fun _ h ↦ h.2)),
      ← Measure.restrict_congr_set hS, withDensity_congr_ae hθ']
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S₁ θ₁), Measure.eq_zero_of_isEmpty
      (rectifiableVarifold I k S₂ θ₂)]

/-! ### Restriction and sums -/

/-- **Restriction law**: `v(S, θ)⌞A = v(S ∩ A, θ)` for a countably `k`-rectifiable null-measurable
set `S` and a measurable set `A`. -/
theorem restrict_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hA : MeasurableSet A) :
    (rectifiableVarifold I k S θ).restrict (proj ⁻¹' A) = rectifiableVarifold I k (S ∩ A) θ := by
  have hSA : CountablyRectifiable k (S ∩ A) := hS.mono inter_subset_left
  have hSAm : NullMeasurableSet (S ∩ A) μHE[k] := hSm.inter hA.nullMeasurableSet
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · rw [rectifiableVarifold_eq_map hS hSm hPm hP,
      rectifiableVarifold_eq_map hSA hSAm hPm (hP.mono inter_subset_left),
      Measure.restrict_map hPm (measurable_proj hA), preimage_preimage]
    simp only [proj_fiberIncl, preimage_id']
    rw [restrict_withDensity hA, Measure.restrict_restrict hA, inter_comm A S]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S θ), Measure.eq_zero_of_isEmpty
      (rectifiableVarifold I k (S ∩ A) θ), Measure.restrict_zero]

/-- **Sum law**: `v(S₁, θ₁) + v(S₂, θ₂) = v(S₁ ∪ S₂, θ₁ + θ₂)`, where the multiplicities are
extended by zero off `S₁` and off `S₂`. The sets are countably `k`-rectifiable and null-measurable,
and `θ₁` is almost everywhere measurable on `S₁`. -/
theorem rectifiableVarifold_add_rectifiableVarifold (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S₁))
    (hS₂ : CountablyRectifiable k S₂) (hS₂m : NullMeasurableSet S₂ μHE[k]) :
    rectifiableVarifold I k S₁ θ₁ + rectifiableVarifold I k S₂ θ₂ =
      rectifiableVarifold I k (S₁ ∪ S₂) (S₁.indicator θ₁ + S₂.indicator θ₂) := by
  have hS := hS₁.union hS₂
  have hSm := hS₁m.union hS₂m
  rw [rectifiableVarifold_add_left (((aemeasurable_indicator_iff₀ hS₁m).2 hθ₁).restrict),
    ← rectifiableVarifold_eq_indicator hS hSm hS₁m subset_union_left,
    ← rectifiableVarifold_eq_indicator hS hSm hS₂m subset_union_right]

/-- If `S₁` and `S₂` are countably `k`-rectifiable and null-measurable and `S₁ ∩ S₂` is a null set,
then `v(S₁ ∪ S₂, θ) = v(S₁, θ) + v(S₂, θ)`. The multiplicity need not be measurable. -/
theorem rectifiableVarifold_union (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS₂ : CountablyRectifiable k S₂)
    (hS₂m : NullMeasurableSet S₂ μHE[k]) (h : μHE[k] (S₁ ∩ S₂) = 0) :
    rectifiableVarifold I k (S₁ ∪ S₂) θ =
      rectifiableVarifold I k S₁ θ + rectifiableVarifold I k S₂ θ := by
  rcases rectifiableVarifold_cases I (hS₁.union hS₂) (hS₁m.union hS₂m) with
    ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · rw [rectifiableVarifold_eq_map (hS₁.union hS₂) (hS₁m.union hS₂m) hPm hP,
      rectifiableVarifold_eq_map hS₁ hS₁m hPm (hP.mono subset_union_left),
      rectifiableVarifold_eq_map hS₂ hS₂m hPm (hP.mono subset_union_right),
      Measure.restrict_union₀ h hS₂m, withDensity_add_measure, Measure.map_add _ _ hPm]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k (S₁ ∪ S₂) θ),
      Measure.eq_zero_of_isEmpty (_ + _)]

end TauCeti.grassmannBundle
