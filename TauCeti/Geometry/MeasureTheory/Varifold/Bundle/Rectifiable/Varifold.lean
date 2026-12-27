/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.GrassmannBundle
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
nor positivity of `θ` is required, and `v(S, θ)` determines `θ`, extended by zero off `S`, up to
null sets.

## Main declarations

* `TauCeti.grassmannBundle.rectifiableVarifold I k S θ`: the varifold `v(S, θ)` on `M`.
* `TauCeti.grassmannBundle.weight_rectifiableVarifold`: `‖v(S, θ)‖ = θ μHE[k]⌞S`, and
  `TauCeti.grassmannBundle.rectifiableVarifold_univ`, its mass.
* `TauCeti.grassmannBundle.isFiniteMeasureOnCompacts_rectifiableVarifold_iff`: `v(S, θ)` is finite
  on compact sets exactly when `θ` is locally integrable on `S`.
* `TauCeti.grassmannBundle.eq_rectifiableVarifold_iff`: `v(S, θ)` is the varifold with weight
  `θ μHE[k]⌞S` almost all of whose planes are tangent planes of `S`.
* `TauCeti.grassmannBundle.rectifiableVarifold_eq_iff`: the almost everywhere uniqueness of the
  data.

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
`S` that is a measurable section of the Grassmann bundle. It is `0` when there is no such field,
which for a rectifiable `S` happens only when `k > dim M`. -/
def rectifiableVarifold : Measure (grassmannBundle E (TangentSpace I : M → Type _) k) :=
  open scoped Classical in
  if h : ∃ P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k,
      (Measurable fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x)) ∧
        Manifold.IsTangentPlaneField I k S
          fun x ↦ (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range then
    ((μHE[k].restrict S).withDensity θ).map
      fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (h.choose x)
  else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- A point of the Grassmann bundle is determined by its base point and the range of its plane. -/
private theorem eq_fiberIncl_of_range_eq [∀ x : M, CompleteSpace (TangentSpace I x)]
    {p : grassmannBundle E (TangentSpace I : M → Type _) k}
    {P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k}
    (h : p.val.snd.range =
      (P p.val.proj : TangentSpace I p.val.proj →L[ℝ] TangentSpace I p.val.proj).range) :
    p = fiberIncl E (TangentSpace I : M → Type _) k (proj p) (P (proj p)) := by
  refine Eq.trans ?_
    (congrArg (fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x)) (proj_apply p).symm)
  obtain ⟨⟨x, Q⟩, hQ⟩ := p
  refine Subtype.ext ((congrArg (TotalSpace.mk x) (congrArg Subtype.val
    (Euclidean.grassmannian.ext_range (P := ⟨Q, mem_grassmannBundle.1 hQ⟩) (Q := P x) h))).trans
      (coe_fiberIncl_apply x (P x)).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- The converse of `eq_fiberIncl_of_range_eq`. -/
private theorem range_snd_of_eq_fiberIncl [∀ x : M, CompleteSpace (TangentSpace I x)]
    {p : grassmannBundle E (TangentSpace I : M → Type _) k}
    {P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k}
    (h : p = fiberIncl E (TangentSpace I : M → Type _) k (proj p) (P (proj p))) :
    p.val.snd.range =
      (P p.val.proj : TangentSpace I p.val.proj →L[ℝ] TangentSpace I p.val.proj).range := by
  generalize proj p = x at h
  subst h
  rw [coe_fiberIncl_apply]

variable [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SecondCountableTopology M] [I.Boundaryless]

/-- **Independence of the tangent plane field.** The varifold `v(S, θ)` is the image of `θ μHE[k]⌞S`
under `x ↦ (x, P x)` for every measurable tangent plane field `P` of `S`. -/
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

/-- The varifold `v(S, θ)` is given by a measurable tangent plane field of `S`, or there are no
`k`-planes and `μHE[k]⌞S` vanishes. -/
private theorem rectifiableVarifold_cases (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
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
  · obtain ⟨t, U, f, -, hf, -, hnull⟩ := Manifold.exists_immersed_cover I hS hSm
    rw [Measure.restrict_eq_zero]
    refine measure_mono_null (t := S \ ⋃ i, f i '' U i) (fun x hx ↦ ⟨hx, fun h ↦ ?_⟩) hnull
    obtain ⟨i, u, hu, -⟩ := mem_iUnion.1 h
    let D : EuclideanSpace ℝ (Fin k) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f i) u
    have h := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) (hf i u hu).2
    exact hk.not_ge (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k) ▸ h)

/-- The weight of `v(S, θ)` is `θ μHE[k]⌞S`. -/
theorem weight_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    weight (rectifiableVarifold I k S θ) = (μHE[k].restrict S).withDensity θ := by
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, h0⟩
  · rw [rectifiableVarifold_eq_map hS hSm hPm hP, weight_def, Measure.map_map measurable_proj hPm]
    simp only [Function.comp_def, proj_fiberIncl]
    exact Measure.map_id
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S θ), h0]
    simp

/-- The mass of `v(S, θ)` is the integral of `θ` over `S`. -/
theorem rectifiableVarifold_univ (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    rectifiableVarifold I k S θ univ = ∫⁻ x in S, θ x ∂μHE[k] := by
  rw [← weight_univ, weight_rectifiableVarifold hS hSm, withDensity_apply _ .univ,
    Measure.restrict_univ]

/-- The varifold `v(S, θ)` is finite on compact sets exactly when `θ` is integrable on the
intersection of `S` with every compact set. -/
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

/-- A multiplicity whose varifold is finite on compact sets is finite almost everywhere. -/
theorem ae_lt_top_of_isFiniteMeasureOnCompacts (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S))
    [IsFiniteMeasureOnCompacts (rectifiableVarifold I k S θ)] :
    ∀ᵐ x ∂μHE[k], x ∈ S → θ x < ∞ := by
  have hfin := (isFiniteMeasureOnCompacts_rectifiableVarifold_iff hS hSm).1 ‹_›
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hpiece (n : ℕ) : ∀ᵐ x ∂μHE[k], x ∈ S ∩ compactCovering M n → θ x < ∞ :=
    (ae_restrict_iff'₀ (hSm.inter
      (isCompact_compactCovering M n).measurableSet.nullMeasurableSet)).1 <|
      ae_lt_top' (hθ.mono_measure (Measure.restrict_mono_set _ inter_subset_left))
        (hfin _ (isCompact_compactCovering M n))
  filter_upwards [ae_all_iff.2 hpiece] with x hx hxS
  obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_compactCovering M ▸ mem_univ x)
  exact hx n ⟨hxS, hn⟩

/-- **Characterisation of `v(S, θ)`.** Let `T` be a tangent plane field of `S`. A varifold `V` is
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
      filter_upwards [ae_of_ae_map measurable_proj.aemeasurable (weight_def V ▸ h)] with p hp
      rwa [proj_apply] at hp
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
      exact range_snd_of_eq_fiberIncl hp'
    · rintro ⟨hw, hV⟩
      have h : id =ᵐ[V] (fun x ↦ fiberIncl E (TangentSpace I : M → Type _) k x (P x)) ∘ proj := by
        filter_upwards [hV, hPT hw] with p hp hp'
        exact eq_fiberIncl_of_range_eq (hp.trans hp')
      rw [rectifiableVarifold_eq_map hS hSm hPm hP, ← hw, weight_def,
        Measure.map_map hPm measurable_proj, ← Measure.map_congr h, Measure.map_id]
  · have hV := Measure.eq_zero_of_isEmpty V
    refine ⟨fun _ ↦ ⟨by rw [hV, h0]; simp, .of_forall fun p ↦ hE.elim p⟩, fun _ ↦ ?_⟩
    rw [hV, Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S θ)]

/-- The planes of `v(S, θ)` are almost everywhere those of any tangent plane field of `S`. -/
theorem ae_range_eq_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {T : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hT : Manifold.IsTangentPlaneField I k S T) :
    ∀ᵐ p ∂rectifiableVarifold I k S θ, p.val.snd.range = T p.val.proj :=
  ((eq_rectifiableVarifold_iff hS hSm hT).1 rfl).2

/-- **The planes of `v(S, θ)` in a chart.** Let `e` be a `C¹` chart of `M` with values in a
Euclidean space `V`, and let `T'` be a field of approximate tangent planes of the part of `e(S)`
in the chart. Almost everywhere over the domain of `e`, the differential of `e` maps the planes of
`v(S, θ)` onto those of `T'`. -/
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
    filter_upwards [ae_range_eq_rectifiableVarifold hS hSm hP,
      ae_of_ae_map measurable_proj.aemeasurable (weight_def (rectifiableVarifold I k S θ) ▸ h₁)]
      with p hp hp' hpe
    rw [proj_apply] at hp'
    rw [hp, ← hp' hpe]
    exact Submodule.map_comap_eq_of_surjective (hd.mfderiv_surjective hpe) _
  · exact .of_forall fun p ↦ hE.elim p

/-! ### Almost everywhere uniqueness -/

/-- The varifold of a subset is that of the larger set with the multiplicity extended by zero. -/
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

/-- A varifold of the form `v(S, θ)` is determined by its weight: `v(S₁, θ₁) = v(S₂, θ₂)` as soon as
the two have the same weight. -/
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

/-- **Almost everywhere uniqueness of the set and the multiplicity.** Two varifolds `v(S₁, θ₁)` and
`v(S₂, θ₂)` are equal exactly when the multiplicities, extended by zero off `S₁` and off `S₂`, agree
almost everywhere. In particular `v(S, θ)` depends on `S` and `θ` only up to null sets. -/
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

/-- If `S₁` and `S₂` differ by a null set and `θ₁ = θ₂` almost everywhere on `S₁ ∩ S₂`, then
`v(S₁, θ₁) = v(S₂, θ₂)`. -/
theorem rectifiableVarifold_congr (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S₁))
    (hS : S₁ =ᵐ[μHE[k]] S₂) (hθ : ∀ᵐ x ∂μHE[k], x ∈ S₁ ∩ S₂ → θ₁ x = θ₂ x) :
    rectifiableVarifold I k S₁ θ₁ = rectifiableVarifold I k S₂ θ₂ := by
  have hiff : ∀ᵐ x ∂μHE[k], (x ∈ S₁ ↔ x ∈ S₂) := hS.mem_iff
  have hS₂m := hS₁m.congr hS
  have hθ₂ : AEMeasurable θ₂ (μHE[k].restrict S₂) := by
    rw [← Measure.restrict_congr_set hS]
    refine hθ₁.congr ((ae_restrict_iff'₀ hS₁m).2 ?_)
    filter_upwards [hiff, hθ] with x hx hxθ hx₁ using hxθ ⟨hx₁, hx.1 hx₁⟩
  rw [rectifiableVarifold_eq_iff hS₁ hS₁m hθ₁ (hS₁.congr hS) hS₂m hθ₂]
  filter_upwards [hiff, hθ] with x hx hxθ
  by_cases h : x ∈ S₁
  · rw [indicator_of_mem h, indicator_of_mem (hx.1 h), hxθ ⟨h, hx.1 h⟩]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' ↦ h (hx.2 h')]

/-! ### Restriction and sums -/

/-- The varifold of a null set is zero. -/
theorem rectifiableVarifold_eq_zero_of_null (hS : μHE[k] S = 0) :
    rectifiableVarifold I k S θ = 0 := by
  rw [← Measure.measure_univ_eq_zero, rectifiableVarifold_univ (.of_null hS) (.of_null hS),
    setLIntegral_measure_zero _ _ hS]

/-- **Restriction law**: `v(S, θ)⌞A = v(S ∩ A, θ)` for a measurable set `A`. -/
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

/-- The varifold `v(S, θ)` is additive in the multiplicity. -/
theorem rectifiableVarifold_add_left (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S)) :
    rectifiableVarifold I k S (θ₁ + θ₂) =
      rectifiableVarifold I k S θ₁ + rectifiableVarifold I k S θ₂ := by
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · have hadd : (μHE[k].restrict S).withDensity (θ₁ + θ₂) =
        (μHE[k].restrict S).withDensity θ₁ + (μHE[k].restrict S).withDensity θ₂ := by
      ext B hB
      simp only [withDensity_apply _ hB, add_apply, Pi.add_apply]
      exact lintegral_add_left' hθ₁.restrict _
    simp only [rectifiableVarifold_eq_map hS hSm hPm hP]
    rw [hadd, Measure.map_add _ _ hPm]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S _), Measure.eq_zero_of_isEmpty
      (_ + _)]

/-- **Sum law**: `v(S₁, θ₁) + v(S₂, θ₂) = v(S₁ ∪ S₂, θ₁ + θ₂)`, where the multiplicities are
extended by zero off `S₁` and off `S₂`. -/
theorem rectifiableVarifold_add_rectifiableVarifold (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S₁))
    (hS₂ : CountablyRectifiable k S₂) (hS₂m : NullMeasurableSet S₂ μHE[k]) :
    rectifiableVarifold I k S₁ θ₁ + rectifiableVarifold I k S₂ θ₂ =
      rectifiableVarifold I k (S₁ ∪ S₂) (S₁.indicator θ₁ + S₂.indicator θ₂) := by
  have hS := hS₁.union hS₂
  have hSm := hS₁m.union hS₂m
  rw [rectifiableVarifold_add_left hS hSm (((aemeasurable_indicator_iff₀ hS₁m).2 hθ₁).restrict),
    ← rectifiableVarifold_eq_indicator hS hSm hS₁m subset_union_left,
    ← rectifiableVarifold_eq_indicator hS hSm hS₂m subset_union_right]

/-- If `S₁ ∩ S₂` is a null set then `v(S₁ ∪ S₂, θ) = v(S₁, θ) + v(S₂, θ)`. -/
theorem rectifiableVarifold_union (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS₂ : CountablyRectifiable k S₂)
    (hS₂m : NullMeasurableSet S₂ μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict (S₁ ∪ S₂)))
    (h : μHE[k] (S₁ ∩ S₂) = 0) :
    rectifiableVarifold I k (S₁ ∪ S₂) θ =
      rectifiableVarifold I k S₁ θ + rectifiableVarifold I k S₂ θ := by
  have hθ₁ : AEMeasurable θ (μHE[k].restrict S₁) :=
    hθ.mono_measure (Measure.restrict_mono_set _ subset_union_left)
  rw [rectifiableVarifold_add_rectifiableVarifold hS₁ hS₁m hθ₁ hS₂ hS₂m]
  refine rectifiableVarifold_congr (hS₁.union hS₂) (hS₁m.union hS₂m) hθ .rfl ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx hxS
  rcases hxS.1 with hx₁ | hx₂
  · simp [hx₁, show x ∉ S₂ from fun hx₂ ↦ hx ⟨hx₁, hx₂⟩]
  · simp [hx₂, show x ∉ S₁ from fun hx₁ ↦ hx ⟨hx₁, hx₂⟩]

/-- Scaling the multiplicity by a finite constant scales the varifold. -/
theorem rectifiableVarifold_smul (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    rectifiableVarifold I k S (c • θ) = c • rectifiableVarifold I k S θ := by
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · simp only [rectifiableVarifold_eq_map hS hSm hPm hP]
    rw [withDensity_smul' _ _ hc, Measure.map_smul _ hPm.aemeasurable]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S (c • θ)), Measure.eq_zero_of_isEmpty
      (c • _)]

/-- Scaling an almost everywhere measurable multiplicity by any `c`, finite or not, scales the
varifold. -/
theorem rectifiableVarifold_smul_of_aemeasurable (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S)) (c : ℝ≥0∞) :
    rectifiableVarifold I k S (c • θ) = c • rectifiableVarifold I k S θ := by
  rcases rectifiableVarifold_cases I hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · simp only [rectifiableVarifold_eq_map hS hSm hPm hP]
    rw [withDensity_congr_ae (hθ.ae_eq_mk.const_smul c), withDensity_smul c hθ.measurable_mk,
      withDensity_congr_ae hθ.ae_eq_mk.symm, Measure.map_smul _ hPm.aemeasurable]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold I k S (c • θ)), Measure.eq_zero_of_isEmpty
      (c • _)]

end TauCeti.grassmannBundle
