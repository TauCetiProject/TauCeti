/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Field
public import TauCeti.Geometry.MeasureTheory.Varifold.PlaneField
import TauCeti.Geometry.MeasureTheory.Rectifiable.EmbeddedSubmanifold
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The rectifiable varifold of a set and a multiplicity

Let `W` be an open subset of a Euclidean space `E`, let `S ⊆ E` be countably `k`-rectifiable and
`μHE[k]`-null-measurable, and let `θ : E → ℝ≥0∞` be a multiplicity. The varifold `v(S, θ)` on `W`,
`Euclidean.rectifiableVarifold k W S θ`, is the image of the measure `θ μHE[k]⌞S` on `W` under
`x ↦ (x, T_x S)`, where `T_x S` is the approximate tangent plane of `S`. Since `θ μHE[k]⌞S`, and
not `μHE[k]⌞S`, is the measure that is finite on compact sets, `T_x S` is the plane of a tangent
plane field in the sense of `TauCeti.IsTangentPlaneField`; the varifold does not depend on the
field (`Euclidean.rectifiableVarifold_eq_graphPlan`).

The set `S` is not required to be contained in `W`, nor `θ` to be positive: only the restriction of
`θ` to `S ∩ W` matters, up to null sets, and
`Euclidean.rectifiableVarifold_eq_iff` states that nothing else is lost: `v(S₁, θ₁) = v(S₂, θ₂)`
exactly when `θ₁`, extended by zero off `S₁`, and `θ₂`, extended by zero off `S₂`, agree almost
everywhere on `W`.

## Main declarations

* `Euclidean.rectifiableVarifold k W S θ`: the varifold `v(S, θ)` on `W`.
* `Euclidean.weight_rectifiableVarifold`: `‖v(S, θ)‖ = θ μHE[k]⌞(S ∩ W)`, and
  `Euclidean.rectifiableVarifold_univ`, its mass.
* `Euclidean.isFiniteMeasureOnCompacts_rectifiableVarifold_iff`: `v(S, θ)` is finite on compact sets
  exactly when `θ` is locally integrable on `S` in `W`.
* `Euclidean.rectifiableVarifold_eq_iff`: the almost everywhere uniqueness of the data.
* `Euclidean.rectifiableVarifold_eq_of_weight_eq`: `v(S, θ)` is determined by its weight.
* `Euclidean.restrict_rectifiableVarifold`: `v(S, θ)⌞A = v(S ∩ A, θ)`.
* `Euclidean.rectifiableVarifold_add_rectifiableVarifold`:
  `v(S₁, θ₁) + v(S₂, θ₂) = v(S₁ ∪ S₂, θ₁ + θ₂)`, the multiplicities being extended by zero.
* `Euclidean.rectifiableVarifold_add_left`: `v(S, θ₁ + θ₂) = v(S, θ₁) + v(S, θ₂)`.
* `Euclidean.eq_rectifiableVarifold_iff`: `V = v(S, θ)` exactly when the weights agree and `V` is
  carried by the tangent planes of `S`.
* `Euclidean.eq_rectifiableVarifold_of_immersions`: a varifold carried by the tangent planes of
  countably many immersed pieces is of the form `v(S, θ)`.
* `Euclidean.hasDensity_weight_rectifiableVarifold_const`: for a constant multiplicity `c`, the
  density of `‖v(S, c)‖` is `c` at every point of `S ∩ W` near which `S` is a submanifold.

The construction generalizes, to a multiplicity and to sets without local finiteness, the varifold
of a rectifiable set in Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/9345c162f51f890d33c595777a7136b9092dad5f/ForTauCeti/Geometry/MeasureTheory/Varifold/RectifiablePlane.lean).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §15 and §38.
-/

public section

noncomputable section

open MeasureTheory Measure Set TopologicalSpace TauCeti Filter
open scoped ENNReal Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

namespace Euclidean

variable {W : Opens E} {S S₁ S₂ A : Set E} {θ θ₁ θ₂ : E → ℝ≥0∞}

/-- If `E` has no `k`-planes, every countably `k`-rectifiable set is `μHE[k]`-null. -/
private theorem restrict_eq_zero_of_isEmpty (hE : IsEmpty (grassmannian ℝ E k))
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    (μHE[k] : Measure E).restrict S = 0 := by
  rw [Measure.restrict_eq_zero, measure_eq_zero_iff_ae_notMem]
  refine hS.ae_of_forall_finite hSm (p := fun _ ↦ False) fun A hA hAm hAfin ↦ ?_
  have : IsFiniteMeasure (μHE[k].restrict A) := isFiniteMeasure_restrict.2 hAfin
  filter_upwards [(hS.mono hA).ae_existsUnique_isApproximateTangentPlane hAm] with x hx hxA
  obtain ⟨U, hU, -⟩ := hx hxA
  exact hE.false ⟨U.starProjection, grassmannian.starProjection_mem hU.finrank_eq⟩

/-! ### The varifold -/

variable (k W S θ) in
/-- The varifold `v(S, θ)` on the open set `W` of a countably `k`-rectifiable null-measurable set
`S` with multiplicity `θ`: the image of `θ μHE[k]⌞S` on `W` under `x ↦ (x, T_x S)`, for a measurable
tangent plane field `T` of `S`. It is `0` when there is no such field, which for a rectifiable `S`
happens only when `E` has no `k`-planes. -/
def rectifiableVarifold : Measure (W × grassmannian ℝ E k) :=
  open scoped Classical in
  if h : ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range then
    graphPlan (h.choose ∘ Subtype.val)
      (((μHE[k].restrict S).withDensity θ).comap (Subtype.val : W → E))
  else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem ae_comap_withDensity {p : E → Prop} (hSm : NullMeasurableSet S μHE[k])
    (h : ∀ᵐ x ∂μHE[k], x ∈ S → p x) :
    ∀ᵐ x : W ∂((μHE[k].restrict S).withDensity θ).comap (Subtype.val : W → E), p x :=
  (ae_restrict_iff_subtype W.isOpen.measurableSet).1 <| ae_restrict_of_ae <|
    (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff'₀ hSm).2 h)

/-- **Independence of the tangent plane field.** The varifold `v(S, θ)` is the varifold over
`θ μHE[k]⌞S` of every measurable tangent plane field of `S`. -/
theorem rectifiableVarifold_eq_graphPlan (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {P : E → grassmannian ℝ E k} (hPm : Measurable P)
    (hP : IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range) :
    rectifiableVarifold k W S θ = graphPlan (P ∘ Subtype.val)
      (((μHE[k].restrict S).withDensity θ).comap (Subtype.val : W → E)) := by
  have h : ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range := ⟨P, hPm, hP⟩
  rw [rectifiableVarifold, dite_eq_left h]
  refine graphPlan_congr (ae_comap_withDensity (p := fun x ↦ h.choose x = P x) hSm ?_)
  exact (h.choose_spec.2.ae_eq hP hS hSm).mono fun x hx hxS ↦ grassmannian.ext_range (hx hxS)

/-- The varifold `v(S, θ)` is given by a measurable tangent plane field of `S`, or `μHE[k]⌞S`
vanishes. -/
private theorem rectifiableVarifold_cases (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    (∃ P : E → grassmannian ℝ E k, Measurable P ∧
      IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range) ∨
    (IsEmpty (grassmannian ℝ E k) ∧ (μHE[k] : Measure E).restrict S = 0) := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with hE | ⟨⟨P₀⟩⟩
  · exact .inr ⟨hE, restrict_eq_zero_of_isEmpty hE hS hSm⟩
  · exact .inl (hS.exists_measurable_isTangentPlaneField hSm P₀)

/-- The weight of `v(S, θ)` is `θ μHE[k]⌞(S ∩ W)`. -/
theorem weight_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    weight (rectifiableVarifold k W S θ) = (μHE[k].restrict (S ∩ W)).withDensity θ := by
  have hW := W.isOpen.measurableSet
  rw [inter_comm, ← Measure.restrict_restrict hW, ← restrict_withDensity hW]
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, h0⟩
  · rw [rectifiableVarifold_eq_graphPlan hS hSm hPm hP,
      weight_graphPlan (hPm.comp measurable_subtypeVal).aemeasurable]
    exact map_comap_subtypeVal hW _
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold k W S θ), h0]
    simp

/-- The mass of `v(S, θ)` is the integral of `θ` over `S ∩ W`. -/
theorem rectifiableVarifold_univ (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    rectifiableVarifold k W S θ univ = ∫⁻ x in S ∩ W, θ x ∂μHE[k] := by
  rw [← weight_univ, weight_rectifiableVarifold hS hSm, withDensity_apply _ .univ,
    Measure.restrict_univ]

/-- The varifold `v(S, θ)` is finite on compact sets exactly when `θ` is integrable on the
intersection of `S` with every compact subset of `W`. -/
theorem isFiniteMeasureOnCompacts_rectifiableVarifold_iff (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    IsFiniteMeasureOnCompacts (rectifiableVarifold k W S θ) ↔
      ∀ K, IsCompact K → K ⊆ W → ∫⁻ x in S ∩ K, θ x ∂μHE[k] ≠ ∞ := by
  have hw {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
      weight (rectifiableVarifold k W S θ) K = ∫⁻ x in S ∩ K, θ x ∂μHE[k] := by
    rw [weight_rectifiableVarifold hS hSm, withDensity_apply _ hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, inter_left_comm, inter_eq_left.2 hKW]
  refine ⟨fun h K hK hKW ↦ hw hK hKW ▸ (weight_lt_top_of_isCompact hK hKW).ne, fun h ↦ ⟨?_⟩⟩
  intro K hK
  have hK' : IsCompact (Subtype.val '' (Prod.fst '' K) : Set E) :=
    (hK.image continuous_fst).image continuous_subtypeVal
  have hKW : (Subtype.val '' (Prod.fst '' K) : Set E) ⊆ W := Subtype.coe_image_subset _ _
  refine (measure_mono (t := Prod.fst ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' (Prod.fst '' K))))
    fun p hp ↦ ⟨p.1, mem_image_of_mem _ hp, rfl⟩).trans_lt ?_
  rw [← weight_apply hK'.measurableSet, hw hK' hKW]
  exact (h _ hK' hKW).lt_top

/-- **Characterisation of `v(S, θ)`.** A varifold `V` is `v(S, θ)` exactly when it has the weight of
`v(S, θ)` and almost every pair `(x, Q)` for `V` has `Q` the tangent plane of `S` at `x`. -/
theorem eq_rectifiableVarifold_iff (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {P : E → grassmannian ℝ E k} (hPm : Measurable P)
    (hP : IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range)
    {V : Measure (W × grassmannian ℝ E k)} :
    V = rectifiableVarifold k W S θ ↔
      weight V = (μHE[k].restrict (S ∩ W)).withDensity θ ∧ ∀ᵐ p ∂V, p.2 = P p.1 := by
  have hPW : Measurable (P ∘ (Subtype.val : W → E)) := hPm.comp measurable_subtypeVal
  constructor
  · rintro rfl
    refine ⟨weight_rectifiableVarifold hS hSm, ?_⟩
    rw [rectifiableVarifold_eq_graphPlan hS hSm hPm hP]
    exact ae_snd_eq_graphPlan hPW.aemeasurable
  · rintro ⟨hw, hV⟩
    have hfst : V.fst = ((μHE[k].restrict S).withDensity θ).comap (Subtype.val : W → E) := by
      have he : MeasurableEmbedding (Subtype.val : W → E) := .subtypeVal W.isOpen.measurableSet
      rw [← he.comap_map V.fst, Measure.fst, ← weight_eq_map_map_fst, hw,
        ← weight_rectifiableVarifold hS hSm, rectifiableVarifold_eq_graphPlan hS hSm hPm hP,
        weight_graphPlan hPW.aemeasurable, he.comap_map]
    rw [eq_graphPlan_of_ae_snd_eq hPW.aemeasurable hV, hfst,
      rectifiableVarifold_eq_graphPlan hS hSm hPm hP]

/-! ### Almost everywhere uniqueness -/

/-- The varifold of a subset is that of the larger set with the multiplicity extended by zero. -/
theorem rectifiableVarifold_eq_indicator (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hS₁m : NullMeasurableSet S₁ μHE[k]) (h : S₁ ⊆ S) :
    rectifiableVarifold k W S₁ θ = rectifiableVarifold k W S (S₁.indicator θ) := by
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · rw [rectifiableVarifold_eq_graphPlan (hS.mono h) hS₁m hPm (hP.mono h),
      rectifiableVarifold_eq_graphPlan hS hSm hPm hP]
    have hS₁m' : NullMeasurableSet S₁ (μHE[k].restrict S) :=
      hS₁m.mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [withDensity_indicator₀ hS₁m', Measure.restrict_restrict₀ hS₁m', inter_eq_left.2 h]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold k W S₁ θ), Measure.eq_zero_of_isEmpty
      (rectifiableVarifold k W S _)]

/-- For a fixed set, the weight determines the multiplicity almost everywhere, and conversely. -/
private theorem weight_eq_iff_of_same (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S))
    (hθ₂ : AEMeasurable θ₂ (μHE[k].restrict S)) :
    weight (rectifiableVarifold k W S θ₁) = weight (rectifiableVarifold k W S θ₂) ↔
      ∀ᵐ x ∂μHE[k], x ∈ S ∩ W → θ₁ x = θ₂ x := by
  have hSWm : NullMeasurableSet (S ∩ W) μHE[k] := hSm.inter W.isOpen.measurableSet.nullMeasurableSet
  have := (hS.mono (inter_subset_left (t := (W : Set E)))).sigmaFinite_restrict
  have hle : μHE[k].restrict (S ∩ W) ≤ μHE[k].restrict S := Measure.restrict_mono_set _
    inter_subset_left
  rw [weight_rectifiableVarifold hS hSm, weight_rectifiableVarifold hS hSm,
    withDensity_eq_iff_of_sigmaFinite (hθ₁.mono_measure hle) (hθ₂.mono_measure hle),
    EventuallyEq, ae_restrict_iff'₀ hSWm]

/-- A varifold of the form `v(S, θ)` is determined by its weight: `v(S₁, θ₁) = v(S₂, θ₂)` as soon as
the two have the same weight. -/
theorem rectifiableVarifold_eq_of_weight_eq (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS₂ : CountablyRectifiable k S₂)
    (hS₂m : NullMeasurableSet S₂ μHE[k])
    (h : weight (rectifiableVarifold k W S₁ θ₁) = weight (rectifiableVarifold k W S₂ θ₂)) :
    rectifiableVarifold k W S₁ θ₁ = rectifiableVarifold k W S₂ θ₂ := by
  have hS := hS₁.union hS₂
  have hSm := hS₁m.union hS₂m
  rw [rectifiableVarifold_eq_indicator hS hSm hS₁m subset_union_left,
    rectifiableVarifold_eq_indicator hS hSm hS₂m subset_union_right] at h ⊢
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · refine (eq_rectifiableVarifold_iff hS hSm hPm hP).2 ⟨?_, ?_⟩
    · rw [h, weight_rectifiableVarifold hS hSm]
    · exact ((eq_rectifiableVarifold_iff hS hSm hPm hP).1 rfl).2
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold k W _ (S₁.indicator θ₁)),
      Measure.eq_zero_of_isEmpty (rectifiableVarifold k W _ (S₂.indicator θ₂))]

/-- **Almost everywhere uniqueness of the set and the multiplicity.** Two varifolds `v(S₁, θ₁)` and
`v(S₂, θ₂)` on `W` are equal exactly when the multiplicities, extended by zero off `S₁` and off
`S₂`, agree at almost every point of `W`. In particular `v(S, θ)` depends on `S` and `θ` only up to
null sets. -/
theorem rectifiableVarifold_eq_iff (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S₁))
    (hS₂ : CountablyRectifiable k S₂) (hS₂m : NullMeasurableSet S₂ μHE[k])
    (hθ₂ : AEMeasurable θ₂ (μHE[k].restrict S₂)) :
    rectifiableVarifold k W S₁ θ₁ = rectifiableVarifold k W S₂ θ₂ ↔
      ∀ᵐ x ∂μHE[k], x ∈ W → S₁.indicator θ₁ x = S₂.indicator θ₂ x := by
  have hS := hS₁.union hS₂
  have hSm := hS₁m.union hS₂m
  have hiff : rectifiableVarifold k W S₁ θ₁ = rectifiableVarifold k W S₂ θ₂ ↔
      weight (rectifiableVarifold k W S₁ θ₁) = weight (rectifiableVarifold k W S₂ θ₂) :=
    ⟨congrArg weight, rectifiableVarifold_eq_of_weight_eq hS₁ hS₁m hS₂ hS₂m⟩
  rw [hiff, rectifiableVarifold_eq_indicator hS hSm hS₁m subset_union_left,
    rectifiableVarifold_eq_indicator hS hSm hS₂m subset_union_right,
    weight_eq_iff_of_same hS hSm (((aemeasurable_indicator_iff₀ hS₁m).2 hθ₁).restrict)
      (((aemeasurable_indicator_iff₀ hS₂m).2 hθ₂).restrict)]
  refine eventually_congr (.of_forall fun x ↦ ⟨fun h hxW ↦ ?_, fun h hx ↦ h hx.2⟩)
  by_cases hx : x ∈ S₁ ∪ S₂
  · exact h ⟨hx, hxW⟩
  · rw [indicator_of_notMem fun h ↦ hx (.inl h), indicator_of_notMem fun h ↦ hx (.inr h)]

/-- If `S₁` and `S₂` differ by a null set and `θ₁ = θ₂` almost everywhere on `S₁ ∩ S₂`, then
`v(S₁, θ₁) = v(S₂, θ₂)`. -/
theorem rectifiableVarifold_congr (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S₁))
    (hS : S₁ =ᵐ[μHE[k]] S₂) (hθ : ∀ᵐ x ∂μHE[k], x ∈ S₁ ∩ S₂ → θ₁ x = θ₂ x) :
    rectifiableVarifold k W S₁ θ₁ = rectifiableVarifold k W S₂ θ₂ := by
  have hiff : ∀ᵐ x ∂μHE[k], (x ∈ S₁ ↔ x ∈ S₂) := hS.mem_iff
  have hS₂m := hS₁m.congr hS
  have hθ₂ : AEMeasurable θ₂ (μHE[k].restrict S₂) := by
    rw [← Measure.restrict_congr_set hS]
    refine hθ₁.congr ((ae_restrict_iff'₀ hS₁m).2 ?_)
    filter_upwards [hiff, hθ] with x hx hxθ hx₁ using hxθ ⟨hx₁, hx.1 hx₁⟩
  rw [rectifiableVarifold_eq_iff hS₁ hS₁m hθ₁ (hS₁.congr hS) hS₂m hθ₂]
  filter_upwards [hiff, hθ] with x hx hxθ _
  by_cases h : x ∈ S₁
  · rw [indicator_of_mem h, indicator_of_mem (hx.1 h), hxθ ⟨h, hx.1 h⟩]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' ↦ h (hx.2 h')]

/-! ### Restriction and sums -/

/-- The varifold of a null set is zero. -/
theorem rectifiableVarifold_eq_zero_of_null (hS : μHE[k] S = 0) :
    rectifiableVarifold k W S θ = 0 := by
  rw [← Measure.measure_univ_eq_zero,
    rectifiableVarifold_univ (.of_null hS) (.of_null hS),
    setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left hS)]

/-- **Restriction law**: `v(S, θ)⌞A = v(S ∩ A, θ)` for a measurable set `A`. -/
theorem restrict_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hA : MeasurableSet A) :
    (rectifiableVarifold k W S θ).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' A)) =
      rectifiableVarifold k W (S ∩ A) θ := by
  have hSA : CountablyRectifiable k (S ∩ A) := hS.mono inter_subset_left
  have hSAm : NullMeasurableSet (S ∩ A) μHE[k] := hSm.inter hA.nullMeasurableSet
  have he : MeasurableEmbedding (Subtype.val : W → E) := .subtypeVal W.isOpen.measurableSet
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · rw [rectifiableVarifold_eq_graphPlan hS hSm hPm hP,
      rectifiableVarifold_eq_graphPlan hSA hSAm hPm (hP.mono inter_subset_left),
      restrict_graphPlan (hPm.comp measurable_subtypeVal).aemeasurable
        (measurable_subtypeVal hA),
      ← he.comap_restrict,
      restrict_withDensity hA, Measure.restrict_restrict hA, inter_comm A S]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold k W S θ), Measure.eq_zero_of_isEmpty
      (rectifiableVarifold k W (S ∩ A) θ), Measure.restrict_zero]

/-- Restricting `v(S, θ)` to a smaller open set `W'` gives the varifold `v(S, θ)` on `W'`. -/
theorem restrictOpens_rectifiableVarifold {W' : Opens E} (h : W' ≤ W)
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    restrictOpens (rectifiableVarifold k W S θ) h = rectifiableVarifold k W' S θ := by
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · rw [rectifiableVarifold_eq_graphPlan hS hSm hPm hP,
      rectifiableVarifold_eq_graphPlan hS hSm hPm hP,
      restrictOpens_graphPlan h (hPm.comp measurable_subtypeVal).aemeasurable]
    -- The inclusion of `W'` in `E` is the composite of its inclusions in `W` and of `W` in `E`.
    exact congrArg (graphPlan (P ∘ Subtype.val)) <| Measure.comap_comap
      (W'.isOpen.measurableSet.measurableEmbedding_inclusion h).measurableSet_image'
      Subtype.val_injective
      (MeasurableEmbedding.subtypeVal W.isOpen.measurableSet).measurableSet_image' _
  · rw [Measure.eq_zero_of_isEmpty (restrictOpens _ h), Measure.eq_zero_of_isEmpty
      (rectifiableVarifold k W' S θ)]

/-- The varifold `v(S, θ)` is additive in the multiplicity. -/
theorem rectifiableVarifold_add_left (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S)) :
    rectifiableVarifold k W S (θ₁ + θ₂) =
      rectifiableVarifold k W S θ₁ + rectifiableVarifold k W S θ₂ := by
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · have hPW (μ : Measure W) : AEMeasurable (P ∘ Subtype.val) μ :=
      (hPm.comp measurable_subtypeVal).aemeasurable
    have hadd : (μHE[k].restrict S).withDensity (θ₁ + θ₂) =
        (μHE[k].restrict S).withDensity θ₁ + (μHE[k].restrict S).withDensity θ₂ := by
      ext B hB
      simp only [withDensity_apply _ hB, add_apply, Pi.add_apply]
      exact lintegral_add_left' hθ₁.restrict _
    simp only [rectifiableVarifold_eq_graphPlan hS hSm hPm hP]
    have he : MeasurableEmbedding (Subtype.val : W → E) := .subtypeVal W.isOpen.measurableSet
    rw [← graphPlan_add (hPW _) (hPW _), hadd, he.comap_add]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold k W S _), Measure.eq_zero_of_isEmpty
      (_ + _)]

/-- **Sum law**: `v(S₁, θ₁) + v(S₂, θ₂) = v(S₁ ∪ S₂, θ₁ + θ₂)`, where the multiplicities are
extended by zero off `S₁` and off `S₂`. -/
theorem rectifiableVarifold_add_rectifiableVarifold (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hθ₁ : AEMeasurable θ₁ (μHE[k].restrict S₁))
    (hS₂ : CountablyRectifiable k S₂) (hS₂m : NullMeasurableSet S₂ μHE[k]) :
    rectifiableVarifold k W S₁ θ₁ + rectifiableVarifold k W S₂ θ₂ =
      rectifiableVarifold k W (S₁ ∪ S₂) (S₁.indicator θ₁ + S₂.indicator θ₂) := by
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
    rectifiableVarifold k W (S₁ ∪ S₂) θ =
      rectifiableVarifold k W S₁ θ + rectifiableVarifold k W S₂ θ := by
  have hθ₁ : AEMeasurable θ (μHE[k].restrict S₁) :=
    hθ.mono_measure (Measure.restrict_mono_set _ subset_union_left)
  rw [rectifiableVarifold_add_rectifiableVarifold hS₁ hS₁m hθ₁ hS₂ hS₂m]
  refine rectifiableVarifold_congr (hS₁.union hS₂) (hS₁m.union hS₂m) hθ .rfl ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx hxS
  rcases hxS.1 with hx₁ | hx₂
  · simp [hx₁, show x ∉ S₂ from fun hx₂ ↦ hx ⟨hx₁, hx₂⟩]
  · simp [hx₂, show x ∉ S₁ from fun hx₁ ↦ hx ⟨hx₁, hx₂⟩]

/-- Scaling the multiplicity scales the varifold. -/
theorem rectifiableVarifold_smul (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    rectifiableVarifold k W S (c • θ) = c • rectifiableVarifold k W S θ := by
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · simp only [rectifiableVarifold_eq_graphPlan hS hSm hPm hP]
    rw [withDensity_smul' _ _ hc, Measure.comap_smul,
      graphPlan_smul _ (hPm.comp measurable_subtypeVal).aemeasurable]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold k W S (c • θ)), Measure.eq_zero_of_isEmpty
      (c • _)]

/-- Scaling an almost everywhere measurable multiplicity by any `c`, finite or not, scales the
varifold. -/
theorem rectifiableVarifold_smul_of_aemeasurable (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S)) (c : ℝ≥0∞) :
    rectifiableVarifold k W S (c • θ) = c • rectifiableVarifold k W S θ := by
  rcases rectifiableVarifold_cases hS hSm with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · simp only [rectifiableVarifold_eq_graphPlan hS hSm hPm hP]
    rw [withDensity_congr_ae (hθ.ae_eq_mk.const_smul c), withDensity_smul c hθ.measurable_mk,
      withDensity_congr_ae hθ.ae_eq_mk.symm, Measure.comap_smul,
      graphPlan_smul _ (hPm.comp measurable_subtypeVal).aemeasurable]
  · rw [Measure.eq_zero_of_isEmpty (rectifiableVarifold k W S (c • θ)), Measure.eq_zero_of_isEmpty
      (c • _)]

/-! ### Varifolds of immersed pieces -/

/-- **Rectifiable varifolds from immersed pieces.** Let `f j` be countably many immersions of
measurable sets `U j ⊆ ℝ^k` and let `S` be the union of their images. If the weight of `V` is
`θ μHE[k]⌞S` and `V`-almost every `(x, Q)` has `Q` the range of the derivative of some `f j` within
`U j` at some point over `x`, then `V = v(S, θ)`. No choice of the piece `j` enters the conclusion,
because the tangent planes of two pieces agree at almost every common point. -/
theorem eq_rectifiableVarifold_of_immersions {ι : Type*} [Countable ι]
    {V : Measure (W × grassmannian ℝ E k)} {f : ι → EuclideanSpace ℝ (Fin k) → E}
    {f' : ι → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] E}
    {U : ι → Set (EuclideanSpace ℝ (Fin k))} (hU : ∀ j, MeasurableSet (U j))
    (hd : ∀ j, ∀ t ∈ U j, HasFDerivWithinAt (f j) (f' j t) (U j) t)
    (hi : ∀ j, ∀ t ∈ U j, Function.Injective (f' j t))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ)
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ t ∈ U j, f j t = p.1 ∧
      (p.2 : E →L[ℝ] E).range = (f' j t).range) :
    V = rectifiableVarifold k W (⋃ j, f j '' U j) θ := by
  have hS : CountablyRectifiable k (⋃ j, f j '' U j) :=
    .iUnion fun j ↦ .of_hasFDerivWithinAt (hd j)
  have hSm : MeasurableSet (⋃ j, f j '' U j) :=
    .iUnion fun j ↦ measurableSet_image_of_injective_fderiv (hU j) (hd j) (hi j)
  rcases rectifiableVarifold_cases hS hSm.nullMeasurableSet with ⟨P, hPm, hP⟩ | ⟨hE, -⟩
  · refine (eq_rectifiableVarifold_iff hS hSm.nullMeasurableSet hPm hP).2 ⟨?_, ?_⟩
    · -- The weight does not charge the complement of `W`.
      have hW := W.isOpen.measurableSet
      rw [inter_comm, ← Measure.restrict_restrict hW, ← restrict_withDensity hW, ← hw,
        Measure.restrict_eq_self_of_ae_mem (s := (W : Set E)) (mem_ae_iff.2 weight_compl_opens)]
    · have htan := ae_all_iff.2 fun j ↦ hP.ae_eq_range_fderiv (hU j) (hd j) (hi j)
        (subset_iUnion (fun j ↦ f j '' U j) j)
      have hac : weight V ≪ μHE[k] := hw ▸ (withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous
      have htanV : ∀ᵐ p ∂V, ∀ j, ∀ t ∈ U j, f j t = p.1 →
          (P p.1 : E →L[ℝ] E).range = (f' j t).range :=
        ae_of_ae_weight (hac.ae_le htan)
      filter_upwards [hV, htanV] with p ⟨j, t, ht, htp, hpt⟩ hp
      exact grassmannian.ext_range (hpt.trans (hp j t ht htp).symm)
  · rw [Measure.eq_zero_of_isEmpty V, Measure.eq_zero_of_isEmpty (rectifiableVarifold k W _ θ)]

/-! ### Submanifolds with a constant multiplicity -/

/-- **The density at a submanifold point, for a constant multiplicity.** The weight of `v(S, c)`,
for a constant `c ∈ [0, ∞]`, has density `c` at every point `x ∈ S ∩ W` near which `S` is a `C^r`
embedded `k`-submanifold with `r ≥ 1`. -/
theorem hasDensity_weight_rectifiableVarifold_const (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {r : WithTop ℕ∞} {x : E}
    (hx : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) (hxS : x ∈ S) (hxW : x ∈ W)
    (c : ℝ≥0∞) : (weight (rectifiableVarifold k W S fun _ ↦ c)).HasDensity k x c := by
  rw [weight_rectifiableVarifold hS hSm, withDensity_const, inter_comm,
    ← Measure.restrict_restrict W.isOpen.measurableSet, ← Measure.restrict_smul,
    hasDensity_restrict_iff (W.isOpen.mem_nhds hxW)]
  simpa using (hx.hasDensity_euclideanHausdorffMeasure_restrict hr hxS).smul_measure
    (c := c) (.inl one_ne_zero)

end Euclidean
