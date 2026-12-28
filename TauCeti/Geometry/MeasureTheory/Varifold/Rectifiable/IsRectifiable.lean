/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition

/-!
# Rectifiable and integral Euclidean varifolds

A `k`-varifold `V` on an open subset `W` of a Euclidean space is *rectifiable*
(`Euclidean.IsRectifiable`) when it is `v(S, θ)` for a countably `k`-rectifiable null-measurable set
`S` and an almost everywhere measurable multiplicity `θ`, and *integral*
(`Euclidean.IsIntegerRectifiable`) when `θ` can be taken with values in `ℕ`. As for every varifold
in this library, finiteness on compact sets is the separate hypothesis
`IsFiniteMeasureOnCompacts V`; it says that `θ` is locally integrable on `S`
(`Euclidean.isFiniteMeasureOnCompacts_rectifiableVarifold_iff`).

The name `IsIntegerRectifiable` agrees with `Distribution.IsIntegerRectifiable`, the corresponding
notion for currents, and avoids a clash with Mathlib's `IsIntegral` (integrality over a ring).

When `V` is finite on compact sets the data can be normalised: `S` can be taken Borel and contained
in `W`, and `θ` Borel, and positive and finite on `S` (`Euclidean.IsRectifiable.exists_normalized`).
So the rectifiable varifolds that are finite on compact sets are the rectifiable varifolds of the
references. Without this hypothesis `θ` may be infinite.

The multiplicity is unique almost everywhere, so `v(S, θ)` is integral exactly when `θ` is
integer-valued almost everywhere on `S ∩ W`
(`Euclidean.isIntegerRectifiable_rectifiableVarifold_iff`), and a rectifiable varifold is determined
by its weight (`Euclidean.IsRectifiable.eq_of_weight_eq`).

Both classes contain the varifolds given by countably many immersions `f j` of measurable sets
`U j ⊆ ℝ^k`, injective or not, and a multiplicity on the union of their images, whose planes are the
tangent planes of the pieces (`Euclidean.IsRectifiable.of_immersions`,
`Euclidean.IsIntegerRectifiable.of_immersions`). In particular this holds for differentiable, for
instance `C¹`, immersions of open sets (`Euclidean.IsRectifiable.of_differentiableOn`,
`Euclidean.IsIntegerRectifiable.of_differentiableOn`).

## Main declarations

* `Euclidean.IsRectifiable`, `Euclidean.IsIntegerRectifiable`: rectifiable and integral varifolds.
* `Euclidean.IsRectifiable.add`, `Euclidean.IsIntegerRectifiable.add`: closure under addition.
* `Euclidean.IsRectifiable.smul`, `Euclidean.IsIntegerRectifiable.smul`: closure under scalar
  multiples, by any `c : ℝ≥0∞` and by natural numbers respectively.
* `Euclidean.IsRectifiable.restrict`, `Euclidean.IsIntegerRectifiable.restrict`: closure under
  restriction.
* `Euclidean.IsRectifiable.eq_of_weight_eq`: a rectifiable varifold is determined by its weight.
* `Euclidean.isIntegerRectifiable_rectifiableVarifold_iff`: when `v(S, θ)` is integral.
* `Euclidean.IsRectifiable.of_immersions`, `Euclidean.IsIntegerRectifiable.of_immersions`: varifolds
  given by countably many immersed pieces.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §15 and §42.
-/

public section

open MeasureTheory Measure Set TopologicalSpace TauCeti Filter
open scoped ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W W' : Opens E}
  {V V₁ V₂ : Measure (W × grassmannian ℝ E k)} {S A : Set E} {θ : E → ℝ≥0∞}

/-- A varifold on `W` is **rectifiable** when it is `v(S, θ)` for a countably `k`-rectifiable
null-measurable set `S` and an almost everywhere measurable multiplicity `θ`. -/
def IsRectifiable (V : Measure (W × grassmannian ℝ E k)) : Prop :=
  ∃ (S : Set E) (θ : E → ℝ≥0∞), CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
    AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold k W S θ

/-- A varifold on `W` is **integral**, or integer-rectifiable, when it is `v(S, θ)` for a countably
`k`-rectifiable null-measurable set `S` and an almost everywhere measurable multiplicity `θ` with
values in `ℕ`. -/
def IsIntegerRectifiable (V : Measure (W × grassmannian ℝ E k)) : Prop :=
  ∃ (S : Set E) (θ : E → ℕ), CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
    AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold k W S fun x ↦ (θ x : ℝ≥0∞)

/-- The defining condition of a rectifiable varifold. -/
theorem isRectifiable_iff : IsRectifiable V ↔ ∃ (S : Set E) (θ : E → ℝ≥0∞),
    CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
      AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold k W S θ := Iff.rfl

/-- The defining condition of an integral varifold. -/
theorem isIntegerRectifiable_iff : IsIntegerRectifiable V ↔ ∃ (S : Set E) (θ : E → ℕ),
    CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
      AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold k W S fun x ↦ (θ x : ℝ≥0∞) :=
  Iff.rfl

/-- The varifold `v(S, θ)` is rectifiable. -/
theorem isRectifiable_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S)) :
    IsRectifiable (rectifiableVarifold k W S θ) :=
  ⟨S, θ, hS, hSm, hθ, rfl⟩

/-- An integral varifold is rectifiable. -/
theorem IsIntegerRectifiable.isRectifiable (hV : IsIntegerRectifiable V) : IsRectifiable V := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := hV
  exact ⟨S, _, hS, hSm, measurable_from_nat.comp_aemeasurable hθ, rfl⟩

/-- The varifold `v(S, θ)` is integral exactly when `θ` is integer-valued at almost every point of
`S ∩ W`. -/
theorem isIntegerRectifiable_rectifiableVarifold_iff (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S)) :
    IsIntegerRectifiable (rectifiableVarifold k W S θ) ↔
      ∀ᵐ x ∂μHE[k], x ∈ S ∩ W → ∃ n : ℕ, θ x = n := by
  classical
  constructor
  · rintro ⟨S', n, hS', hS'm, hn, h⟩
    have hn' : AEMeasurable (fun x ↦ (n x : ℝ≥0∞)) (μHE[k].restrict S') :=
      measurable_from_nat.comp_aemeasurable hn
    rw [rectifiableVarifold_eq_iff hS hSm hθ hS' hS'm hn'] at h
    filter_upwards [h] with x hx hxS
    have hx' := hx hxS.2
    rw [indicator_of_mem hxS.1] at hx'
    by_cases hxS' : x ∈ S'
    · exact ⟨n x, by rw [hx', indicator_of_mem hxS']⟩
    · exact ⟨0, by rw [hx', indicator_of_notMem hxS', Nat.cast_zero]⟩
  · intro h
    have hW := W.isOpen.measurableSet
    have hSW : CountablyRectifiable k (S ∩ W) := hS.mono inter_subset_left
    have hSWm : NullMeasurableSet (S ∩ W) μHE[k] := hSm.inter hW.nullMeasurableSet
    have hθ' : AEMeasurable (fun x ↦ ⌊(θ x).toReal⌋₊) (μHE[k].restrict (S ∩ W)) :=
      Nat.measurable_floor.comp_aemeasurable
        (hθ.mono_measure (Measure.restrict_mono_set _ inter_subset_left)).ennreal_toReal
    have hθ'' : AEMeasurable (fun x ↦ (⌊(θ x).toReal⌋₊ : ℝ≥0∞)) (μHE[k].restrict (S ∩ W)) :=
      measurable_from_nat.comp_aemeasurable hθ'
    refine ⟨S ∩ W, _, hSW, hSWm, hθ', ?_⟩
    rw [rectifiableVarifold_eq_iff hS hSm hθ hSW hSWm hθ'']
    filter_upwards [h] with x hx hxW
    by_cases hxS : x ∈ S
    · obtain ⟨n, hn⟩ := hx ⟨hxS, hxW⟩
      rw [indicator_of_mem hxS, indicator_of_mem (by exact ⟨hxS, hxW⟩), hn]
      simp
    · rw [indicator_of_notMem hxS, indicator_of_notMem fun h : x ∈ S ∩ W ↦ hxS h.1]

/-! ### Weights -/

/-- The weight of a rectifiable `k`-varifold is absolutely continuous with respect to `μHE[k]`. -/
theorem IsRectifiable.weight_absolutelyContinuous (hV : IsRectifiable V) :
    weight V ≪ μHE[k] := by
  obtain ⟨S, θ, hS, hSm, -, rfl⟩ := hV
  rw [weight_rectifiableVarifold hS hSm]
  exact (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous

/-- The weight of a rectifiable `k`-varifold is carried by a countably `k`-rectifiable set. -/
theorem IsRectifiable.exists_weight_compl_eq_zero (hV : IsRectifiable V) :
    ∃ S : Set E, CountablyRectifiable k S ∧ MeasurableSet S ∧ weight V Sᶜ = 0 := by
  have hac := hV.weight_absolutelyContinuous
  obtain ⟨S, θ, hS, hSm, -, hV'⟩ := hV
  obtain ⟨S₀, hS₀, hS₀m, hS₀ae⟩ := hSm.exists_measurable_subset_ae_eq
  refine ⟨S₀, hS.mono hS₀, hS₀m, ?_⟩
  have h₁ : weight V (S₀ᶜ ∩ Sᶜ) = 0 := by
    rw [hV', weight_rectifiableVarifold hS hSm]
    refine withDensity_absolutelyContinuous _ _ (measure_mono_null (inter_subset_right.trans
      (compl_subset_compl.2 (inter_subset_left (t := (W : Set E))))) ?_)
    exact measure_eq_zero_iff_ae_notMem.2 <|
      (ae_restrict_mem₀ (hSm.inter W.isOpen.measurableSet.nullMeasurableSet)).mono
        fun x hx hx' ↦ hx' hx
  have h₂ : weight V (S \ S₀) = 0 := hac (ae_subset.1 hS₀ae.symm.subset)
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h₁ h₂)
  by_cases hxS : x ∈ S
  · exact .inr ⟨hxS, hx⟩
  · exact .inl ⟨hx, hxS⟩

/-- **A rectifiable varifold is determined by its weight.** -/
theorem IsRectifiable.eq_of_weight_eq (h₁ : IsRectifiable V₁) (h₂ : IsRectifiable V₂)
    (h : weight V₁ = weight V₂) : V₁ = V₂ := by
  obtain ⟨S₁, θ₁, hS₁, hS₁m, -, rfl⟩ := h₁
  obtain ⟨S₂, θ₂, hS₂, hS₂m, -, rfl⟩ := h₂
  exact rectifiableVarifold_eq_of_weight_eq hS₁ hS₁m hS₂ hS₂m h

/-! ### Closure properties -/

/-- The zero varifold is integral. -/
theorem IsIntegerRectifiable.zero : IsIntegerRectifiable (0 : Measure (W × grassmannian ℝ E k)) :=
  ⟨∅, 0, .empty, .empty, aemeasurable_const,
    (rectifiableVarifold_eq_zero_of_null measure_empty).symm⟩

/-- The zero varifold is rectifiable. -/
theorem IsRectifiable.zero : IsRectifiable (0 : Measure (W × grassmannian ℝ E k)) :=
  IsIntegerRectifiable.zero.isRectifiable

/-- The sum of two rectifiable varifolds is rectifiable. -/
theorem IsRectifiable.add (h₁ : IsRectifiable V₁) (h₂ : IsRectifiable V₂) :
    IsRectifiable (V₁ + V₂) := by
  obtain ⟨S₁, θ₁, hS₁, hS₁m, hθ₁, rfl⟩ := h₁
  obtain ⟨S₂, θ₂, hS₂, hS₂m, hθ₂, rfl⟩ := h₂
  refine ⟨S₁ ∪ S₂, _, hS₁.union hS₂, hS₁m.union hS₂m, ?_,
    rectifiableVarifold_add_rectifiableVarifold hS₁ hS₁m hθ₁ hS₂ hS₂m⟩
  exact (((aemeasurable_indicator_iff₀ hS₁m).2 hθ₁).add
    ((aemeasurable_indicator_iff₀ hS₂m).2 hθ₂)).restrict

/-- **Integral varifolds are closed under addition.** -/
theorem IsIntegerRectifiable.add (h₁ : IsIntegerRectifiable V₁) (h₂ : IsIntegerRectifiable V₂) :
    IsIntegerRectifiable (V₁ + V₂) := by
  classical
  obtain ⟨S₁, θ₁, hS₁, hS₁m, hθ₁, rfl⟩ := h₁
  obtain ⟨S₂, θ₂, hS₂, hS₂m, hθ₂, rfl⟩ := h₂
  refine ⟨S₁ ∪ S₂, S₁.indicator θ₁ + S₂.indicator θ₂, hS₁.union hS₂, hS₁m.union hS₂m,
    (((aemeasurable_indicator_iff₀ hS₁m).2 hθ₁).add
      ((aemeasurable_indicator_iff₀ hS₂m).2 hθ₂)).restrict, ?_⟩
  have hθ₁' : AEMeasurable (fun x ↦ (θ₁ x : ℝ≥0∞)) (μHE[k].restrict S₁) :=
    measurable_from_nat.comp_aemeasurable hθ₁
  rw [rectifiableVarifold_add_rectifiableVarifold hS₁ hS₁m hθ₁' hS₂ hS₂m]
  congr 1
  ext x
  by_cases hx₁ : x ∈ S₁ <;> by_cases hx₂ : x ∈ S₂ <;> simp [hx₁, hx₂]

/-- A multiple of a rectifiable varifold is rectifiable. -/
theorem IsRectifiable.smul (c : ℝ≥0∞) (h : IsRectifiable V) : IsRectifiable (c • V) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  exact ⟨S, c • θ, hS, hSm, hθ.const_smul c,
    (rectifiableVarifold_smul_of_aemeasurable hS hSm hθ c).symm⟩

/-- An integer multiple of an integral varifold is integral. -/
theorem IsIntegerRectifiable.smul (n : ℕ) (h : IsIntegerRectifiable V) :
    IsIntegerRectifiable ((n : ℝ≥0∞) • V) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  refine ⟨S, fun x ↦ n * θ x, hS, hSm,
    (measurable_from_nat (f := fun m : ℕ ↦ n * m)).comp_aemeasurable hθ, ?_⟩
  rw [← rectifiableVarifold_smul hS hSm (ENNReal.natCast_ne_top n)]
  congr 1
  ext x
  simp

/-- The restriction `V⌞A` of a rectifiable varifold to a measurable set of base points is
rectifiable. -/
theorem IsRectifiable.restrict (h : IsRectifiable V) (hA : MeasurableSet A) :
    IsRectifiable (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' A))) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  exact ⟨S ∩ A, θ, hS.mono inter_subset_left, hSm.inter hA.nullMeasurableSet,
    hθ.mono_measure (Measure.restrict_mono_set _ inter_subset_left),
    restrict_rectifiableVarifold hS hSm hA⟩

/-- The restriction `V⌞A` of an integral varifold to a measurable set of base points is
integral. -/
theorem IsIntegerRectifiable.restrict (h : IsIntegerRectifiable V) (hA : MeasurableSet A) :
    IsIntegerRectifiable (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' A))) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  exact ⟨S ∩ A, θ, hS.mono inter_subset_left, hSm.inter hA.nullMeasurableSet,
    hθ.mono_measure (Measure.restrict_mono_set _ inter_subset_left),
    restrict_rectifiableVarifold hS hSm hA⟩

/-- A rectifiable varifold is rectifiable on every smaller open set. -/
theorem IsRectifiable.restrictOpens (hV : IsRectifiable V) (h : W' ≤ W) :
    IsRectifiable (restrictOpens V h) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := hV
  exact ⟨S, θ, hS, hSm, hθ, restrictOpens_rectifiableVarifold h hS hSm⟩

/-- An integral varifold is integral on every smaller open set. -/
theorem IsIntegerRectifiable.restrictOpens (hV : IsIntegerRectifiable V) (h : W' ≤ W) :
    IsIntegerRectifiable (restrictOpens V h) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := hV
  exact ⟨S, θ, hS, hSm, hθ, restrictOpens_rectifiableVarifold h hS hSm⟩

/-! ### Normalised data -/

/-- A multiplicity whose varifold is finite on compact sets is finite almost everywhere. -/
private theorem ae_lt_top_of_isFiniteMeasureOnCompacts (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S))
    [IsFiniteMeasureOnCompacts (rectifiableVarifold k W S θ)] :
    ∀ᵐ x ∂μHE[k], x ∈ S → x ∈ W → θ x < ∞ := by
  have hfin := (isFiniteMeasureOnCompacts_rectifiableVarifold_iff hS hSm).1 ‹_›
  have : LocallyCompactSpace W := W.isOpen.isLocallyClosed.locallyCompactSpace
  let K (n : ℕ) : Set E := Subtype.val '' compactCovering W n
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering W n).image continuous_subtypeVal
  have hpiece (n : ℕ) : ∀ᵐ x ∂μHE[k], x ∈ S ∩ K n → θ x < ∞ :=
    (ae_restrict_iff'₀ (hSm.inter (hK n).measurableSet.nullMeasurableSet)).1 <|
      ae_lt_top' (hθ.mono_measure (Measure.restrict_mono_set _ inter_subset_left))
        (hfin _ (hK n) (Subtype.coe_image_subset _ _))
  filter_upwards [ae_all_iff.2 hpiece] with x hx hxS hxW
  obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_compactCovering W ▸ mem_univ (⟨x, hxW⟩ : W))
  exact hx n ⟨hxS, mem_image_of_mem _ hn⟩

/-- **Normalised data of a rectifiable varifold.** A rectifiable varifold on `W` that is finite on
compact sets is `v(S, θ)` for a Borel countably `k`-rectifiable set `S ⊆ W` and a Borel function `θ`
that is positive and finite on `S` and integrable on the intersection of `S` with every compact
subset of `W`. -/
theorem IsRectifiable.exists_normalized (hV : IsRectifiable V) [IsFiniteMeasureOnCompacts V] :
    ∃ (S : Set E) (θ : E → ℝ≥0∞), CountablyRectifiable k S ∧ MeasurableSet S ∧ S ⊆ W ∧
      Measurable θ ∧ (∀ x ∈ S, θ x ≠ 0 ∧ θ x ≠ ∞) ∧
      (∀ K, IsCompact K → K ⊆ W → ∫⁻ x in S ∩ K, θ x ∂μHE[k] ≠ ∞) ∧
      V = rectifiableVarifold k W S θ := by
  obtain ⟨S, θ, hS, hSm, hθ, hVS⟩ := hV
  have : IsFiniteMeasureOnCompacts (rectifiableVarifold k W S θ) := hVS ▸ ‹_›
  have htop := ae_lt_top_of_isFiniteMeasureOnCompacts (W := W) hS hSm hθ
  obtain ⟨S₀, hS₀, hS₀m, hS₀ae⟩ := hSm.exists_measurable_subset_ae_eq
  let S' : Set E := S₀ ∩ W ∩ {x | hθ.mk θ x ≠ 0 ∧ hθ.mk θ x ≠ ∞}
  have hS'S : S' ⊆ S := fun x hx ↦ hS₀ hx.1.1
  have hS' : CountablyRectifiable k S' := hS.mono hS'S
  have hS'm : MeasurableSet S' := (hS₀m.inter W.isOpen.measurableSet).inter
    (((measurableSet_singleton 0).compl.inter (measurableSet_singleton ∞).compl).preimage
      hθ.measurable_mk)
  have hVS' : V = rectifiableVarifold k W S' (hθ.mk θ) := by
    rw [hVS, rectifiableVarifold_eq_iff hS hSm hθ hS' hS'm.nullMeasurableSet
      hθ.measurable_mk.aemeasurable]
    filter_upwards [htop, (ae_restrict_iff'₀ hSm).1 hθ.ae_eq_mk,
      hS₀ae.mem_iff] with x hxt hxθ hxS₀ hxW
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      by_cases h0 : hθ.mk θ x = 0
      · rw [indicator_of_notMem fun h : x ∈ S' ↦ h.2.1 h0, hxθ hx, h0]
      · rw [indicator_of_mem (by exact ⟨⟨hxS₀.2 hx, hxW⟩, h0, hxθ hx ▸ (hxt hx hxW).ne⟩), hxθ hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h : x ∈ S' ↦ hx (hS'S h)]
  have hfin : IsFiniteMeasureOnCompacts (rectifiableVarifold k W S' (hθ.mk θ)) := hVS' ▸ ‹_›
  exact ⟨S', hθ.mk θ, hS', hS'm, fun x hx ↦ hx.1.2, hθ.measurable_mk, fun x hx ↦ hx.2,
    (isFiniteMeasureOnCompacts_rectifiableVarifold_iff hS' hS'm.nullMeasurableSet).1 hfin, hVS'⟩

/-! ### Varifolds of immersed pieces -/

section Pieces

variable {ι : Type*} [Countable ι] {f : ι → EuclideanSpace ℝ (Fin k) → E}
  {f' : ι → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] E}
  {U : ι → Set (EuclideanSpace ℝ (Fin k))}

/-- **Rectifiable varifolds from immersed pieces.** Let `f j` be countably many immersions of
measurable sets `U j ⊆ ℝ^k`. If the weight of `V` is `θ μHE[k]` on the union of the images, and
almost every plane of `V` is the tangent plane of some piece, then `V` is rectifiable. -/
theorem IsRectifiable.of_immersions (hU : ∀ j, MeasurableSet (U j))
    (hd : ∀ j, ∀ t ∈ U j, HasFDerivWithinAt (f j) (f' j t) (U j) t)
    (hi : ∀ j, ∀ t ∈ U j, Function.Injective (f' j t))
    (hθ : AEMeasurable θ (μHE[k].restrict (⋃ j, f j '' U j)))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ)
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ t ∈ U j, f j t = p.1 ∧
      (p.2 : E →L[ℝ] E).range = (f' j t).range) :
    IsRectifiable V :=
  ⟨_, θ, .iUnion fun j ↦ .of_hasFDerivWithinAt (hd j),
    .iUnion fun j ↦
      (measurableSet_image_of_injective_fderiv (hU j) (hd j) (hi j)).nullMeasurableSet,
    hθ, eq_rectifiableVarifold_of_immersions hU hd hi hw hV⟩

/-- **Integral varifolds from immersed pieces.** Let `f j` be countably many immersions of
measurable sets `U j ⊆ ℝ^k`. If the weight of `V` is `n μHE[k]` on the union of the images for an
integer multiplicity `n`, and almost every plane of `V` is the tangent plane of some piece, then `V`
is integral. -/
theorem IsIntegerRectifiable.of_immersions (hU : ∀ j, MeasurableSet (U j))
    (hd : ∀ j, ∀ t ∈ U j, HasFDerivWithinAt (f j) (f' j t) (U j) t)
    (hi : ∀ j, ∀ t ∈ U j, Function.Injective (f' j t)) {n : E → ℕ}
    (hn : AEMeasurable n (μHE[k].restrict (⋃ j, f j '' U j)))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity fun x ↦ (n x : ℝ≥0∞))
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ t ∈ U j, f j t = p.1 ∧
      (p.2 : E →L[ℝ] E).range = (f' j t).range) :
    IsIntegerRectifiable V :=
  ⟨_, n, .iUnion fun j ↦ .of_hasFDerivWithinAt (hd j),
    .iUnion fun j ↦
      (measurableSet_image_of_injective_fderiv (hU j) (hd j) (hi j)).nullMeasurableSet,
    hn, eq_rectifiableVarifold_of_immersions hU hd hi hw hV⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Countable ι] in
private theorem hasFDerivWithinAt_of_differentiableOn (hU : ∀ j, IsOpen (U j))
    (hf : ∀ j, DifferentiableOn ℝ (f j) (U j)) (j : ι) (t) (ht : t ∈ U j) :
    HasFDerivWithinAt (f j) (fderiv ℝ (f j) t) (U j) t :=
  ((hf j).differentiableAt ((hU j).mem_nhds ht)).hasFDerivAt.hasFDerivWithinAt

/-- **Rectifiable varifolds from differentiable pieces.** The case of `IsRectifiable.of_immersions`
where the pieces are differentiable immersions of open sets `U j ⊆ ℝ^k`, for instance `C¹` ones. -/
theorem IsRectifiable.of_differentiableOn (hU : ∀ j, IsOpen (U j))
    (hf : ∀ j, DifferentiableOn ℝ (f j) (U j))
    (hi : ∀ j, ∀ t ∈ U j, Function.Injective (fderiv ℝ (f j) t))
    (hθ : AEMeasurable θ (μHE[k].restrict (⋃ j, f j '' U j)))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ)
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ t ∈ U j, f j t = p.1 ∧
      (p.2 : E →L[ℝ] E).range = (fderiv ℝ (f j) t).range) :
    IsRectifiable V :=
  .of_immersions (fun j ↦ (hU j).measurableSet) (hasFDerivWithinAt_of_differentiableOn hU hf) hi
    hθ hw hV

/-- **Integral varifolds from differentiable pieces.** The case of
`IsIntegerRectifiable.of_immersions` where the pieces are differentiable immersions of open sets
`U j ⊆ ℝ^k`, for instance `C¹` ones. -/
theorem IsIntegerRectifiable.of_differentiableOn (hU : ∀ j, IsOpen (U j))
    (hf : ∀ j, DifferentiableOn ℝ (f j) (U j))
    (hi : ∀ j, ∀ t ∈ U j, Function.Injective (fderiv ℝ (f j) t)) {n : E → ℕ}
    (hn : AEMeasurable n (μHE[k].restrict (⋃ j, f j '' U j)))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity fun x ↦ (n x : ℝ≥0∞))
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ t ∈ U j, f j t = p.1 ∧
      (p.2 : E →L[ℝ] E).range = (fderiv ℝ (f j) t).range) :
    IsIntegerRectifiable V :=
  .of_immersions (fun j ↦ (hU j).measurableSet) (hasFDerivWithinAt_of_differentiableOn hU hf) hi
    hn hw hV

end Pieces

end Euclidean
