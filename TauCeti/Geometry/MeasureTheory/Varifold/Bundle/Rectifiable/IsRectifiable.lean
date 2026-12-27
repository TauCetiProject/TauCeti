/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Rectifiable.Varifold

import Mathlib.MeasureTheory.Function.Floor

/-!
# Rectifiable and integral varifolds on a Riemannian manifold

A `k`-varifold `V` on a Riemannian manifold `M`, a measure on the Grassmann bundle `G_k(TM)`, is
*rectifiable* (`TauCeti.grassmannBundle.IsRectifiable`) when it is `v(S, θ)` for a countably
`k`-rectifiable null-measurable set `S ⊆ M` and an almost everywhere measurable multiplicity `θ`,
and *integral* (`TauCeti.grassmannBundle.IsIntegerRectifiable`) when `θ` can be taken with values in
`ℕ`. As for every varifold in this library, finiteness on compact sets is the separate hypothesis
`IsFiniteMeasureOnCompacts V`; it says that `θ` is locally integrable on `S`
(`TauCeti.grassmannBundle.isFiniteMeasureOnCompacts_rectifiableVarifold_iff`). The names agree with
those of the Euclidean predicates `Euclidean.IsRectifiable` and `Euclidean.IsIntegerRectifiable`.

When `V` is finite on compact sets the data can be normalised: `S` can be taken Borel, and `θ`
Borel, and positive and finite on `S` (`TauCeti.grassmannBundle.IsRectifiable.exists_normalized`).

The multiplicity is unique almost everywhere, so `v(S, θ)` is integral exactly when `θ` is
integer-valued almost everywhere on `S`
(`TauCeti.grassmannBundle.isIntegerRectifiable_rectifiableVarifold_iff`), and a rectifiable varifold
is determined by its weight (`TauCeti.grassmannBundle.IsRectifiable.eq_of_weight_eq`).

A varifold is rectifiable exactly when it is given by countably many immersed pieces: maps `f j`
that are differentiable with injective differential at the points of measurable sets
`U j ⊆ ℝ^k`, and a multiplicity on the union of the images `f j (U j)`, with the tangent planes of
the pieces
(`TauCeti.grassmannBundle.isRectifiable_iff_exists_immersions`, and
`TauCeti.grassmannBundle.isIntegerRectifiable_iff_exists_immersions` for integral varifolds). The
pieces need not be injective, nor their images disjoint.

## Main declarations

* `TauCeti.grassmannBundle.IsRectifiable`, `TauCeti.grassmannBundle.IsIntegerRectifiable`:
  rectifiable and integral varifolds.
* `TauCeti.grassmannBundle.IsRectifiable.add`, `TauCeti.grassmannBundle.IsIntegerRectifiable.add`,
  and the `smul` and `restrict` versions: closure properties.
* `TauCeti.grassmannBundle.IsRectifiable.eq_of_weight_eq`: a rectifiable varifold is determined by
  its weight.
* `TauCeti.grassmannBundle.isIntegerRectifiable_rectifiableVarifold_iff`: when `v(S, θ)` is
  integral.
* `TauCeti.grassmannBundle.eq_rectifiableVarifold_of_immersions` and the two characterisations by
  immersed pieces.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §15 and §42.
-/

public section

open Bundle Filter Function MeasureTheory Measure Module Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {k : ℕ} {V V₁ V₂ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}
  {S A : Set M} {θ : M → ℝ≥0∞}

/-- A varifold on a Riemannian manifold is **rectifiable** when it is `v(S, θ)` for a countably
`k`-rectifiable null-measurable set `S` and an almost everywhere measurable multiplicity `θ`. -/
def IsRectifiable (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) : Prop :=
  ∃ (S : Set M) (θ : M → ℝ≥0∞), CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
    AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold I k S θ

/-- A varifold on a Riemannian manifold is **integral**, or integer-rectifiable, when it is
`v(S, θ)` for a countably `k`-rectifiable null-measurable set `S` and an almost everywhere
measurable multiplicity `θ` with values in `ℕ`. -/
def IsIntegerRectifiable (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) : Prop :=
  ∃ (S : Set M) (θ : M → ℕ), CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
    AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold I k S fun x ↦ (θ x : ℝ≥0∞)

/-- The defining condition of a rectifiable varifold. -/
theorem isRectifiable_iff : IsRectifiable V ↔ ∃ (S : Set M) (θ : M → ℝ≥0∞),
    CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
      AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold I k S θ := Iff.rfl

/-- The defining condition of an integral varifold. -/
theorem isIntegerRectifiable_iff : IsIntegerRectifiable V ↔ ∃ (S : Set M) (θ : M → ℕ),
    CountablyRectifiable k S ∧ NullMeasurableSet S μHE[k] ∧
      AEMeasurable θ (μHE[k].restrict S) ∧ V = rectifiableVarifold I k S fun x ↦ (θ x : ℝ≥0∞) :=
  Iff.rfl

/-- The varifold `v(S, θ)` is rectifiable. -/
theorem isRectifiable_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S)) :
    IsRectifiable (rectifiableVarifold I k S θ) :=
  ⟨S, θ, hS, hSm, hθ, rfl⟩

/-- An integral varifold is rectifiable. -/
theorem IsIntegerRectifiable.isRectifiable (hV : IsIntegerRectifiable V) : IsRectifiable V := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := hV
  exact ⟨S, _, hS, hSm, measurable_from_nat.comp_aemeasurable hθ, rfl⟩

variable [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SecondCountableTopology M] [I.Boundaryless]

/-- The varifold `v(S, θ)` is integral exactly when `θ` is integer-valued at almost every point of
`S`. -/
theorem isIntegerRectifiable_rectifiableVarifold_iff (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S)) :
    IsIntegerRectifiable (rectifiableVarifold I k S θ) ↔
      ∀ᵐ x ∂μHE[k], x ∈ S → ∃ n : ℕ, θ x = n := by
  classical
  constructor
  · rintro ⟨S', n, hS', hS'm, hn, h⟩
    have hn' : AEMeasurable (fun x ↦ (n x : ℝ≥0∞)) (μHE[k].restrict S') :=
      measurable_from_nat.comp_aemeasurable hn
    rw [rectifiableVarifold_eq_iff hS hSm hθ hS' hS'm hn'] at h
    filter_upwards [h] with x hx hxS
    rw [indicator_of_mem hxS] at hx
    by_cases hxS' : x ∈ S'
    · exact ⟨n x, by rw [hx, indicator_of_mem hxS']⟩
    · exact ⟨0, by rw [hx, indicator_of_notMem hxS', Nat.cast_zero]⟩
  · intro h
    have hθ' : AEMeasurable (fun x ↦ ⌊(θ x).toReal⌋₊) (μHE[k].restrict S) :=
      Nat.measurable_floor.comp_aemeasurable hθ.ennreal_toReal
    refine ⟨S, _, hS, hSm, hθ', rectifiableVarifold_congr hS hSm hθ .rfl ?_⟩
    filter_upwards [h] with x hx hxS
    obtain ⟨n, hn⟩ := hx hxS.1
    rw [hn]
    simp

/-! ### Weights -/

/-- The weight of a rectifiable `k`-varifold is absolutely continuous with respect to `μHE[k]`. -/
theorem IsRectifiable.weight_absolutelyContinuous (hV : IsRectifiable V) :
    weight V ≪ μHE[k] := by
  obtain ⟨S, θ, hS, hSm, -, rfl⟩ := hV
  rw [weight_rectifiableVarifold hS hSm]
  exact (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous

/-- The weight of a rectifiable `k`-varifold is carried by a measurable countably `k`-rectifiable
set. -/
theorem IsRectifiable.exists_weight_compl_eq_zero (hV : IsRectifiable V) :
    ∃ S : Set M, CountablyRectifiable k S ∧ MeasurableSet S ∧ weight V Sᶜ = 0 := by
  obtain ⟨S, θ, hS, hSm, -, rfl⟩ := hV
  obtain ⟨S₀, hS₀, hS₀m, hS₀ae⟩ := hSm.exists_measurable_subset_ae_eq
  refine ⟨S₀, hS.mono hS₀, hS₀m, ?_⟩
  rw [weight_rectifiableVarifold hS hSm, ← Measure.restrict_congr_set hS₀ae]
  exact withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply hS₀m.compl, compl_inter_self, measure_empty])

/-- **A rectifiable varifold is determined by its weight.** -/
theorem IsRectifiable.eq_of_weight_eq (h₁ : IsRectifiable V₁) (h₂ : IsRectifiable V₂)
    (h : weight V₁ = weight V₂) : V₁ = V₂ := by
  obtain ⟨S₁, θ₁, hS₁, hS₁m, -, rfl⟩ := h₁
  obtain ⟨S₂, θ₂, hS₂, hS₂m, -, rfl⟩ := h₂
  exact rectifiableVarifold_eq_of_weight_eq hS₁ hS₁m hS₂ hS₂m h

/-! ### Closure properties -/

/-- The zero varifold is integral. -/
theorem IsIntegerRectifiable.zero :
    IsIntegerRectifiable (0 : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :=
  ⟨∅, 0, .empty, .empty, aemeasurable_const,
    (rectifiableVarifold_eq_zero_of_null measure_empty).symm⟩

/-- The zero varifold is rectifiable. -/
theorem IsRectifiable.zero :
    IsRectifiable (0 : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :=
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

/-- The restriction `V⌞A` of a rectifiable varifold to the planes over a measurable set is
rectifiable. -/
theorem IsRectifiable.restrict (h : IsRectifiable V) (hA : MeasurableSet A) :
    IsRectifiable (V.restrict (proj ⁻¹' A)) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  exact ⟨S ∩ A, θ, hS.mono inter_subset_left, hSm.inter hA.nullMeasurableSet,
    hθ.mono_measure (Measure.restrict_mono_set _ inter_subset_left),
    restrict_rectifiableVarifold hS hSm hA⟩

/-- The restriction `V⌞A` of an integral varifold to the planes over a measurable set is
integral. -/
theorem IsIntegerRectifiable.restrict (h : IsIntegerRectifiable V) (hA : MeasurableSet A) :
    IsIntegerRectifiable (V.restrict (proj ⁻¹' A)) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  exact ⟨S ∩ A, θ, hS.mono inter_subset_left, hSm.inter hA.nullMeasurableSet,
    hθ.mono_measure (Measure.restrict_mono_set _ inter_subset_left),
    restrict_rectifiableVarifold hS hSm hA⟩

/-! ### Normalised data -/

/-- **Normalised data of a rectifiable varifold.** A rectifiable varifold on `M` that is finite on
compact sets is `v(S, θ)` for a Borel countably `k`-rectifiable set `S` and a Borel function `θ`
that is positive and finite on `S` and integrable on the intersection of `S` with every compact
set. -/
theorem IsRectifiable.exists_normalized (hV : IsRectifiable V) [IsFiniteMeasureOnCompacts V] :
    ∃ (S : Set M) (θ : M → ℝ≥0∞), CountablyRectifiable k S ∧ MeasurableSet S ∧
      Measurable θ ∧ (∀ x ∈ S, θ x ≠ 0 ∧ θ x ≠ ∞) ∧
      (∀ K, IsCompact K → ∫⁻ x in S ∩ K, θ x ∂μHE[k] ≠ ∞) ∧ V = rectifiableVarifold I k S θ := by
  obtain ⟨S, θ, hS, hSm, hθ, hVS⟩ := hV
  have : IsFiniteMeasureOnCompacts (rectifiableVarifold I k S θ) := hVS ▸ ‹_›
  have htop := ae_lt_top_of_isFiniteMeasureOnCompacts (I := I) hS hSm hθ
  obtain ⟨S₀, hS₀, hS₀m, hS₀ae⟩ := hSm.exists_measurable_subset_ae_eq
  let S' : Set M := S₀ ∩ {x | hθ.mk θ x ≠ 0 ∧ hθ.mk θ x ≠ ∞}
  have hS'S : S' ⊆ S := fun x hx ↦ hS₀ hx.1
  have hS' : CountablyRectifiable k S' := hS.mono hS'S
  have hS'm : MeasurableSet S' := hS₀m.inter
    (((measurableSet_singleton 0).compl.inter (measurableSet_singleton ∞).compl).preimage
      hθ.measurable_mk)
  have hVS' : V = rectifiableVarifold I k S' (hθ.mk θ) := by
    rw [hVS, rectifiableVarifold_eq_iff hS hSm hθ hS' hS'm.nullMeasurableSet
      hθ.measurable_mk.aemeasurable]
    filter_upwards [htop, (ae_restrict_iff'₀ hSm).1 hθ.ae_eq_mk, hS₀ae.mem_iff]
      with x hxt hxθ hxS₀
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      by_cases h0 : hθ.mk θ x = 0
      · rw [indicator_of_notMem fun h : x ∈ S' ↦ h.2.1 h0, hxθ hx, h0]
      · rw [indicator_of_mem (by exact ⟨hxS₀.2 hx, h0, hxθ hx ▸ (hxt hx).ne⟩), hxθ hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h : x ∈ S' ↦ hx (hS'S h)]
  have hfin : IsFiniteMeasureOnCompacts (rectifiableVarifold I k S' (hθ.mk θ)) := hVS' ▸ ‹_›
  exact ⟨S', hθ.mk θ, hS', hS'm, hθ.measurable_mk, fun x hx ↦ hx.2,
    (isFiniteMeasureOnCompacts_rectifiableVarifold_iff hS' hS'm.nullMeasurableSet).1 hfin, hVS'⟩

/-! ### Varifolds of immersed pieces -/

section Pieces

variable {ι : Type*} [Countable ι] {f : ι → EuclideanSpace ℝ (Fin k) → M}
  {U : ι → Set (EuclideanSpace ℝ (Fin k))}

/-- **Rectifiable varifolds from immersed pieces.** Let `f j` be countably many maps to `M` that are
differentiable with injective differential at the points of measurable sets `U j ⊆ ℝ^k`, and let `S`
be the union of the images `f j (U j)`. If the weight of `V` is `θ μHE[k]⌞S` and the plane of
`V`-almost every point is the range of the differential of some `f j` at a point of `U j` over the
base point, then `V = v(S, θ)`. No choice of the piece `j` enters the conclusion, because the
tangent planes of two pieces agree at almost every common point. -/
theorem eq_rectifiableVarifold_of_immersions (hU : ∀ j, MeasurableSet (U j))
    (hd : ∀ j, ∀ u ∈ U j, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u)
    (hi : ∀ j, ∀ u ∈ U j, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ)
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ u ∈ U j, f j u = p.val.proj ∧
      (p.val.snd.range : Submodule ℝ E) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range) :
    V = rectifiableVarifold I k (⋃ j, f j '' U j) θ := by
  have hS : CountablyRectifiable k (⋃ j, f j '' U j) := .iUnion fun j ↦
    Manifold.countablyRectifiable_image_of_mdifferentiableAt finrank_euclideanSpace_fin (hU j)
      (hd j)
  have hSm : NullMeasurableSet (⋃ j, f j '' U j) μHE[k] := (MeasurableSet.iUnion fun j ↦
    Manifold.measurableSet_image_of_injective_mfderiv (hU j) (hd j) (hi j)).nullMeasurableSet
  obtain ⟨T, hT⟩ := Manifold.exists_isTangentPlaneField I hS hSm
  refine (eq_rectifiableVarifold_iff hS hSm hT).2 ⟨hw, ?_⟩
  have htan := ae_all_iff.2 fun j ↦ Manifold.isTangentPlaneField_iff.1 hT (f j) (U j) (hU j)
    (fun u hu ↦ ⟨hd j u hu, hi j u hu⟩) (subset_iUnion (fun j ↦ f j '' U j) j)
  have hac : weight V ≪ μHE[k] := hw ▸ (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [hV, ae_of_ae_map measurable_proj.aemeasurable (weight_def V ▸ hac.ae_le htan)]
    with p ⟨j, u, hu, hup, hpu⟩ hp
  rw [proj_apply] at hp
  refine Eq.trans hpu ((hp j u hu hup).symm.trans ?_)
  -- The tangent spaces at `f j u` and at the base point of `p` are the model space.
  exact congrArg (β := Submodule ℝ E) (fun x : M ↦ T x) hup

omit [Countable ι] in
/-- The varifold `v(S, θ)` is given by immersed pieces of `S`, with the multiplicity `θ`. -/
private theorem exists_immersions (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    ∃ (t : Set ℕ) (U : t → Set (EuclideanSpace ℝ (Fin k)))
      (f : t → EuclideanSpace ℝ (Fin k) → M), (∀ j, MeasurableSet (U j)) ∧
      (∀ j, ∀ u ∈ U j, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u) ∧
      (∀ j, ∀ u ∈ U j, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u)) ∧
      ⋃ j, f j '' U j ⊆ S ∧
      weight (rectifiableVarifold I k S θ) = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ ∧
      ∀ᵐ p ∂rectifiableVarifold I k S θ, ∃ j, ∃ u ∈ U j, f j u = p.val.proj ∧
        (p.val.snd.range : Submodule ℝ E) =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range := by
  obtain ⟨t, U, f, hU, hf, hfS, hnull⟩ := Manifold.exists_immersed_cover I hS hSm
  obtain ⟨T, hT⟩ := Manifold.exists_isTangentPlaneField I hS hSm
  have hw := weight_rectifiableVarifold (I := I) (θ := θ) hS hSm
  have hac : weight (rectifiableVarifold I k S θ) ≪ μHE[k].restrict S :=
    hw ▸ withDensity_absolutelyContinuous _ _
  refine ⟨t, U, f, hU, fun j u hu ↦ (hf j u hu).1, fun j u hu ↦ (hf j u hu).2,
    iUnion_subset hfS, ?_, ?_⟩
  · rw [hw, Measure.restrict_congr_set (eventuallyEqSet_iff.2 <|
      (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun x hx ↦
        ⟨fun hxS ↦ by_contra fun h ↦ hx ⟨hxS, h⟩, fun h ↦ iUnion_subset hfS h⟩)]
  have htan := ae_all_iff.2 fun j ↦
    Manifold.isTangentPlaneField_iff.1 hT (f j) (U j) (hU j) (hf j) (hfS j)
  have h : ∀ᵐ x ∂weight (rectifiableVarifold I k S θ), (x ∈ ⋃ j, f j '' U j) ∧
      ∀ j, ∀ u ∈ U j, f j u = x →
        T (f j u) = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range := by
    refine hac.ae_le ((ae_restrict_iff'₀ hSm).2 ?_)
    filter_upwards [htan, measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx' hxS
    exact ⟨by_contra fun h ↦ hx' ⟨hxS, h⟩, hx⟩
  filter_upwards [ae_range_eq_rectifiableVarifold hS hSm hT,
    ae_of_ae_map measurable_proj.aemeasurable (weight_def (rectifiableVarifold I k S θ) ▸ h)]
    with p hp hp'
  rw [proj_apply] at hp'
  obtain ⟨j, u, hu, hup⟩ := mem_iUnion.1 hp'.1
  refine ⟨j, u, hu, hup, Eq.trans hp (Eq.trans ?_ (hp'.2 j u hu hup))⟩
  -- The tangent spaces at `f j u` and at the base point of `p` are the model space.
  exact congrArg (β := Submodule ℝ E) (fun x : M ↦ T x) hup.symm

omit [Countable ι] in
/-- **Rectifiable varifolds and immersed pieces.** A `k`-varifold `V` on `M` is rectifiable exactly
when there are countably many maps `f j` that are differentiable with injective differential at the
points of measurable sets `U j ⊆ ℝ^k`, and an almost everywhere measurable multiplicity `θ` on the
union of the images `f j (U j)`, such that the weight of `V` is `θ μHE[k]` on this union and almost
all planes of `V` are tangent planes of the pieces. -/
theorem isRectifiable_iff_exists_immersions : IsRectifiable V ↔
    ∃ (t : Set ℕ) (U : t → Set (EuclideanSpace ℝ (Fin k)))
      (f : t → EuclideanSpace ℝ (Fin k) → M) (θ : M → ℝ≥0∞), (∀ j, MeasurableSet (U j)) ∧
      (∀ j, ∀ u ∈ U j, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u) ∧
      (∀ j, ∀ u ∈ U j, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u)) ∧
      AEMeasurable θ (μHE[k].restrict (⋃ j, f j '' U j)) ∧
      weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ ∧
      ∀ᵐ p ∂V, ∃ j, ∃ u ∈ U j, f j u = p.val.proj ∧ (p.val.snd.range : Submodule ℝ E) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range := by
  constructor
  · rintro ⟨S, θ, hS, hSm, hθ, rfl⟩
    obtain ⟨t, U, f, hU, hd, hi, hsub, hw, hV⟩ := exists_immersions (I := I) (θ := θ) hS hSm
    exact ⟨t, U, f, θ, hU, hd, hi, hθ.mono_measure (Measure.restrict_mono_set _ hsub), hw, hV⟩
  · rintro ⟨t, U, f, θ, hU, hd, hi, hθ, hw, hV⟩
    exact ⟨_, θ, .iUnion fun j ↦
      Manifold.countablyRectifiable_image_of_mdifferentiableAt finrank_euclideanSpace_fin (hU j)
      (hd j),
      (MeasurableSet.iUnion fun j ↦ Manifold.measurableSet_image_of_injective_mfderiv (hU j)
        (hd j) (hi j)).nullMeasurableSet, hθ, eq_rectifiableVarifold_of_immersions hU hd hi hw hV⟩

omit [Countable ι] in
/-- **Integral varifolds and immersed pieces.** A `k`-varifold on `M` is integral exactly when it is
given by countably many immersed pieces, as in
`TauCeti.grassmannBundle.isRectifiable_iff_exists_immersions`, and a multiplicity with values in
`ℕ`. -/
theorem isIntegerRectifiable_iff_exists_immersions : IsIntegerRectifiable V ↔
    ∃ (t : Set ℕ) (U : t → Set (EuclideanSpace ℝ (Fin k)))
      (f : t → EuclideanSpace ℝ (Fin k) → M) (θ : M → ℕ), (∀ j, MeasurableSet (U j)) ∧
      (∀ j, ∀ u ∈ U j, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u) ∧
      (∀ j, ∀ u ∈ U j, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u)) ∧
      AEMeasurable θ (μHE[k].restrict (⋃ j, f j '' U j)) ∧
      weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity (fun x ↦ (θ x : ℝ≥0∞)) ∧
      ∀ᵐ p ∂V, ∃ j, ∃ u ∈ U j, f j u = p.val.proj ∧ (p.val.snd.range : Submodule ℝ E) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range := by
  constructor
  · rintro ⟨S, θ, hS, hSm, hθ, rfl⟩
    obtain ⟨t, U, f, hU, hd, hi, hsub, hw, hV⟩ :=
      exists_immersions (I := I) (θ := fun x ↦ (θ x : ℝ≥0∞)) hS hSm
    exact ⟨t, U, f, θ, hU, hd, hi, hθ.mono_measure (Measure.restrict_mono_set _ hsub), hw, hV⟩
  · rintro ⟨t, U, f, θ, hU, hd, hi, hθ, hw, hV⟩
    exact ⟨_, θ, .iUnion fun j ↦
      Manifold.countablyRectifiable_image_of_mdifferentiableAt finrank_euclideanSpace_fin (hU j)
      (hd j),
      (MeasurableSet.iUnion fun j ↦ Manifold.measurableSet_image_of_injective_mfderiv (hU j)
        (hd j) (hi j)).nullMeasurableSet, hθ, eq_rectifiableVarifold_of_immersions hU hd hi hw hV⟩

end Pieces

end TauCeti.grassmannBundle
