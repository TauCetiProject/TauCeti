/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Rectifiable.Varifold

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Geometry.Manifold.Measure.Image
import TauCeti.Geometry.MeasureTheory.Rectifiable.Manifold
import TauCeti.MeasureTheory.Measure.Restrict.Indicator

/-!
# Rectifiable and integral varifolds on a Riemannian manifold

A `k`-varifold `V` on a Riemannian manifold `M`, a measure on the Grassmann bundle `G_k(TM)`, is
*rectifiable* (`TauCeti.grassmannBundle.IsRectifiable`) when it is `v(S, θ)` for a countably
`k`-rectifiable null-measurable set `S ⊆ M` and an almost everywhere measurable multiplicity `θ`,
and *integral* (`TauCeti.grassmannBundle.IsIntegerRectifiable`) when `θ` can be taken with values in
`ℕ`. As for every varifold in this library, finiteness on compact sets is the separate hypothesis
`IsFiniteMeasureOnCompacts V`. The names agree with those of the Euclidean predicates
`Euclidean.IsRectifiable` and `Euclidean.IsIntegerRectifiable`.

From here on let `M` be second countable and without boundary. Then `v(S, θ)` is finite on compact
sets exactly when `θ` is locally integrable on `S`
(`TauCeti.grassmannBundle.isFiniteMeasureOnCompacts_rectifiableVarifold_iff`). When `V` is finite on
compact sets the data can be normalised: `S` can be taken Borel, and `θ` Borel, and positive and
finite on `S` (`TauCeti.grassmannBundle.IsRectifiable.exists_normalized`).

An almost everywhere measurable multiplicity is
unique almost everywhere, so for such a `θ` the varifold `v(S, θ)` is integral exactly when `θ` is
integer-valued almost everywhere on `S`
(`TauCeti.grassmannBundle.isIntegerRectifiable_rectifiableVarifold_iff`), and a rectifiable varifold
is determined by its weight (`TauCeti.grassmannBundle.IsRectifiable.eq_of_weight_eq`).

A varifold is rectifiable exactly when it is given by countably many immersed pieces: maps `f j`
that are differentiable with injective differential at the points of measurable sets
`U j ⊆ ℝ^k`, and an almost everywhere measurable multiplicity on the union of the images
`f j (U j)`, with the tangent planes of the pieces
(`TauCeti.grassmannBundle.isRectifiable_iff_exists_immersions`, and
`TauCeti.grassmannBundle.isIntegerRectifiable_iff_exists_immersions` for integral varifolds). The
pieces need not be injective, nor their images disjoint. The varifolds given by immersed pieces of
any second countable `k`-dimensional manifold without boundary, in place of `ℝ^k`, are rectifiable
too, and the maps `f j` only need an injective differential within `U j`
(`TauCeti.grassmannBundle.IsRectifiable.of_immersions`). Both classes are closed under sums, under
multiples (by integers for integral varifolds) and under restriction to a measurable set.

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

/-- The varifold `v(S, θ)` is rectifiable, for a countably `k`-rectifiable null-measurable `S` and
a multiplicity `θ` that is almost everywhere measurable on `S`. -/
theorem isRectifiable_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hθ : AEMeasurable θ (μHE[k].restrict S)) :
    IsRectifiable (rectifiableVarifold I k S θ) :=
  ⟨S, θ, hS, hSm, hθ, rfl⟩

/-- An integral varifold is rectifiable. -/
theorem IsIntegerRectifiable.isRectifiable (hV : IsIntegerRectifiable V) : IsRectifiable V := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := hV
  exact ⟨S, _, hS, hSm, measurable_from_nat.comp_aemeasurable hθ, rfl⟩

/-- The zero varifold is integral. -/
theorem IsIntegerRectifiable.zero :
    IsIntegerRectifiable (0 : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :=
  ⟨∅, 0, .empty, .empty, aemeasurable_const,
    (rectifiableVarifold_eq_zero_of_null measure_empty).symm⟩

/-- The zero varifold is rectifiable. -/
theorem IsRectifiable.zero :
    IsRectifiable (0 : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :=
  IsIntegerRectifiable.zero.isRectifiable

/-- A multiple of a rectifiable varifold is rectifiable. -/
theorem IsRectifiable.smul (c : ℝ≥0∞) (h : IsRectifiable V) : IsRectifiable (c • V) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  exact ⟨S, c • θ, hS, hSm, hθ.const_smul c,
    (rectifiableVarifold_smul_of_aemeasurable hθ c).symm⟩

/-- An integer multiple of an integral varifold is integral. -/
theorem IsIntegerRectifiable.smul (n : ℕ) (h : IsIntegerRectifiable V) :
    IsIntegerRectifiable ((n : ℝ≥0∞) • V) := by
  obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := h
  refine ⟨S, fun x ↦ n * θ x, hS, hSm,
    (measurable_from_nat (f := fun m : ℕ ↦ n * m)).comp_aemeasurable hθ, ?_⟩
  rw [← rectifiableVarifold_smul (ENNReal.natCast_ne_top n)]
  congr 1
  ext x
  simp

/-! ### Weights -/

/-- The weight of a rectifiable `k`-varifold is absolutely continuous with respect to `μHE[k]`. -/
theorem IsRectifiable.weight_absolutelyContinuous (hV : IsRectifiable V) :
    weight V ≪ μHE[k] := by
  obtain ⟨S, θ, -, -, -, rfl⟩ := hV
  exact (weight_rectifiableVarifold_le.absolutelyContinuous.trans
    (withDensity_absolutelyContinuous _ _)).trans Measure.restrict_le_self.absolutelyContinuous

/-- The weight of a rectifiable `k`-varifold is carried by a measurable countably `k`-rectifiable
set. -/
theorem IsRectifiable.exists_weight_compl_eq_zero (hV : IsRectifiable V) :
    ∃ S : Set M, CountablyRectifiable k S ∧ MeasurableSet S ∧ weight V Sᶜ = 0 := by
  obtain ⟨S, θ, hS, hSm, -, rfl⟩ := hV
  obtain ⟨S₀, hS₀, hS₀m, hS₀ae⟩ := hSm.exists_measurable_subset_ae_eq
  refine ⟨S₀, hS.mono hS₀, hS₀m, (weight_rectifiableVarifold_le.absolutelyContinuous.trans
    (withDensity_absolutelyContinuous _ _)) ?_⟩
  rw [← Measure.restrict_congr_set hS₀ae, Measure.restrict_apply hS₀m.compl, compl_inter_self,
    measure_empty]

/-! ### Uniqueness of the multiplicity and of the varifold

From here on `M` is second countable and without boundary. -/

variable [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SecondCountableTopology M] [I.Boundaryless]

/-- Let `S` be countably `k`-rectifiable and null-measurable, and let `θ` be almost everywhere
measurable on `S`. The varifold `v(S, θ)` is integral exactly when `θ` is integer-valued at almost
every point of `S`. -/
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
    refine ⟨S, _, hS, hSm, hθ', rectifiableVarifold_congr hS hSm .rfl ?_⟩
    filter_upwards [h] with x hx hxS
    obtain ⟨n, hn⟩ := hx hxS.1
    rw [hn]
    simp

/-- **A rectifiable varifold is determined by its weight.** -/
theorem IsRectifiable.eq_of_weight_eq (h₁ : IsRectifiable V₁) (h₂ : IsRectifiable V₂)
    (h : weight V₁ = weight V₂) : V₁ = V₂ := by
  obtain ⟨S₁, θ₁, hS₁, hS₁m, -, rfl⟩ := h₁
  obtain ⟨S₂, θ₂, hS₂, hS₂m, -, rfl⟩ := h₂
  exact rectifiableVarifold_eq_of_weight_eq hS₁ hS₁m hS₂ hS₂m h

/-! ### Sums and restrictions -/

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
  obtain ⟨S', θ', hS'S, hS'm, hθ', hpos, hae⟩ := hθ.exists_measurable_indicator_ae_eq hSm
    (measurableSet_singleton ∞).compl
    ((ae_restrict_iff'₀ hSm).2 (htop.mono fun x hx hxS ↦ (hx hxS).ne))
  have hS' : CountablyRectifiable k S' := hS.mono hS'S
  have hVS' : V = rectifiableVarifold I k S' θ' := hVS.trans <|
    (rectifiableVarifold_eq_iff hS hSm hθ hS' hS'm.nullMeasurableSet hθ'.aemeasurable).2 hae
  have hfin : IsFiniteMeasureOnCompacts (rectifiableVarifold I k S' θ') := hVS' ▸ ‹_›
  exact ⟨S', θ', hS', hS'm, hθ', hpos,
    (isFiniteMeasureOnCompacts_rectifiableVarifold_iff hS' hS'm.nullMeasurableSet).1 hfin, hVS'⟩

/-! ### Varifolds of immersed pieces -/

section Pieces

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {ι : Type*} [Countable ι] {f : ι → N → M} {U : ι → Set N}
  {f' : ∀ j y, TangentSpace J y →L[ℝ] TangentSpace I (f j y)} (hk : finrank ℝ F = k)
  (hU : ∀ j, MeasurableSet (U j))
  (hd : ∀ j, ∀ y ∈ U j, HasMFDerivWithinAt J I (f j) (U j) y (f' j y))
  (hi : ∀ j, ∀ y ∈ U j, Injective (f' j y))
include hk hU hd hi

/-- **Rectifiable varifolds from immersed pieces.** Let `N` be a second countable manifold
without boundary, of dimension `k`, let `f j : N → M` be countably many maps with an injective
differential `f' j y` within a measurable set `U j ⊆ N` at every point `y ∈ U j`, and let `S` be the
union of the images `f j (U j)`. If the weight of `V` is `θ μHE[k]⌞S` and the plane of `V`-almost
every point is the range of some `f' j y` at a point `y ∈ U j` over the base point, then
`V = v(S, θ)`. No choice of the piece `j` enters the conclusion, because the tangent planes of two
pieces agree at almost every common point. -/
theorem eq_rectifiableVarifold_of_immersions
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ)
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ y ∈ U j, f j y = p.val.proj ∧
      (p.val.snd.range : Submodule ℝ E) = (f' j y).range) :
    V = rectifiableVarifold I k (⋃ j, f j '' U j) θ := by
  have hS : CountablyRectifiable k (⋃ j, f j '' U j) := .iUnion fun j ↦
    Manifold.countablyRectifiable_image_of_hasMFDerivWithinAt hk (hd j)
  have hSm := MeasurableSet.iUnion fun j ↦
    Manifold.measurableSet_image_of_injective_mfderiv (hU j) (hd j) (hi j)
  obtain ⟨T, hT⟩ := Manifold.exists_isTangentPlaneField I hS hSm.nullMeasurableSet
  refine (eq_rectifiableVarifold_iff hS hSm.nullMeasurableSet hT).2 ⟨hw, ?_⟩
  subst hk
  have htan := ae_all_iff.2 fun j ↦
    hT.ae_eq_range_mfderiv (hU j) (hd j) (hi j) (subset_iUnion (fun j ↦ f j '' U j) j)
  have hac : weight V ≪ μHE[finrank ℝ F] := hw ▸ (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [hV, ae_proj_of_ae_weight (hac.ae_le htan)] with p ⟨j, y, hy, hyp, hpy⟩ hp
  refine Eq.trans hpy ((hp j y hy hyp).symm.trans ?_)
  -- The tangent spaces at `f j y` and at the base point of `p` are the model space.
  exact congrArg (β := Submodule ℝ E) (fun x : M ↦ T x) hyp

/-- **Rectifiable varifolds from immersed pieces.** Let `N` be a second countable manifold
without boundary, of dimension `k`, and let `f j : N → M` be countably many maps with an injective
differential within a measurable set `U j ⊆ N` at every point of `U j`. If the weight of `V` is
`θ μHE[k]` on the union of the images `f j (U j)`, for a multiplicity `θ` that is almost everywhere
measurable there, and almost every plane of `V` is the tangent plane of some piece, then `V` is
rectifiable. -/
theorem IsRectifiable.of_immersions (hθ : AEMeasurable θ (μHE[k].restrict (⋃ j, f j '' U j)))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ)
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ y ∈ U j, f j y = p.val.proj ∧
      (p.val.snd.range : Submodule ℝ E) = (f' j y).range) :
    IsRectifiable V :=
  ⟨_, θ, .iUnion fun j ↦ Manifold.countablyRectifiable_image_of_hasMFDerivWithinAt hk (hd j),
    (MeasurableSet.iUnion fun j ↦
      Manifold.measurableSet_image_of_injective_mfderiv (hU j) (hd j) (hi j)).nullMeasurableSet, hθ,
    eq_rectifiableVarifold_of_immersions hk hU hd hi hw hV⟩

/-- **Integral varifolds from immersed pieces.** The case of
`TauCeti.grassmannBundle.IsRectifiable.of_immersions` where the multiplicity, which is still almost
everywhere measurable on the union of the images, has values in `ℕ`. -/
theorem IsIntegerRectifiable.of_immersions {n : M → ℕ}
    (hn : AEMeasurable n (μHE[k].restrict (⋃ j, f j '' U j)))
    (hw : weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity fun x ↦ (n x : ℝ≥0∞))
    (hV : ∀ᵐ p ∂V, ∃ j, ∃ y ∈ U j, f j y = p.val.proj ∧
      (p.val.snd.range : Submodule ℝ E) = (f' j y).range) :
    IsIntegerRectifiable V :=
  ⟨_, n, .iUnion fun j ↦ Manifold.countablyRectifiable_image_of_hasMFDerivWithinAt hk (hd j),
    (MeasurableSet.iUnion fun j ↦
      Manifold.measurableSet_image_of_injective_mfderiv (hU j) (hd j) (hi j)).nullMeasurableSet, hn,
    eq_rectifiableVarifold_of_immersions hk hU hd hi hw hV⟩

end Pieces

/-- For a countably `k`-rectifiable null-measurable `S`, the varifold `v(S, θ)` is given by immersed
pieces of `S`, with the multiplicity `θ`. -/
private theorem exists_immersions (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (EuclideanSpace ℝ (Fin k)))
      (f : ι → EuclideanSpace ℝ (Fin k) → M), (∀ j, MeasurableSet (U j)) ∧
      (∀ j, ∀ u ∈ U j, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u) ∧
      (∀ j, ∀ u ∈ U j, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u)) ∧
      ⋃ j, f j '' U j ⊆ S ∧
      weight (rectifiableVarifold I k S θ) = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ ∧
      ∀ᵐ p ∂rectifiableVarifold I k S θ, ∃ j, ∃ u ∈ U j, f j u = p.val.proj ∧
        (p.val.snd.range : Submodule ℝ E) =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range := by
  obtain ⟨ι, _, U, f, hU, hf, hfS, hnull⟩ := Manifold.exists_immersed_cover I hS hSm
  obtain ⟨T, hT⟩ := Manifold.exists_isTangentPlaneField I hS hSm
  have hd (j u) (hu : u ∈ U j) := (hf j u hu).1
  have hi (j u) (hu : u ∈ U j) := (hf j u hu).2
  have hm := MeasurableSet.iUnion fun j ↦
    Manifold.measurableSet_image_of_injective_mfderiv (hU j)
      (fun u hu ↦ (hd j u hu).hasMFDerivAt.hasMFDerivWithinAt) (hi j)
  have hw : weight (rectifiableVarifold I k S θ) =
      (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ := by
    rw [weight_rectifiableVarifold hS hSm, Measure.restrict_congr_set (ae_eq_set.2
      ⟨hnull, by rw [sdiff_eq_empty.2 (iUnion_subset hfS), measure_empty]⟩)]
  have hac := hw ▸ withDensity_absolutelyContinuous (μHE[k].restrict (⋃ j, f j '' U j)) θ
  refine ⟨ι, ‹_›, U, f, hU, hd, hi, iUnion_subset hfS, hw, ?_⟩
  have htan := ae_all_iff.2 fun j ↦
    Manifold.isTangentPlaneField_iff.1 hT (f j) (U j) (hU j) (hf j) (hfS j)
  filter_upwards [ae_range_eq_rectifiableVarifold hS hSm hT, ae_proj_of_ae_weight
    (hac.ae_le ((ae_restrict_mem hm).and (ae_restrict_of_ae htan)))] with p hp hp'
  obtain ⟨j, u, hu, hup⟩ := mem_iUnion.1 hp'.1
  refine ⟨j, u, hu, hup, Eq.trans hp (Eq.trans ?_ (hp'.2 j u hu hup))⟩
  -- The tangent spaces at `f j u` and at the base point of `p` are the model space.
  exact congrArg (β := Submodule ℝ E) (fun x : M ↦ T x) hup.symm

/-- **Rectifiable varifolds and immersed pieces.** A `k`-varifold `V` on `M` is rectifiable exactly
when there are countably many maps `f j` that are differentiable with injective differential at the
points of measurable sets `U j ⊆ ℝ^k`, and an almost everywhere measurable multiplicity `θ` on the
union of the images `f j (U j)`, such that the weight of `V` is `θ μHE[k]` on this union and almost
all planes of `V` are tangent planes of the pieces. -/
theorem isRectifiable_iff_exists_immersions : IsRectifiable V ↔
    ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (EuclideanSpace ℝ (Fin k)))
      (f : ι → EuclideanSpace ℝ (Fin k) → M) (θ : M → ℝ≥0∞), (∀ j, MeasurableSet (U j)) ∧
      (∀ j, ∀ u ∈ U j, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u) ∧
      (∀ j, ∀ u ∈ U j, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u)) ∧
      AEMeasurable θ (μHE[k].restrict (⋃ j, f j '' U j)) ∧
      weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity θ ∧
      ∀ᵐ p ∂V, ∃ j, ∃ u ∈ U j, f j u = p.val.proj ∧ (p.val.snd.range : Submodule ℝ E) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range := by
  refine ⟨?_, fun ⟨_, _, _, _, _, hU, hd, hi, hθ, hw, hV⟩ ↦
    .of_immersions finrank_euclideanSpace_fin hU
      (fun j u hu ↦ (hd j u hu).hasMFDerivAt.hasMFDerivWithinAt) hi hθ hw hV⟩
  rintro ⟨S, θ, hS, hSm, hθ, rfl⟩
  obtain ⟨ι, _, U, f, hU, hd, hi, hsub, hw, hV⟩ := exists_immersions (I := I) (θ := θ) hS hSm
  exact ⟨ι, ‹_›, U, f, θ, hU, hd, hi, hθ.mono_measure (Measure.restrict_mono_set _ hsub), hw, hV⟩

/-- **Integral varifolds and immersed pieces.** A `k`-varifold on `M` is integral exactly when it is
given by countably many immersed pieces, as in
`TauCeti.grassmannBundle.isRectifiable_iff_exists_immersions`, and an almost everywhere measurable
multiplicity with values in `ℕ`. -/
theorem isIntegerRectifiable_iff_exists_immersions : IsIntegerRectifiable V ↔
    ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (EuclideanSpace ℝ (Fin k)))
      (f : ι → EuclideanSpace ℝ (Fin k) → M) (θ : M → ℕ), (∀ j, MeasurableSet (U j)) ∧
      (∀ j, ∀ u ∈ U j, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u) ∧
      (∀ j, ∀ u ∈ U j, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u)) ∧
      AEMeasurable θ (μHE[k].restrict (⋃ j, f j '' U j)) ∧
      weight V = (μHE[k].restrict (⋃ j, f j '' U j)).withDensity (fun x ↦ (θ x : ℝ≥0∞)) ∧
      ∀ᵐ p ∂V, ∃ j, ∃ u ∈ U j, f j u = p.val.proj ∧ (p.val.snd.range : Submodule ℝ E) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f j) u).range := by
  refine ⟨?_, fun ⟨_, _, _, _, _, hU, hd, hi, hθ, hw, hV⟩ ↦
    .of_immersions finrank_euclideanSpace_fin hU
      (fun j u hu ↦ (hd j u hu).hasMFDerivAt.hasMFDerivWithinAt) hi hθ hw hV⟩
  rintro ⟨S, θ, hS, hSm, hθ, rfl⟩
  obtain ⟨ι, _, U, f, hU, hd, hi, hsub, hw, hV⟩ :=
    exists_immersions (I := I) (θ := fun x ↦ (θ x : ℝ≥0∞)) hS hSm
  exact ⟨ι, ‹_›, U, f, θ, hU, hd, hi, hθ.mono_measure (Measure.restrict_mono_set _ hsub), hw, hV⟩

end TauCeti.grassmannBundle
