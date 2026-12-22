/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition

/-!
# Tangent plane fields of rectifiable sets without local finiteness

The approximate tangent plane of a countably `k`-rectifiable set `S` at a point is defined by the
densities of `S`, so it exists almost everywhere only when `μHE[k]` is locally finite on `S`
(`TauCeti.CountablyRectifiable.ae_existsUnique_isApproximateTangentPlane`). A rectifiable varifold
`v(S, θ)` asks only that `θ` be locally integrable on `S`, and then `μHE[k]⌞S` need not be locally
finite. This file provides the tangent planes in that generality.

A plane field `T` is a *tangent plane field* of `S` (`TauCeti.IsTangentPlaneField`) when `T x` is
the approximate tangent plane of `A` at `x` for almost every `x ∈ A`, for every null-measurable
`A ⊆ S` of finite measure. When `μHE[k]⌞S` is locally finite this is the field of approximate
tangent planes of `S` (`TauCeti.isTangentPlaneField_approximateTangentPlane`). Two tangent plane
fields of `S` agree almost everywhere on `S`, and more generally tangent plane fields of two
rectifiable sets agree almost everywhere on their intersection
(`TauCeti.IsTangentPlaneField.ae_eq_of_mem_inter`). On the image of an immersion `f` of a piece of
`ℝ^k` the tangent plane at `f u` is the range of the derivative of `f` at `u`
(`TauCeti.IsTangentPlaneField.ae_eq_range_fderiv`).

## Main declarations

* `TauCeti.CountablyRectifiable.sigmaFinite_restrict`: `μHE[k]` is σ-finite on a countably
  `k`-rectifiable set.
* `TauCeti.CountablyRectifiable.volume_eq_zero`: such a set is Lebesgue-null when `k < dim E`.
* `TauCeti.IsTangentPlaneField`: tangent plane fields.
* `TauCeti.IsTangentPlaneField.ae_eq_of_mem_inter`: almost everywhere uniqueness.
* `TauCeti.isTangentPlaneField_iUnion_iff`: a field is tangent to a countable union exactly when it
  is tangent to every piece.
* `TauCeti.IsTangentPlaneField.ae_eq_range_fderiv`: the tangent planes of an immersed piece.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11 (approximate tangent spaces) and §15
  (rectifiable varifolds).
-/

public section

open Filter Function Metric MeasureTheory Measure Module Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {S S₁ S₂ A B : Set E} {T T₁ T₂ : E → Submodule ℝ E}

/-! ### σ-finiteness -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem euclideanHausdorffMeasure_image_lt_top {f : EuclideanSpace ℝ (Fin k) → E}
    {C : Set (EuclideanSpace ℝ (Fin k))} {K : ℝ≥0} (hf : LipschitzOnWith K f C)
    (hC : volume C ≠ ∞) : μHE[k] (f '' C) < ∞ := by
  rw [euclideanHausdorffMeasure_lt_top_iff]
  refine (hf.hausdorffMeasure_image_le k.cast_nonneg).trans_lt (ENNReal.mul_lt_top (by simp) ?_)
  rw [← euclideanHausdorffMeasure_lt_top_iff, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact hC.lt_top

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem euclideanHausdorffMeasure_image_eq_zero {f : EuclideanSpace ℝ (Fin k) → E}
    {N : Set (EuclideanSpace ℝ (Fin k))} {K : ℝ≥0} (hf : LipschitzOnWith K f N)
    (hN : volume N = 0) : μHE[k] (f '' N) = 0 := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    euclideanHausdorffMeasure_eq_zero_iff] at hN
  rw [euclideanHausdorffMeasure_eq_zero_iff]
  simpa [hN] using hf.hausdorffMeasure_image_le (d := (k : ℝ)) k.cast_nonneg

/-- The `k`-dimensional Hausdorff measure is σ-finite on every countably `k`-rectifiable set. -/
theorem CountablyRectifiable.sigmaFinite_restrict (hS : CountablyRectifiable k S) :
    SigmaFinite (μHE[k].restrict S) := by
  obtain ⟨F, hF, hnull⟩ := hS.exists_lipschitzWith_cover
  choose K hK using hF
  let C (p : ℕ × ℕ) : Set E := F p.1 '' closedBall 0 p.2
  have hCU : ⋃ p, C p = ⋃ n, range (F n) := by
    simp_rw [C, iUnion_prod', ← image_iUnion, iUnion_closedBall_nat, image_univ]
  have hCm (p : ℕ × ℕ) : MeasurableSet (C p) :=
    ((isCompact_closedBall _ _).image (hK p.1).continuous).measurableSet
  refine sigmaFinite_of_countable (S := insert (⋃ p, C p)ᶜ (range C))
    ((countable_range C).insert _) ?_ (by rw [sUnion_insert, sUnion_range, compl_union_self])
  rintro _ (rfl | ⟨p, rfl⟩)
  · rw [Measure.restrict_apply (MeasurableSet.iUnion hCm).compl, hCU, inter_comm,
      ← Set.sdiff_eq, hnull]
    exact ENNReal.zero_lt_top
  · exact (restrict_apply_le _ _).trans_lt <| euclideanHausdorffMeasure_image_lt_top
      (hK p.1).lipschitzOnWith measure_closedBall_lt_top.ne

/-- A countably `k`-rectifiable subset of a space of dimension larger than `k` is Lebesgue-null. -/
theorem CountablyRectifiable.volume_eq_zero (hS : CountablyRectifiable k S)
    (hk : k < finrank ℝ E) : volume S = 0 := by
  have := hS.sigmaFinite_restrict
  have hU : S = ⋃ n, spanningSets (μHE[k].restrict S) n ∩ S := by
    rw [← iUnion_inter, iUnion_spanningSets, univ_inter]
  rw [hU]
  refine measure_iUnion_null fun n ↦ volume_eq_zero_of_euclideanHausdorffMeasure_ne_top hk ?_
  rw [← Measure.restrict_apply (measurableSet_spanningSets _ n)]
  exact (measure_spanningSets_lt_top _ n).ne

/-- A countably `k`-rectifiable null-measurable set is the union of countably many
null-measurable subsets of finite measure, cut out by measurable sets. -/
private theorem CountablyRectifiable.exists_iUnion_finite (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    ∃ C : ℕ → Set E, (∀ n, MeasurableSet (C n)) ∧ (⋃ n, C n) = univ ∧
      ∀ n, NullMeasurableSet (S ∩ C n) μHE[k] ∧ μHE[k] (S ∩ C n) ≠ ∞ := by
  have := hS.sigmaFinite_restrict
  refine ⟨spanningSets (μHE[k].restrict S), measurableSet_spanningSets _, iUnion_spanningSets _,
    fun n ↦ ⟨hSm.inter (measurableSet_spanningSets _ n).nullMeasurableSet, ?_⟩⟩
  rw [inter_comm, ← Measure.restrict_apply (measurableSet_spanningSets _ n)]
  exact (measure_spanningSets_lt_top _ n).ne

/-! ### Approximate tangent planes of subsets -/

/-- At almost every point of a null-measurable subset `B` of a countably `k`-rectifiable set `A` of
finite measure, `B` and `A` have the same approximate tangent planes. -/
theorem CountablyRectifiable.ae_isApproximateTangentPlane_iff_of_subset
    (hA : CountablyRectifiable k A) (hAm : NullMeasurableSet A μHE[k]) (hAfin : μHE[k] A ≠ ∞)
    (hBA : B ⊆ A) (hBm : NullMeasurableSet B μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ B → ∀ P : Submodule ℝ E,
      IsApproximateTangentPlane k B x P ↔ IsApproximateTangentPlane k A x P := by
  have : IsFiniteMeasure (μHE[k].restrict A) := isFiniteMeasure_restrict.2 hAfin
  have : IsFiniteMeasure (μHE[k].restrict B) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hAfin (measure_mono hBA))
  filter_upwards [hA.ae_existsUnique_isApproximateTangentPlane hAm,
    (hA.mono hBA).ae_existsUnique_isApproximateTangentPlane hBm,
    (hA.mono hBA).ae_eq_of_densityZeroOutsideCones hBm] with x hxA hxB huniq hx P
  obtain ⟨PA, hPA, hPA'⟩ := hxA (hBA hx)
  obtain ⟨PB, hPB, hPB'⟩ := hxB hx
  have hAB : PA = PB := huniq hx PA PB hPA.finrank_eq hPB.finrank_eq
    (hPA.densityZeroOutsideCones.mono hBA) hPB.densityZeroOutsideCones
  exact ⟨fun h ↦ hPB' P h ▸ hAB ▸ hPA, fun h ↦ hPA' P h ▸ hAB ▸ hPB⟩

/-! ### Tangent plane fields -/

/-- A plane field `T` is a **tangent plane field** of a set `S` when, for every null-measurable
subset `A` of `S` of finite `μHE[k]` measure, `T x` is the approximate tangent `k`-plane of `A` at
`x` for almost every `x ∈ A`. For a rectifiable `S` on which `μHE[k]` is only σ-finite, this
replaces the approximate tangent plane of `S` itself. -/
def IsTangentPlaneField (k : ℕ) (S : Set E) (T : E → Submodule ℝ E) : Prop :=
  ∀ A ⊆ S, NullMeasurableSet A μHE[k] → μHE[k] A ≠ ∞ →
    ∀ᵐ x ∂μHE[k], x ∈ A → IsApproximateTangentPlane k A x (T x)

omit [FiniteDimensional ℝ E] in
/-- The defining property of a tangent plane field. -/
theorem isTangentPlaneField_iff : IsTangentPlaneField k S T ↔
    ∀ A ⊆ S, NullMeasurableSet A μHE[k] → μHE[k] A ≠ ∞ →
      ∀ᵐ x ∂μHE[k], x ∈ A → IsApproximateTangentPlane k A x (T x) := Iff.rfl

namespace IsTangentPlaneField

omit [FiniteDimensional ℝ E] in
/-- A tangent plane field of a set is one of each of its subsets. -/
theorem mono (hT : IsTangentPlaneField k S T) (h : S₁ ⊆ S) : IsTangentPlaneField k S₁ T :=
  fun A hA ↦ hT A (hA.trans h)

omit [FiniteDimensional ℝ E] in
/-- A tangent plane field of a set is one of every set contained in it up to a null set. -/
theorem mono_ae (hT : IsTangentPlaneField k S T) (h : S₁ ≤ᵐ[μHE[k]] S) :
    IsTangentPlaneField k S₁ T := by
  intro A hA hAm hAfin
  have hnull : μHE[k] (A \ S) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hA) (ae_subset.1 h)
  have hAS : (A ∩ S : Set E) =ᵐ[μHE[k]] A := by
    rw [← sdiff_sdiff_right_self]
    exact sdiff_null_ae_eq_self hnull
  filter_upwards [hT (A ∩ S) inter_subset_right (hAm.congr hAS.symm)
    (by rwa [measure_congr hAS]), measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxn hxA
  exact (IsApproximateTangentPlane.congr_ae hAS).1 (hx ⟨hxA, by_contra fun h ↦ hxn ⟨hxA, h⟩⟩)

omit [FiniteDimensional ℝ E] in
/-- A field equal almost everywhere on `S` to a tangent plane field of `S` is one. -/
theorem congr (hT : IsTangentPlaneField k S T) (h : ∀ᵐ x ∂μHE[k], x ∈ S → T x = T₁ x) :
    IsTangentPlaneField k S T₁ := by
  intro A hA hAm hAfin
  filter_upwards [hT A hA hAm hAfin, h] with x hx hxT hxA
  exact hxT (hA hxA) ▸ hx hxA

/-- **Almost everywhere uniqueness of tangent planes.** Tangent plane fields of two sets agree at
almost every point of their intersection, as soon as one of the sets is rectifiable. -/
theorem ae_eq_of_mem_inter (hT₁ : IsTangentPlaneField k S₁ T₁) (hT₂ : IsTangentPlaneField k S₂ T₂)
    (hS₁ : CountablyRectifiable k S₁) (hS₁m : NullMeasurableSet S₁ μHE[k])
    (hS₂m : NullMeasurableSet S₂ μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ S₁ → x ∈ S₂ → T₁ x = T₂ x := by
  have hS := hS₁.mono (inter_subset_left (t := S₂))
  obtain ⟨C, -, hCU, hC⟩ := hS.exists_iUnion_finite (hS₁m.inter hS₂m)
  have hpiece (n : ℕ) : ∀ᵐ x ∂μHE[k], x ∈ S₁ ∩ S₂ ∩ C n → T₁ x = T₂ x := by
    have : IsFiniteMeasure (μHE[k].restrict (S₁ ∩ S₂ ∩ C n)) := isFiniteMeasure_restrict.2 (hC n).2
    filter_upwards [hT₁ _ (inter_subset_left.trans inter_subset_left) (hC n).1 (hC n).2,
      hT₂ _ (inter_subset_left.trans inter_subset_right) (hC n).1 (hC n).2,
      (hS.mono inter_subset_left).ae_existsUnique_isApproximateTangentPlane (hC n).1]
      with x h₁ h₂ huniq hx
    exact (huniq hx).unique (h₁ hx) (h₂ hx)
  filter_upwards [ae_all_iff.2 hpiece] with x hx hx₁ hx₂
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hCU ▸ mem_univ x)
  exact hx n ⟨⟨hx₁, hx₂⟩, hn⟩

/-- Two tangent plane fields of a rectifiable set agree almost everywhere on it. -/
theorem ae_eq (hT₁ : IsTangentPlaneField k S T₁) (hT₂ : IsTangentPlaneField k S T₂)
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ S → T₁ x = T₂ x :=
  (hT₁.ae_eq_of_mem_inter hT₂ hS hSm hSm).mono fun _ h hx ↦ h hx hx

/-- Almost everywhere on `S`, a tangent plane field takes `k`-dimensional values. -/
theorem ae_finrank_eq (hT : IsTangentPlaneField k S T) (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) : ∀ᵐ x ∂μHE[k], x ∈ S → finrank ℝ (T x) = k := by
  obtain ⟨C, -, hCU, hC⟩ := hS.exists_iUnion_finite hSm
  filter_upwards [ae_all_iff.2 fun n ↦ hT _ inter_subset_left (hC n).1 (hC n).2] with x hx hxS
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hCU ▸ mem_univ x)
  exact (hx n ⟨hxS, hn⟩).finrank_eq

end IsTangentPlaneField

/-- A plane field is tangent to a countable union of rectifiable sets exactly when it is tangent to
every one of them. -/
theorem isTangentPlaneField_iUnion_iff {ι : Type*} [Countable ι] {S : ι → Set E}
    (hS : ∀ i, CountablyRectifiable k (S i)) (hSm : ∀ i, NullMeasurableSet (S i) μHE[k]) :
    IsTangentPlaneField k (⋃ i, S i) T ↔ ∀ i, IsTangentPlaneField k (S i) T := by
  refine ⟨fun h i ↦ h.mono (subset_iUnion S i), fun h A hA hAm hAfin ↦ ?_⟩
  have hAr : CountablyRectifiable k A := (CountablyRectifiable.iUnion hS).mono hA
  have hpiece (i : ι) : ∀ᵐ x ∂μHE[k], x ∈ A ∩ S i → IsApproximateTangentPlane k A x (T x) := by
    filter_upwards [h i (A ∩ S i) inter_subset_right (hAm.inter (hSm i))
      (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)),
      hAr.ae_isApproximateTangentPlane_iff_of_subset hAm hAfin inter_subset_left
        (hAm.inter (hSm i))] with x hx hiff hxA
    exact (hiff hxA _).1 (hx hxA)
  filter_upwards [ae_all_iff.2 hpiece] with x hx hxA
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hA hxA)
  exact hx i ⟨hxA, hi⟩

/-- If `T x` is an approximate tangent plane of a rectifiable set `S` at almost every `x ∈ S`, then
`T` is a tangent plane field of `S`. No local finiteness of `μHE[k]` on `S` is needed. -/
theorem isTangentPlaneField_of_ae_isApproximateTangentPlane (hS : CountablyRectifiable k S)
    (hT : ∀ᵐ x ∂μHE[k], x ∈ S → IsApproximateTangentPlane k S x (T x)) :
    IsTangentPlaneField k S T := by
  intro A hA hAm hAfin
  have : IsFiniteMeasure (μHE[k].restrict A) := isFiniteMeasure_restrict.2 hAfin
  filter_upwards [hT, (hS.mono hA).ae_existsUnique_isApproximateTangentPlane hAm,
    (hS.mono hA).ae_eq_of_densityZeroOutsideCones hAm] with x hx hex huniq hxA
  obtain ⟨P, hP, -⟩ := hex hxA
  have hxS := hx (hA hxA)
  rwa [huniq hxA (T x) P hxS.finrank_eq hP.finrank_eq (hxS.densityZeroOutsideCones.mono hA)
    hP.densityZeroOutsideCones]

/-- When `μHE[k]` is locally finite on a rectifiable set `S`, the canonical approximate tangent
planes `approximateTangentPlane k S` form a tangent plane field of `S`. -/
theorem isTangentPlaneField_approximateTangentPlane (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) [IsLocallyFiniteMeasure (μHE[k].restrict S)] :
    IsTangentPlaneField k S (approximateTangentPlane k S) :=
  isTangentPlaneField_of_ae_isApproximateTangentPlane hS
    (hS.ae_isApproximateTangentPlane_approximateTangentPlane hSm)

/-! ### Immersed pieces -/

section Immersion

variable {f : EuclideanSpace ℝ (Fin k) → E} {U : Set (EuclideanSpace ℝ (Fin k))}

/-- An immersed piece is a countable union of measurable images of finite measure on each of which
the immersion is Lipschitz. -/
private theorem exists_lipschitzOnWith_cover_of_injective_fderiv (hU : MeasurableSet U)
    (hd : ∀ u ∈ U, DifferentiableAt ℝ f u) (hi : ∀ u ∈ U, Injective (fderiv ℝ f u)) :
    ∃ (B : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin k))) (K : ℕ × ℕ → ℝ≥0), (⋃ p, B p) = U ∧
      ∀ p, MeasurableSet (B p) ∧ LipschitzOnWith (K p) f (B p) ∧ MeasurableSet (f '' B p) ∧
        μHE[k] (f '' B p) ≠ ∞ := by
  obtain ⟨C, L, K, hC, -, hcov, hbi⟩ :=
    exists_partition_lipschitz_antilipschitz_of_hasFDerivWithinAt hU
      (fun u hu ↦ (hd u hu).hasFDerivAt.hasFDerivWithinAt) hi
  have hL (p : ℕ × ℕ) : LipschitzOnWith (L p.1) f (C p.1 ∩ closedBall 0 p.2) :=
    (lipschitzOnWith_iff_restrict.2 (hbi p.1).1).mono inter_subset_left
  have hm (p : ℕ × ℕ) := (hC p.1).inter (measurableSet_closedBall (x := 0) (ε := (p.2 : ℝ)))
  refine ⟨fun p ↦ C p.1 ∩ closedBall 0 p.2, fun p ↦ L p.1, ?_, fun p ↦ ⟨hm p, hL p, ?_, ?_⟩⟩
  · simp_rw [iUnion_prod', ← inter_iUnion, iUnion_closedBall_nat, inter_univ, hcov]
  · exact (hm p).image_of_continuousOn_injOn (hL p).continuousOn
      ((injOn_iff_injective.2 (hbi p.1).2.injective).mono inter_subset_left)
  · exact (euclideanHausdorffMeasure_image_lt_top (hL p) (ne_top_of_le_ne_top
      measure_closedBall_lt_top.ne (measure_mono inter_subset_right))).ne

/-- The image of a measurable set of parameters under an immersion is countably
`k`-rectifiable. -/
theorem CountablyRectifiable.of_injective_fderiv (hU : MeasurableSet U)
    (hd : ∀ u ∈ U, DifferentiableAt ℝ f u) (hi : ∀ u ∈ U, Injective (fderiv ℝ f u)) :
    CountablyRectifiable k (f '' U) := by
  obtain ⟨B, K, hB, h⟩ := exists_lipschitzOnWith_cover_of_injective_fderiv hU hd hi
  rw [← hB, image_iUnion]
  exact .iUnion fun p ↦ .of_lipschitzOnWith (h p).2.1

/-- The image of a measurable set of parameters under an immersion, injective or not, is
measurable. -/
theorem measurableSet_image_of_injective_fderiv (hU : MeasurableSet U)
    (hd : ∀ u ∈ U, DifferentiableAt ℝ f u) (hi : ∀ u ∈ U, Injective (fderiv ℝ f u)) :
    MeasurableSet (f '' U) := by
  obtain ⟨B, K, hB, h⟩ := exists_lipschitzOnWith_cover_of_injective_fderiv hU hd hi
  rw [← hB, image_iUnion]
  exact .iUnion fun p ↦ (h p).2.2.1

/-- **Tangent planes of an immersed piece.** If `f` immerses a measurable set `U ⊆ ℝ^k` into `S`,
then at almost every point `x` of `f '' U` the plane of a tangent plane field of `S` is the range of
the derivative of `f` at every `u ∈ U` over `x`. In particular two sheets through `x` have the same
tangent plane there, for almost every `x`. -/
theorem IsTangentPlaneField.ae_eq_range_fderiv (hT : IsTangentPlaneField k S T)
    (hU : MeasurableSet U) (hd : ∀ u ∈ U, DifferentiableAt ℝ f u)
    (hi : ∀ u ∈ U, Injective (fderiv ℝ f u)) (hS : f '' U ⊆ S) :
    ∀ᵐ x ∂μHE[k], ∀ u ∈ U, f u = x → T x = (fderiv ℝ f u).range := by
  obtain ⟨B, K, hB, h⟩ := exists_lipschitzOnWith_cover_of_injective_fderiv hU hd hi
  have hpiece (p : ℕ × ℕ) :
      ∀ᵐ x ∂μHE[k], ∀ u ∈ B p, f u = x → T x = (fderiv ℝ f u).range := by
    obtain ⟨hBm, hBL, hfBm, hfin⟩ := h p
    have hBU : B p ⊆ U := hB ▸ subset_iUnion B p
    have htan := hT _ ((image_mono hBU).trans hS) hfBm.nullMeasurableSet hfin
    have hae := (ae_restrict_iff' hBm).1 <|
      ae_eq_range_fderiv_of_densityZeroOutsideCones hBm (Q := T) (P := fun _ ↦ True)
        (htan.mono fun y hy hyB _ ↦ (hy hyB).densityZeroOutsideCones)
    have hN := euclideanHausdorffMeasure_image_eq_zero (hBL.mono inter_subset_left)
      (measure_mono_null (inter_subset_right (s := B p)) hae)
    filter_upwards [htan, measure_eq_zero_iff_ae_notMem.1 hN] with x hx hxN u hu hux
    subst hux
    by_contra hne
    refine hxN ⟨u, ⟨hu, fun hcon ↦ hne ?_⟩, rfl⟩
    exact hcon hu (((fderiv ℝ f u).toLinearMap.normDet_ne_zero_tfae.out 1 5).2 (hi u (hBU hu)))
      trivial (hx (mem_image_of_mem f hu)).finrank_eq.le
  filter_upwards [ae_all_iff.2 hpiece] with x hx u hu hux
  obtain ⟨p, hp⟩ := mem_iUnion.1 (hB ▸ hu)
  exact hx p u hp hux

end Immersion

end TauCeti
