/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane

/-!
# Tangent plane fields of rectifiable sets without local finiteness

The approximate tangent plane of a countably `k`-rectifiable set `S` at a point is defined by the
densities of `S`, and it is known to exist almost everywhere when `μHE[k]` is locally finite on `S`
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

* `TauCeti.CountablyRectifiable.ae_isApproximateTangentPlane_of_subset`: at almost every point of a
  rectifiable subset `B` of finite measure, the approximate tangent planes of a larger set are
  those of `B`.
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

/-! ### Approximate tangent planes of subsets -/

/-- At almost every point of a countably `k`-rectifiable null-measurable set `B` of finite measure,
every approximate tangent plane of a set `A ⊇ B` is one of `B`. No finiteness of `A` is needed. -/
theorem CountablyRectifiable.ae_isApproximateTangentPlane_of_subset
    (hB : CountablyRectifiable k B) (hBm : NullMeasurableSet B μHE[k]) (hBfin : μHE[k] B ≠ ∞)
    (hBA : B ⊆ A) :
    ∀ᵐ x ∂μHE[k], x ∈ B → ∀ P : Submodule ℝ E,
      IsApproximateTangentPlane k A x P → IsApproximateTangentPlane k B x P := by
  have : IsFiniteMeasure (μHE[k].restrict B) := isFiniteMeasure_restrict.2 hBfin
  filter_upwards [hB.ae_existsUnique_isApproximateTangentPlane hBm,
    hB.ae_eq_of_densityZeroOutsideCones hBm] with x hex huniq hx P hP
  obtain ⟨Q, hQ, -⟩ := hex hx
  rwa [huniq hx P Q hP.finrank_eq hQ.finrank_eq (hP.densityZeroOutsideCones.mono hBA)
    hQ.densityZeroOutsideCones]

/-- At almost every point of a null-measurable subset `B` of a countably `k`-rectifiable set `A` of
finite measure, `B` and `A` have the same approximate tangent planes. -/
theorem CountablyRectifiable.ae_isApproximateTangentPlane_iff_of_subset
    (hA : CountablyRectifiable k A) (hAm : NullMeasurableSet A μHE[k]) (hAfin : μHE[k] A ≠ ∞)
    (hBA : B ⊆ A) (hBm : NullMeasurableSet B μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ B → ∀ P : Submodule ℝ E,
      IsApproximateTangentPlane k B x P ↔ IsApproximateTangentPlane k A x P := by
  have hBfin : μHE[k] B ≠ ∞ := ne_top_of_le_ne_top hAfin (measure_mono hBA)
  have : IsFiniteMeasure (μHE[k].restrict A) := isFiniteMeasure_restrict.2 hAfin
  have : IsFiniteMeasure (μHE[k].restrict B) := isFiniteMeasure_restrict.2 hBfin
  filter_upwards [hA.ae_existsUnique_isApproximateTangentPlane hAm,
    (hA.mono hBA).ae_existsUnique_isApproximateTangentPlane hBm,
    (hA.mono hBA).ae_isApproximateTangentPlane_of_subset hBm hBfin hBA] with x hxA hxB hsub hx P
  obtain ⟨PA, hPA, -⟩ := hxA (hBA hx)
  obtain ⟨PB, -, hPB'⟩ := hxB hx
  have hAB : PA = PB := hPB' PA (hsub hx PA hPA)
  exact ⟨fun h ↦ ((hPB' P h).trans hAB.symm) ▸ hPA, hsub hx P⟩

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
  obtain ⟨C, hCm, hCU, -, hC⟩ := hS.exists_iUnion_finite
  have hpiece (n : ℕ) : ∀ᵐ x ∂μHE[k], x ∈ S₁ ∩ S₂ ∩ C n → T₁ x = T₂ x := by
    have : IsFiniteMeasure (μHE[k].restrict (S₁ ∩ S₂ ∩ C n)) := isFiniteMeasure_restrict.2 (hC n)
    have hm := (hS₁m.inter hS₂m).inter (hCm n).nullMeasurableSet
    filter_upwards [hT₁ _ (inter_subset_left.trans inter_subset_left) hm (hC n),
      hT₂ _ (inter_subset_left.trans inter_subset_right) hm (hC n),
      (hS.mono inter_subset_left).ae_existsUnique_isApproximateTangentPlane hm]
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
  obtain ⟨C, hCm, hCU, -, hC⟩ := hS.exists_iUnion_finite
  filter_upwards [ae_all_iff.2 fun n ↦
    hT _ inter_subset_left (hSm.inter (hCm n).nullMeasurableSet) (hC n)] with x hx hxS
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
  filter_upwards [hT, (hS.mono hA).ae_isApproximateTangentPlane_of_subset hAm hAfin hA]
    with x hx hsub hxA
  exact hsub hxA _ (hx (hA hxA))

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
    -- The parameters where the plane is wrong form a null set, so their image is null.
    let N := {u | u ∈ B p ∧ finrank ℝ (T (f u)) ≤ k ∧ T (f u) ≠ (fderiv ℝ f u).range}
    have hNv : volume N = 0 := measure_eq_zero_iff_ae_notMem.2 <| by
      filter_upwards [hae] with u hu ⟨huB, hk, hne⟩
      exact hne (hu huB (((fderiv ℝ f u).toLinearMap.normDet_ne_zero_tfae.out 1 5).2
        (hi u (hBU huB))) trivial hk)
    have hN : μHE[k] (f '' N) = 0 :=
      nonpos_iff_eq_zero.1 (((hBL.mono fun u (hu : u ∈ N) ↦ hu.1).euclideanHausdorffMeasure_image_le
        k).trans_eq (by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hNv, mul_zero]))
    filter_upwards [htan, measure_eq_zero_iff_ae_notMem.1 hN] with x hx hxN u hu hux
    subst hux
    by_contra hne
    exact hxN ⟨u, ⟨hu, (hx (mem_image_of_mem f hu)).finrank_eq.le, hne⟩, rfl⟩
  filter_upwards [ae_all_iff.2 hpiece] with x hx u hu hux
  obtain ⟨p, hp⟩ := mem_iUnion.1 (hB ▸ hu)
  exact hx p u hp hux

end Immersion

end TauCeti
