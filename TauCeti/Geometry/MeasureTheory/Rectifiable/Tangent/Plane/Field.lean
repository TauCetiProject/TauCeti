/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Basic
public import TauCeti.Topology.Grassmannian.StarProjection.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Subspace
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Submodule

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

Every countably `k`-rectifiable null-measurable set has a tangent plane field that is measurable as
a map to the Grassmannian (`TauCeti.CountablyRectifiable.exists_measurable_isTangentPlaneField`).
These fields are the planes of rectifiable varifolds. When `μHE[k]⌞S` is locally finite the field
can be chosen among the approximate tangent planes of `S` itself
(`TauCeti.CountablyRectifiable.exists_measurable_approximate_tangent_planeField`); this
construction is adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/9345c162f51f890d33c595777a7136b9092dad5f/ForTauCeti/Geometry/MeasureTheory/Varifold/RectifiablePlane.lean).

## Main declarations

* `TauCeti.IsTangentPlaneField`: tangent plane fields.
* `TauCeti.IsTangentPlaneField.ae_eq_of_mem_inter`: almost everywhere uniqueness.
* `TauCeti.isTangentPlaneField_iUnion_iff`: a field is tangent to a countable union exactly when it
  is tangent to every piece.
* `TauCeti.IsTangentPlaneField.ae_eq_range_fderiv`: the tangent planes of an immersed piece.
* `TauCeti.CountablyRectifiable.exists_measurable_isTangentPlaneField`: existence of a measurable
  tangent plane field.
* `Submodule.isTangentPlaneField`: a subspace has the constant tangent plane field given by
  itself; `Euclidean.grassmannian.isTangentPlaneField_range` restates it for the range of a
  `k`-plane `T ∈ G(E, k)`, which is also countably `k`-rectifiable and closed, with `μHE[k]`
  locally finite on it (`Euclidean.grassmannian.countablyRectifiable_range`,
  `Euclidean.grassmannian.nullMeasurableSet_range`,
  `Euclidean.grassmannian.isLocallyFiniteMeasure_restrict_range`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11 (approximate tangent spaces) and §15
  (rectifiable varifolds).
-/

public section

open Filter Function Metric MeasureTheory Measure Module Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {S S₁ S₂ : Set E} {T T₁ T₂ : E → Submodule ℝ E}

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
  have h : ∀ᵐ x ∂μHE[k], x ∈ S₁ ∩ S₂ → T₁ x = T₂ x := by
    refine hS.ae_of_forall_finite (hS₁m.inter hS₂m) fun A hA hAm hAfin ↦ ?_
    have : IsFiniteMeasure (μHE[k].restrict A) := isFiniteMeasure_restrict.2 hAfin
    filter_upwards [hT₁ A (hA.trans inter_subset_left) hAm hAfin,
      hT₂ A (hA.trans inter_subset_right) hAm hAfin,
      (hS.mono hA).ae_existsUnique_isApproximateTangentPlane hAm] with x h₁ h₂ huniq hx
    exact (huniq hx).unique (h₁ hx) (h₂ hx)
  exact h.mono fun x hx hx₁ hx₂ ↦ hx ⟨hx₁, hx₂⟩

/-- Two tangent plane fields of a rectifiable set agree almost everywhere on it. -/
theorem ae_eq (hT₁ : IsTangentPlaneField k S T₁) (hT₂ : IsTangentPlaneField k S T₂)
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ S → T₁ x = T₂ x :=
  (hT₁.ae_eq_of_mem_inter hT₂ hS hSm hSm).mono fun _ h hx ↦ h hx hx

/-- Almost everywhere on `S`, a tangent plane field takes `k`-dimensional values. -/
theorem ae_finrank_eq (hT : IsTangentPlaneField k S T) (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) : ∀ᵐ x ∂μHE[k], x ∈ S → finrank ℝ (T x) = k :=
  hS.ae_of_forall_finite hSm fun A hA hAm hAfin ↦
    (hT A hA hAm hAfin).mono fun _ hx hxA ↦ (hx hxA).finrank_eq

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

variable {f : EuclideanSpace ℝ (Fin k) → E}
  {f' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] E}
  {U : Set (EuclideanSpace ℝ (Fin k))}

/-- **Tangent planes of an immersed piece.** If `f` immerses a measurable set `U ⊆ ℝ^k` into `S`,
then at almost every point `x` of `f '' U` the plane of a tangent plane field of `S` is the range of
the derivative of `f` within `U` at every `u ∈ U` over `x`. In particular two sheets through `x`
have the same tangent plane there, for almost every `x`. -/
theorem IsTangentPlaneField.ae_eq_range_fderiv (hT : IsTangentPlaneField k S T)
    (hU : MeasurableSet U) (hd : ∀ u ∈ U, HasFDerivWithinAt f (f' u) U u)
    (hi : ∀ u ∈ U, Injective (f' u)) (hS : f '' U ⊆ S) :
    ∀ᵐ x ∂μHE[k], ∀ u ∈ U, f u = x → T x = (f' u).range := by
  obtain ⟨B, K, L, hB, h⟩ := exists_bilipschitz_cover_of_injective_fderiv hU hd hi
  have hpiece (p : ℕ × ℕ) : ∀ᵐ x ∂μHE[k], ∀ u ∈ B p, f u = x → T x = (f' u).range := by
    obtain ⟨-, hBK, hBL, hfBm, hfin⟩ := h p
    have hBU : B p ⊆ U := hB ▸ subset_iUnion B p
    have : IsFiniteMeasure (μHE[k].restrict (f '' B p)) := isFiniteMeasure_restrict.2 hfin
    filter_upwards [hT _ ((image_mono hBU).trans hS) hfBm.nullMeasurableSet hfin,
      (CountablyRectifiable.of_lipschitzOnWith
        hBK).ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hfBm.nullMeasurableSet]
      with x hx hdens u hu hux
    subst hux
    have hxB := mem_image_of_mem f hu
    have hrange : finrank ℝ (f' u).range = k :=
      (LinearMap.finrank_range_of_inj (hi u (hBU hu))).trans finrank_euclideanSpace_fin
    exact hBK.eq_range_of_densityZeroOutsideCones finrank_euclideanSpace_fin hBL hu
      ((hd u (hBU hu)).mono hBU) hrange (hdens hxB) (by simp) (hx hxB).finrank_eq
      (hx hxB).densityZeroOutsideCones
  filter_upwards [ae_all_iff.2 hpiece] with x hx u hu hux
  obtain ⟨p, hp⟩ := mem_iUnion.1 (hB ▸ hu)
  exact hx p u hp hux

end Immersion

/-! ### Measurable tangent plane fields -/

section Measurable

open Euclidean

/-- A countably rectifiable set with locally finite Hausdorff measure has a measurable
Grassmannian-valued approximate tangent plane field. -/
theorem CountablyRectifiable.exists_measurable_approximate_tangent_planeField
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict S)] (P₀ : grassmannian ℝ E k) :
    ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      ∀ᵐ x ∂μHE[k], x ∈ S → ∃ U : Submodule ℝ E,
        (P x).val = U.starProjection ∧ IsApproximateTangentPlane k S x U := by
  classical
  obtain ⟨Q, hQ, hQS⟩ := hS.exists_measurable_approximate_tangent_projection hSm
  let R (x : E) : grassmannian ℝ E k :=
    if hx : Q x ∈ grassmannian ℝ E k then ⟨Q x, hx⟩ else P₀
  have hM : MeasurableSet {x | Q x ∈ grassmannian ℝ E k} :=
    isClosed_grassmannian.measurableSet.preimage hQ
  refine ⟨R, ?_, ?_⟩
  · apply Measurable.subtype_mk (f := fun x ↦ (R x).val)
    have heq : (fun x ↦ (R x).val) = {x | Q x ∈ grassmannian ℝ E k}.piecewise Q
        (fun _ ↦ P₀.val) := by
      funext x
      by_cases hx : Q x ∈ grassmannian ℝ E k <;> simp [R, hx]
    rw [heq]
    exact hQ.piecewise hM measurable_const
  · filter_upwards [hQS, hS.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hSm]
      with x hx hdens hxS
    obtain ⟨U, hU, hQU, hcone⟩ := hx hxS
    have hmem : Q x ∈ grassmannian ℝ E k := hQU ▸ grassmannian.starProjection_mem hU
    exact ⟨U, by simpa [R, hmem] using hQU,
      ⟨hU, by rw [(hdens hxS).limsup_eq]; exact zero_lt_one, hcone⟩⟩

/-- Every countably `k`-rectifiable null-measurable set has a measurable tangent plane field with
values in the Grassmannian. The point `P₀` only witnesses that the Grassmannian is nonempty. -/
theorem CountablyRectifiable.exists_measurable_isTangentPlaneField
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    (P₀ : grassmannian ℝ E k) :
    ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range := by
  obtain ⟨C, hCm, hCU, hCd, hC⟩ := hS.exists_iUnion_finite
  have hSC (n : ℕ) : NullMeasurableSet (S ∩ C n) μHE[k] := hSm.inter (hCm n).nullMeasurableSet
  have hfin (n : ℕ) : IsFiniteMeasure (μHE[k].restrict (S ∩ C n)) :=
    isFiniteMeasure_restrict.2 (hC n)
  -- On each piece of finite measure use the approximate tangent planes of the piece.
  choose Q hQm hQ using fun n ↦
    (hS.mono inter_subset_left).exists_measurable_approximate_tangent_planeField (hSC n) P₀
  have hQt (n : ℕ) : IsTangentPlaneField k (S ∩ C n) fun x ↦ (Q n x : E →L[ℝ] E).range := by
    refine isTangentPlaneField_of_ae_isApproximateTangentPlane (hS.mono inter_subset_left) ?_
    filter_upwards [hQ n] with x hx hxS
    obtain ⟨U, hU, hUt⟩ := hx hxS
    rwa [hU, Submodule.range_starProjection]
  obtain ⟨P, hPm, hP⟩ := exists_measurable_piecewise C hCm Q hQm fun i j hij x hx ↦
    absurd hx.2 (disjoint_left.1 (hCd hij) hx.1)
  refine ⟨P, hPm, ?_⟩
  have hSU : S = ⋃ n, S ∩ C n := by rw [← inter_iUnion, hCU, inter_univ]
  rw [hSU, isTangentPlaneField_iUnion_iff (fun n ↦ hS.mono inter_subset_left) hSC]
  exact fun n ↦ (hQt n).congr (.of_forall fun x hx ↦ by simp only [hP n hx.2])

/-- **The tangent planes of a subspace.** A subspace `U` has the constant tangent plane field `U`,
in its own dimension. -/
theorem _root_.Submodule.isTangentPlaneField (U : Submodule ℝ E) :
    IsTangentPlaneField (finrank ℝ U) U fun _ ↦ U :=
  isTangentPlaneField_of_ae_isApproximateTangentPlane U.countablyRectifiable
    (.of_forall fun _ hx ↦ (U.isApproximateTangentPlane_iff hx).2 rfl)

end Measurable

end TauCeti

/-! ### The range of a plane of the Grassmannian -/

namespace Euclidean.grassmannian

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- The range of a `k`-plane `T ∈ G(E, k)` is countably `k`-rectifiable. -/
theorem countablyRectifiable_range (T : grassmannian ℝ E k) :
    CountablyRectifiable k ((T : E →L[ℝ] E).range : Set E) := by
  simpa [grassmannian.finrank_range T.property] using (T : E →L[ℝ] E).range.countablyRectifiable

/-- The range of a `k`-plane `T ∈ G(E, k)` is `μHE[k]`-null-measurable. -/
theorem nullMeasurableSet_range (T : grassmannian ℝ E k) :
    NullMeasurableSet ((T : E →L[ℝ] E).range : Set E) μHE[k] :=
  (T : E →L[ℝ] E).range.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet

/-- The range of a `k`-plane `T ∈ G(E, k)` has the constant tangent plane field given by itself. -/
theorem isTangentPlaneField_range (T : grassmannian ℝ E k) :
    IsTangentPlaneField k ((T : E →L[ℝ] E).range : Set E)
      fun _ ↦ (T : E →L[ℝ] E).range := by
  simpa [grassmannian.finrank_range T.property] using (T : E →L[ℝ] E).range.isTangentPlaneField

/-- The measure `μHE[k]` is locally finite on the range of a `k`-plane `T ∈ G(E, k)`. -/
instance isLocallyFiniteMeasure_restrict_range (T : grassmannian ℝ E k) :
    IsLocallyFiniteMeasure (μHE[k].restrict ((T : E →L[ℝ] E).range : Set E)) := by
  have h : IsLocallyFiniteMeasure (μHE[finrank ℝ (T : E →L[ℝ] E).range].restrict
    ((T : E →L[ℝ] E).range : Set E)) := inferInstance
  rwa [grassmannian.finrank_range T.property] at h

end Euclidean.grassmannian
