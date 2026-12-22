/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Approximate
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Uniqueness

/-!
# Approximate tangent planes in an open set

Existence and almost-everywhere uniqueness of approximate tangent planes
(`Tangent/Approximate.lean`, `Tangent/Uniqueness.lean`) are stated for sets of locally finite
measure in the whole space. This file localizes them to a countably rectifiable set whose
intersections with the compact subsets of an open set `Ω` have finite measure, by covering `Ω` with
countably many balls compactly contained in `Ω`
(`TauCeti.CountablyRectifiable.ae_existsUnique_densityZeroOutsideCones`). As a consequence, at
almost every point of a null-measurable subset of such a set, the plane of the subset is the unique
plane of the larger set (`TauCeti.CountablyRectifiable.ae_densityZeroOutsideCones_of_subset`).
Applied to the union of two such sets, this shows that at almost every common point their planes
agree, and are planes of the union
(`TauCeti.CountablyRectifiable.ae_densityZeroOutsideCones_union`).

## Main declarations

* `TauCeti.CountablyRectifiable.ae_existsUnique_densityZeroOutsideCones`: approximate tangent
  planes exist and are unique almost everywhere on a countably rectifiable set of locally finite
  measure in an open set.
* `TauCeti.CountablyRectifiable.ae_densityZeroOutsideCones_of_subset`: the plane of a
  null-measurable subset of such a set is almost everywhere the unique plane of the larger set.
* `TauCeti.CountablyRectifiable.ae_densityZeroOutsideCones_union`: the planes of two such sets
  agree almost everywhere where the sets meet.

## References

* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 3, §1 (approximate tangent planes).
-/

public section

noncomputable section

open Set Filter Metric TopologicalSpace MeasureTheory Module
open scoped ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

/-- **Approximate tangent planes in an open set.** Let `S` be a null-measurable, countably
`k`-rectifiable set whose intersections with the compact subsets of an open set `Ω` have finite
`μHE[k]` measure. At almost every point of `S` in `Ω` there is a unique `k`-plane outside every
cone about which `S` has density zero. -/
theorem CountablyRectifiable.ae_existsUnique_densityZeroOutsideCones {Ω S : Set V} (hΩ : IsOpen Ω)
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → μHE[k] (S ∩ K) ≠ ∞) :
    ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S → ∃ P : Submodule ℝ V, finrank ℝ P = k ∧
      DensityZeroOutsideCones k S x P ∧
        ∀ Q : Submodule ℝ V, finrank ℝ Q = k → DensityZeroOutsideCones k S x Q → Q = P := by
  -- Cover `Ω` by countably many balls whose closures lie in `Ω`.
  have hr (x : Ω) : ∃ r > 0, closedBall (x : V) r ⊆ Ω := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x x.property
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr0 hrΩ using hr
  obtain ⟨T, hTc, hTU⟩ :=
    isOpen_iUnion_countable (fun x : Ω ↦ ball (x : V) (r x)) fun _ ↦ isOpen_ball
  -- On each closed ball the set has finite measure, where the existence and uniqueness theorems
  -- apply; inside the open ball the cone-density condition is that of `S`.
  have hpiece (c : Ω) : ∀ᵐ x ∂μHE[k], x ∈ ball (c : V) (r c) → x ∈ S →
      ∃ P : Submodule ℝ V, finrank ℝ P = k ∧ DensityZeroOutsideCones k S x P ∧
        ∀ Q : Submodule ℝ V, finrank ℝ Q = k → DensityZeroOutsideCones k S x Q → Q = P := by
    set Sc := S ∩ closedBall (c : V) (r c)
    have hfc : μHE[k] Sc ≠ ∞ := hfin _ (isCompact_closedBall _ _) (hrΩ c)
    have : IsFiniteMeasure (μHE[k].restrict Sc) := isFiniteMeasure_restrict.2 hfc
    have hSc : CountablyRectifiable k Sc := hS.mono inter_subset_left
    have hScm : NullMeasurableSet Sc μHE[k] :=
      hSm.inter isClosed_closedBall.measurableSet.nullMeasurableSet
    filter_upwards [hSc.ae_exists_submodule_densityZeroOutsideCones hScm,
      hSc.ae_eq_of_densityZeroOutsideCones hScm] with x hex huniq hxb hxS
    have hxSc : x ∈ Sc := ⟨hxS, ball_subset_closedBall hxb⟩
    have hδ : 0 < r c - dist x c := sub_pos.2 hxb
    have hiff (P : Submodule ℝ V) :
        DensityZeroOutsideCones k Sc x P ↔ DensityZeroOutsideCones k S x P :=
      densityZeroOutsideCones_inter_iff hδ (closedBall_subset_closedBall' (by linarith))
    obtain ⟨P, hP, hPc⟩ := hex hxSc
    exact ⟨P, hP, (hiff P).1 hPc, fun Q hQ hQc ↦ huniq hxSc Q P hQ hP ((hiff Q).2 hQc) hPc⟩
  have : Countable T := hTc.to_subtype
  filter_upwards [ae_all_iff.2 fun c : T ↦ hpiece c] with x hx hxΩ hxS
  have hxT : x ∈ ⋃ i ∈ T, ball (i : V) (r i) :=
    hTU ▸ mem_iUnion.2 ⟨⟨x, hxΩ⟩, mem_ball_self (hr0 _)⟩
  obtain ⟨c, hcT, hxc⟩ := mem_iUnion₂.1 hxT
  exact hx ⟨c, hcT⟩ hxc hxS

/-- Let `U` be a null-measurable, countably `k`-rectifiable set whose intersections with the compact
subsets of an open set `Ω` have finite `μHE[k]` measure, and let `S ⊆ U` be null-measurable. If at
almost every point `x` of `S` in `Ω` the set `S` has density zero outside every cone about the
`k`-plane `P x`, then at almost every such point `P x` is also the unique `k`-plane with this
property for `U`. -/
theorem CountablyRectifiable.ae_densityZeroOutsideCones_of_subset {Ω S U : Set V} (hΩ : IsOpen Ω)
    (hU : CountablyRectifiable k U) (hUm : NullMeasurableSet U μHE[k])
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → μHE[k] (U ∩ K) ≠ ∞)
    (hsub : S ⊆ U) (hSm : NullMeasurableSet S μHE[k])
    {P : V → Submodule ℝ V} (hP : ∀ x ∈ S, finrank ℝ (P x) = k)
    (hPc : ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S → DensityZeroOutsideCones k S x (P x)) :
    ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S → DensityZeroOutsideCones k U x (P x) ∧
      ∀ Q : Submodule ℝ V, finrank ℝ Q = k → DensityZeroOutsideCones k U x Q → Q = P x := by
  have hSfin (K : Set V) (hK : IsCompact K) (hKΩ : K ⊆ Ω) : μHE[k] (S ∩ K) ≠ ∞ :=
    ne_top_of_le_ne_top (hfin K hK hKΩ) (measure_mono (inter_subset_inter_left K hsub))
  filter_upwards [hU.ae_existsUnique_densityZeroOutsideCones hΩ hUm hfin,
    (hU.mono hsub).ae_existsUnique_densityZeroOutsideCones hΩ hSm hSfin, hPc]
    with x hUx hSx hPx hxΩ hxS
  obtain ⟨Q, hQ, hQc, hQuniq⟩ := hUx hxΩ (hsub hxS)
  obtain ⟨_, _, _, hSuniq⟩ := hSx hxΩ hxS
  have heq : P x = Q :=
    (hSuniq _ (hP x hxS) (hPx hxΩ hxS)).trans (hSuniq Q hQ (hQc.mono hsub)).symm
  simpa only [heq] using And.intro hQc hQuniq

/-- Let `S₁` and `S₂` be null-measurable, countably `k`-rectifiable sets whose intersections with
the compact subsets of an open set `Ω` have finite `μHE[k]` measure. At almost every point of their
union in `Ω`, the plane outside whose cones either set has density zero is one for the union. In
particular, where the two sets meet, their planes agree. -/
theorem CountablyRectifiable.ae_densityZeroOutsideCones_union {Ω S₁ S₂ : Set V} (hΩ : IsOpen Ω)
    (hS₁ : CountablyRectifiable k S₁) (hS₁m : NullMeasurableSet S₁ μHE[k])
    (hfin₁ : ∀ K, IsCompact K → K ⊆ Ω → μHE[k] (S₁ ∩ K) ≠ ∞)
    (hS₂ : CountablyRectifiable k S₂) (hS₂m : NullMeasurableSet S₂ μHE[k])
    (hfin₂ : ∀ K, IsCompact K → K ⊆ Ω → μHE[k] (S₂ ∩ K) ≠ ∞)
    {P₁ P₂ : V → Submodule ℝ V} (hP₁ : ∀ x ∈ S₁, finrank ℝ (P₁ x) = k)
    (hP₂ : ∀ x ∈ S₂, finrank ℝ (P₂ x) = k)
    (hP₁c : ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S₁ → DensityZeroOutsideCones k S₁ x (P₁ x))
    (hP₂c : ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S₂ → DensityZeroOutsideCones k S₂ x (P₂ x)) :
    ∀ᵐ x ∂μHE[k], x ∈ Ω →
      (x ∈ S₁ → DensityZeroOutsideCones k (S₁ ∪ S₂) x (P₁ x)) ∧
      (x ∈ S₂ → DensityZeroOutsideCones k (S₁ ∪ S₂) x (P₂ x)) ∧
      (x ∈ S₁ → x ∈ S₂ → P₁ x = P₂ x) := by
  have hfin : ∀ K, IsCompact K → K ⊆ Ω → μHE[k] ((S₁ ∪ S₂) ∩ K) ≠ ∞ := fun K hK hKΩ ↦ by
    rw [union_inter_distrib_right]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin₁ K hK hKΩ, hfin₂ K hK hKΩ⟩)
      (measure_union_le _ _)
  have hU := hS₁.union hS₂
  have hUm := hS₁m.union hS₂m
  filter_upwards [hU.ae_densityZeroOutsideCones_of_subset hΩ hUm hfin
      subset_union_left hS₁m hP₁ hP₁c,
    hU.ae_densityZeroOutsideCones_of_subset hΩ hUm hfin subset_union_right hS₂m hP₂ hP₂c]
    with x h₁ h₂ hxΩ
  exact ⟨fun hx ↦ (h₁ hxΩ hx).1, fun hx ↦ (h₂ hxΩ hx).1,
    fun hx₁ hx₂ ↦ (h₁ hxΩ hx₁).2 (P₂ x) (hP₂ x hx₂) (h₂ hxΩ hx₂).1 |>.symm⟩

end TauCeti
