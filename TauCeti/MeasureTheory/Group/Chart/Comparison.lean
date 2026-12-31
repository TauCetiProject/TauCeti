/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Action.Fiber

/-!
# Haar measure in local coordinates

The predicate `ControlsTranslations` bounds the Lipschitz constants of right
translations in a chart. For two compact sets, `ControlsTranslations.measure_mul_le`
compares the measure of their images with the Hausdorff measure in a metric chart.
The Hausdorff exponent can be any nonnegative real number for which the measure is s-finite.
This comparison gives the Haar factor of an automorphism in linear coordinates.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace MeasureTheory

/-- A uniform Lipschitz bound for all right translations that stay in the chart. -/
def ControlsTranslations {G V : Type*} [Mul G] [PseudoMetricSpace V]
    (φ : V → G) (U : Set V) (K : ℝ≥0) : Prop :=
  ∀ g : G, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, φ z = φ x * g → φ w = φ y * g →
    dist z w ≤ K * dist x y

/-- A translation bound is a distance estimate for any pair of points and their translates. -/
theorem controlsTranslations_iff {G V : Type*} [Mul G] [PseudoMetricSpace V]
    {φ : V → G} {U : Set V} {K : ℝ≥0} : ControlsTranslations φ U K ↔
    ∀ g : G, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, φ z = φ x * g → φ w = φ y * g →
    dist z w ≤ K * dist x y := Iff.rfl

/-- Bound the distance between the coordinates of two translates. -/
theorem ControlsTranslations.dist_le {G V : Type*} [Mul G] [PseudoMetricSpace V]
    {φ : V → G} {U : Set V} {K : ℝ≥0} (hc : ControlsTranslations φ U K)
    (g : G) {x y z w : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (hzx : φ z = φ x * g) (hwy : φ w = φ y * g) : dist z w ≤ K * dist x y :=
  controlsTranslations_iff.mp hc g x hx y hy z hz w hw hzx hwy

/-- Restricting the chart preserves the translation bound. -/
theorem ControlsTranslations.mono {G V : Type*} [Mul G] [PseudoMetricSpace V]
    {φ : V → G} {A U : Set V} {K : ℝ≥0} (hc : ControlsTranslations φ U K) (ha : A ⊆ U) :
    ControlsTranslations φ A K :=
  controlsTranslations_iff.mpr fun g _ hx _ hy _ hz _ hw ↦
    hc.dist_le g (ha hx) (ha hy) (ha hz) (ha hw)

/-- The bound for translation by the identity forces the chart to be injective. -/
theorem ControlsTranslations.injOn {G V : Type*} [MulOneClass G] [MetricSpace V]
    {φ : V → G} {U : Set V} {K : ℝ≥0} (hc : ControlsTranslations φ U K) : InjOn φ U := by
  intro x hx y hy h
  apply dist_le_zero.mp
  simpa using hc.dist_le 1 hx hx hx hy (mul_one _).symm (h.symm.trans (mul_one _).symm)

variable {G V : Type*} [Group G] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
  {d : ℝ}
  {φ : V → G} {A B U : Set V} {K : ℝ≥0}

private theorem ControlsTranslations.overlap_le (hc : ControlsTranslations φ U K)
    (hd : 0 ≤ d) (ha : A ⊆ U) (hb : B ⊆ U) (g : G) :
    μH[d] {x | x ∈ A ∧ φ x * g ∈ φ '' B} ≤
      (K : ℝ≥0∞) ^ d * μH[d] {y | y ∈ B ∧ φ y * g⁻¹ ∈ φ '' A} := by
  rcases A.eq_empty_or_nonempty with hA | ⟨a, _⟩
  · simp [hA]
  have : Nonempty V := ⟨a⟩
  let T := {y | y ∈ B ∧ φ y * g⁻¹ ∈ φ '' A}
  let f := fun y ↦ Function.invFunOn φ A (φ y * g⁻¹)
  have hf (y) (hy : y ∈ T) : f y ∈ A ∧ φ (f y) = φ y * g⁻¹ :=
    Function.invFunOn_pos hy.2
  have hl : LipschitzOnWith K f T := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_
    exact hc.dist_le g⁻¹ (hb hy.1) (hb hz.1) (ha (hf y hy).1) (ha (hf z hz).1)
      (hf y hy).2 (hf z hz).2
  have hi : {x | x ∈ A ∧ φ x * g ∈ φ '' B} ⊆ f '' T := by
    rintro x ⟨hx, y, hy, hxy⟩
    have he : φ x = φ y * g⁻¹ := by rw [hxy, mul_inv_cancel_right]
    have ht : y ∈ T := ⟨hy, x, hx, he⟩
    exact ⟨y, ht, hc.injOn (ha (hf y ht).1) (ha hx) ((hf y ht).2.trans he.symm)⟩
  exact (measure_mono hi).trans (hl.hausdorffMeasure_image_le hd)

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- Compare the Hausdorff measures of two compact sets with the measures of their images.
The measure on the group must be invariant under left translation and inversion. -/
theorem ControlsTranslations.measure_mul_le (hc : ControlsTranslations φ U K)
    (m : Measure G) [SFinite m] [m.IsMulLeftInvariant] [m.IsInvInvariant]
    (hd : 0 ≤ d) [SFinite (μH[d] : Measure V)] (hφ : ContinuousOn φ U)
    (ha : IsCompact A) (hb : IsCompact B) (haU : A ⊆ U) (hbU : B ⊆ U) :
    m (φ '' B) * μH[d] A ≤
      (K : ℝ≥0∞) ^ d * (m (φ '' A) * μH[d] B) := by
  let ν : Measure V := μH[d]
  -- Each compact metric test set is second countable, so its product with G has measurable opens.
  have fiber {S T : Set V} (hs : IsCompact S) (ht : IsCompact T) (hsU : S ⊆ U) (htU : T ⊆ U) :
      (∫⁻ g, ν {x ∈ S | φ x * g ∈ φ '' T} ∂m) = m (φ '' T) * ν S := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hs
    have hres : Continuous (fun x : S ↦ φ x) :=
      continuousOn_iff_continuous_domRestrict.mp (hφ.mono hsU)
    have hmul : Measurable (fun p : S × G ↦ φ p.1 * p.2) :=
      ((hres.comp continuous_fst).mul continuous_snd).measurable
    have him := (ht.image_of_continuousOn (hφ.mono htU)).measurableSet
    have hpres (x : S) : MeasurePreserving (φ x • ·) m m :=
      measurePreserving_mul_left m (φ x)
    have he : ν.comap (Subtype.val : S → V) univ = ν S := by
      rw [comap_subtypeVal_apply hs.measurableSet, image_univ, Subtype.range_coe]
    rw [← he, ← lintegral_measure_smul_mem (ν.comap (Subtype.val : S → V))
      (f := fun x : S ↦ φ x) univ (him.preimage hmul).nullMeasurableSet (.of_forall hpres)
      him.nullMeasurableSet]
    refine lintegral_congr fun g ↦ ?_
    rw [comap_subtypeVal_apply hs.measurableSet]
    refine congrArg ν ?_
    ext x
    constructor
    · rintro ⟨hx, hg⟩
      exact ⟨⟨x, hx⟩, ⟨mem_univ _, hg⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy.2⟩
  rw [← fiber ha hb haU hbU, ← fiber hb ha hbU haU]
  rw [← lintegral_inv_eq_self (μ := m) (fun g ↦ ν {x | x ∈ B ∧ φ x * g ∈ φ '' A}),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top)]
  exact lintegral_mono (hc.overlap_le hd haU hbU)

end MeasureTheory
