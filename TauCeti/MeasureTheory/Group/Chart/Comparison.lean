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
compares Haar measure of their images with Hausdorff measure in the chart.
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

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {φ : V → G} {A B U : Set V} {K : ℝ≥0}

private theorem ControlsTranslations.overlap_le (hc : ControlsTranslations φ U K)
    (ha : A ⊆ U) (hb : B ⊆ U) (g : G) :
    μH[Module.finrank ℝ V] {x | x ∈ A ∧ φ x * g ∈ φ '' B} ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ V *
        μH[Module.finrank ℝ V] {y | y ∈ B ∧ φ y * g⁻¹ ∈ φ '' A} := by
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
  refine (measure_mono hi).trans ?_
  simpa only [ENNReal.rpow_natCast] using
    hl.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ V))

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V]

/-- Compare the volumes of two compact sets with the Haar measures of their images. -/
theorem ControlsTranslations.measure_mul_le (hc : ControlsTranslations φ U K)
    (m : Measure G) [SFinite m] [m.IsMulLeftInvariant] [m.IsInvInvariant]
    (hφ : ContinuousOn φ U)
    (ha : IsCompact A) (hb : IsCompact B) (haU : A ⊆ U) (hbU : B ⊆ U) :
    m (φ '' B) * μH[Module.finrank ℝ V] A ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ V * (m (φ '' A) * μH[Module.finrank ℝ V] B) := by
  let ν : Measure V := μH[Module.finrank ℝ V]
  classical
  -- Extend the chart only for the fiber integral. Its values outside S do not enter the bound.
  have fiber {S T : Set V} (hs : IsCompact S) (ht : IsCompact T) (hsU : S ⊆ U) (htU : T ⊆ U) :
      (∫⁻ g, ν {x ∈ S | φ x * g ∈ φ '' T} ∂m) = m (φ '' T) * ν S := by
    let ψ := S.piecewise φ (fun _ ↦ 1)
    have hmul : Measurable (fun p : V × G ↦ ψ p.1 * p.2) := by
      have h₁ : ContinuousOn (fun p : V × G ↦ φ p.1 * p.2) (Prod.fst ⁻¹' S) :=
        ((hφ.mono hsU).comp continuous_fst.continuousOn (mapsTo_preimage _ _)).mul
          continuous_snd.continuousOn
      have heq : (fun p : V × G ↦ ψ p.1 * p.2) =
          (Prod.fst ⁻¹' S).piecewise (fun p ↦ φ p.1 * p.2) Prod.snd := by
        funext p
        by_cases hx : p.1 ∈ S <;> simp [ψ, hx]
      rw [heq]
      exact h₁.measurable_piecewise continuous_snd.continuousOn
        (measurable_fst hs.measurableSet)
    have him := (ht.image_of_continuousOn (hφ.mono htU)).measurableSet
    have hpres (x : V) : MeasurePreserving (ψ x • ·) m m :=
      measurePreserving_mul_left m (ψ x)
    rw [← lintegral_measure_smul_mem ν (him.preimage hmul) hpres him hs.measurableSet]
    refine lintegral_congr fun g ↦ congrArg ν ?_
    ext x
    by_cases hx : x ∈ S <;> simp [ψ, hx]
  rw [← fiber ha hb haU hbU, ← fiber hb ha hbU haU]
  rw [← lintegral_inv_eq_self (μ := m) (fun g ↦ ν {x | x ∈ B ∧ φ x * g ∈ φ '' A}),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  exact lintegral_mono (hc.overlap_le haU hbU)

end MeasureTheory
