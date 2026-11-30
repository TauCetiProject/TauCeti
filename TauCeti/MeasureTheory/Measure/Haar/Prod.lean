/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Haar and invariant measures on products of groups

The measure space structure on `G × H` takes `volume` to be `volume.prod volume`. Mathlib proves
that a product of Haar measures is a Haar measure (`MeasureTheory.Measure.prod.instIsHaarMeasure`),
but instance search does not see through `volume` to the product measure. This file records the
instance for `volume` itself (`TauCeti.isHaarMeasure_volume_prod`, and its additive version
`TauCeti.isAddHaarMeasure_volume_prod`), so that for instance Lebesgue measure on `ℝ × ℝ` is known
to be translation invariant.

It also proves the converse for translation-invariant product measures: if `η` is `s`-finite, each
factor has a measurable set of finite positive measure, and translations on the side being studied
are measurable, then the product `μ.prod η` is left- or right-invariant under multiplication
(respectively addition) if and only if both factors `μ` and `η` are
(`MeasureTheory.Measure.isMulRightInvariant_of_prod`,
`MeasureTheory.Measure.isMulLeftInvariant_of_prod`, and their additive and `iff` counterparts).

## Provenance

The factor-invariance theorem `MeasureTheory.Measure.isMulRightInvariant_of_prod` is adapted from
`New.isMulRightInvariant_of_prod` in `grh/src/Lib/Weil/Periods/RealAndFinitePoints.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized here from groups to `[MulOneClass]` with
`@[to_additive]` and paired with the left-invariant and `iff` characterizations.
-/

public section

open MeasureTheory Measure

namespace TauCeti

/-- On a product of groups whose canonical measures are Haar measures, the canonical product
measure `volume = volume.prod volume` is a Haar measure. -/
@[to_additive /-- On a product of additive groups whose canonical measures are additive Haar
measures, the canonical product measure `volume = volume.prod volume` is an additive Haar measure;
for instance Lebesgue measure on `ℝ × ℝ`. -/]
instance isHaarMeasure_volume_prod {G H : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    [Group H] [TopologicalSpace H] [MeasureSpace H] [MeasurableMul G] [MeasurableMul H]
    [(volume : Measure G).IsHaarMeasure] [(volume : Measure H).IsHaarMeasure]
    [SFinite (volume : Measure H)] : (volume : Measure (G × H)).IsHaarMeasure :=
  by rw [volume_eq_prod]; infer_instance

end TauCeti

namespace MeasureTheory.Measure

section ProdInvariant

variable {A B : Type*} [MulOneClass A] [MeasurableSpace A]
  [MulOneClass B] [MeasurableSpace B] {μ : Measure A} {η : Measure B} [SFinite η]

/-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive measure, right
translations on `A` and `B` are measurable, and `μ.prod η` is right-invariant, then both factors
`μ` and `η` are right-invariant. -/
@[to_additive /-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive
measure, right translations on `A` and `B` are measurable, and `μ.prod η` is additively
right-invariant, then both factors `μ` and `η` are additively right-invariant. -/]
theorem isMulRightInvariant_of_prod (hA : ∀ a : A, Measurable (· * a))
    (hB : ∀ b : B, Measurable (· * b))
    (hμ : ∃ U, MeasurableSet U ∧ μ U ≠ 0 ∧ μ U ≠ ⊤)
    (hη : ∃ V, MeasurableSet V ∧ η V ≠ 0 ∧ η V ≠ ⊤)
    (h : (μ.prod η).IsMulRightInvariant) :
    μ.IsMulRightInvariant ∧ η.IsMulRightInvariant := by
  have h_rect (a : A) (b : B) {S : Set A} {T : Set B} (hS : MeasurableSet S)
      (hT : MeasurableSet T) :
      μ ((· * a) ⁻¹' S) * η ((· * b) ⁻¹' T) = μ S * η T := by
    have h_meas : Measurable fun q : A × B ↦ q * (a, b) :=
      ((hA a).comp measurable_fst).prodMk ((hB b).comp measurable_snd)
    have h_pre : (fun q : A × B ↦ q * (a, b)) ⁻¹' (S ×ˢ T) =
        ((· * a) ⁻¹' S) ×ˢ ((· * b) ⁻¹' T) := Set.ext fun _ ↦ by simp
    calc μ ((· * a) ⁻¹' S) * η ((· * b) ⁻¹' T)
        = μ.prod η ((fun q : A × B ↦ q * (a, b)) ⁻¹' (S ×ˢ T)) := by rw [h_pre, prod_prod]
      _ = (μ.prod η).map (fun q : A × B ↦ q * (a, b)) (S ×ˢ T) :=
          (map_apply h_meas (hS.prod hT)).symm
      _ = μ S * η T := by rw [h.map_mul_right_eq_self, prod_prod]
  obtain ⟨U, hU_meas, hU_ne, hU_fin⟩ := hμ
  obtain ⟨V, hV_meas, hV_ne, hV_fin⟩ := hη
  refine ⟨⟨fun a ↦ Measure.ext fun S hS ↦ ?_⟩, ⟨fun b ↦ Measure.ext fun T hT ↦ ?_⟩⟩
  · rw [map_apply (hA a) hS]
    have h_left : μ ((· * a) ⁻¹' S) * η V = μ S * η V := by
      simpa only [mul_one, Set.preimage_id'] using h_rect a 1 hS hV_meas
    exact (ENNReal.mul_left_inj hV_ne hV_fin).1 h_left
  · rw [map_apply (hB b) hT]
    have h_right : μ U * η ((· * b) ⁻¹' T) = μ U * η T := by
      simpa only [mul_one, Set.preimage_id'] using h_rect 1 b hU_meas hT
    exact (ENNReal.mul_right_inj hU_ne hU_fin).1 h_right

/-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive measure, left
translations on `A` and `B` are measurable, and `μ.prod η` is left-invariant, then both factors
`μ` and `η` are left-invariant. -/
@[to_additive /-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive
measure, left translations on `A` and `B` are measurable, and `μ.prod η` is additively
left-invariant, then both factors `μ` and `η` are additively left-invariant. -/]
theorem isMulLeftInvariant_of_prod (hA : ∀ a : A, Measurable (a * ·))
    (hB : ∀ b : B, Measurable (b * ·))
    (hμ : ∃ U, MeasurableSet U ∧ μ U ≠ 0 ∧ μ U ≠ ⊤)
    (hη : ∃ V, MeasurableSet V ∧ η V ≠ 0 ∧ η V ≠ ⊤)
    (h : (μ.prod η).IsMulLeftInvariant) :
    μ.IsMulLeftInvariant ∧ η.IsMulLeftInvariant := by
  have h_rect (a : A) (b : B) {S : Set A} {T : Set B} (hS : MeasurableSet S)
      (hT : MeasurableSet T) :
      μ ((a * ·) ⁻¹' S) * η ((b * ·) ⁻¹' T) = μ S * η T := by
    have h_meas : Measurable fun q : A × B ↦ (a, b) * q :=
      ((hA a).comp measurable_fst).prodMk ((hB b).comp measurable_snd)
    have h_pre : (fun q : A × B ↦ (a, b) * q) ⁻¹' (S ×ˢ T) =
        ((a * ·) ⁻¹' S) ×ˢ ((b * ·) ⁻¹' T) := Set.ext fun _ ↦ by simp
    calc μ ((a * ·) ⁻¹' S) * η ((b * ·) ⁻¹' T)
        = μ.prod η ((fun q : A × B ↦ (a, b) * q) ⁻¹' (S ×ˢ T)) := by rw [h_pre, prod_prod]
      _ = (μ.prod η).map (fun q : A × B ↦ (a, b) * q) (S ×ˢ T) :=
          (map_apply h_meas (hS.prod hT)).symm
      _ = μ S * η T := by rw [h.map_mul_left_eq_self, prod_prod]
  obtain ⟨U, hU_meas, hU_ne, hU_fin⟩ := hμ
  obtain ⟨V, hV_meas, hV_ne, hV_fin⟩ := hη
  refine ⟨⟨fun a ↦ Measure.ext fun S hS ↦ ?_⟩, ⟨fun b ↦ Measure.ext fun T hT ↦ ?_⟩⟩
  · rw [map_apply (hA a) hS]
    have h_left : μ ((a * ·) ⁻¹' S) * η V = μ S * η V := by
      simpa only [one_mul, Set.preimage_id'] using h_rect a 1 hS hV_meas
    exact (ENNReal.mul_left_inj hV_ne hV_fin).1 h_left
  · rw [map_apply (hB b) hT]
    have h_right : μ U * η ((b * ·) ⁻¹' T) = μ U * η T := by
      simpa only [one_mul, Set.preimage_id'] using h_rect 1 b hU_meas hT
    exact (ENNReal.mul_right_inj hU_ne hU_fin).1 h_right

/-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive measure, and
right translations on `A` and `B` are measurable, then `μ.prod η` is right-invariant if and only if
both factors `μ` and `η` are right-invariant. -/
@[to_additive /-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive
measure, and right translations on `A` and `B` are measurable, then `μ.prod η` is additively
right-invariant if and only if both factors `μ` and `η` are additively right-invariant. -/]
theorem isMulRightInvariant_prod_iff (hA : ∀ a : A, Measurable (· * a))
    (hB : ∀ b : B, Measurable (· * b))
    (hμ : ∃ U, MeasurableSet U ∧ μ U ≠ 0 ∧ μ U ≠ ⊤)
    (hη : ∃ V, MeasurableSet V ∧ η V ≠ 0 ∧ η V ≠ ⊤) :
    (μ.prod η).IsMulRightInvariant ↔ μ.IsMulRightInvariant ∧ η.IsMulRightInvariant :=
  ⟨isMulRightInvariant_of_prod hA hB hμ hη, fun ⟨hμ', hη'⟩ ↦ ⟨fun ⟨a, b⟩ ↦ by
    have h_eq : (fun q : A × B ↦ q * (a, b)) = Prod.map (· * a) (· * b) := rfl
    rw [h_eq, ← Measure.map_prod_map μ η (hA a) (hB b), hμ'.map_mul_right_eq_self,
      hη'.map_mul_right_eq_self]⟩⟩

/-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive measure, and
left translations on `A` and `B` are measurable, then `μ.prod η` is left-invariant if and only if
both factors `μ` and `η` are left-invariant. -/
@[to_additive /-- If `η` is `s`-finite, both `μ` and `η` admit measurable sets of finite positive
measure, and left translations on `A` and `B` are measurable, then `μ.prod η` is additively
left-invariant if and only if both factors `μ` and `η` are additively left-invariant. -/]
theorem isMulLeftInvariant_prod_iff (hA : ∀ a : A, Measurable (a * ·))
    (hB : ∀ b : B, Measurable (b * ·))
    (hμ : ∃ U, MeasurableSet U ∧ μ U ≠ 0 ∧ μ U ≠ ⊤)
    (hη : ∃ V, MeasurableSet V ∧ η V ≠ 0 ∧ η V ≠ ⊤) :
    (μ.prod η).IsMulLeftInvariant ↔ μ.IsMulLeftInvariant ∧ η.IsMulLeftInvariant :=
  ⟨isMulLeftInvariant_of_prod hA hB hμ hη, fun ⟨hμ', hη'⟩ ↦ ⟨fun ⟨a, b⟩ ↦ by
    have h_eq : (fun q : A × B ↦ (a, b) * q) = Prod.map (a * ·) (b * ·) := rfl
    rw [h_eq, ← Measure.map_prod_map μ η (hA a) (hB b), hμ'.map_mul_left_eq_self,
      hη'.map_mul_left_eq_self]⟩⟩

end ProdInvariant

end MeasureTheory.Measure

end
