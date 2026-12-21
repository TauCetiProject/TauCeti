/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Extended
public import TauCeti.Topology.Semicontinuity.CompactInfimum
public import TauCeti.Topology.Semicontinuity.Residuation

/-!
# Regularity of infimal transforms for extended costs

An infinite cost can exclude a pair from a transport problem. Even there the upper
semicontinuity of the cost sections passes to `TauCeti.cTransformExtended`, for an arbitrary
extended potential. This gives Borel measurability without any structure on the source.

On a compact source, joint lower semicontinuity of the residual integrand gives lower
semicontinuity of the transform. Lower semicontinuity in the source variable alone gives
attainment on each nonempty compact fibre. Combining the two semicontinuity results gives
`TauCeti.continuous_cTransformExtended`. All results also apply to the symmetric transform.

For separate hypotheses on the data,
`UpperSemicontinuous.lowerSemicontinuous_ereal_rightAddResiduation`
supplies the lower semicontinuity assumption from a lower semicontinuous cost and an upper
semicontinuous potential whenever they never take the same infinite value. In particular
this works for a finite potential even in the presence of forbidden pairs.

## References

* C. Villani, *Optimal Transport: Old and New*, Chapter 5.
-/

public section

namespace TauCeti

variable {X Y : Type*} {c : X × Y → EReal} {φ : X → EReal} {ψ : Y → EReal} {x : X} {y : Y}

/-- Upper semicontinuous cost sections give an upper semicontinuous extended transform
for every potential. -/
theorem upperSemicontinuous_cTransformExtended [TopologicalSpace Y]
    (hc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y)) (φ : X → EReal) :
    UpperSemicontinuous (cTransformExtended c φ) := by
  rw [funext (cTransformExtended_apply c φ)]
  exact upperSemicontinuous_iInf fun x ↦
    lowerSemicontinuous_const.upperSemicontinuous_ereal_rightAddResiduation (hc x)

/-- Upper semicontinuous cost sections in the source variable give an upper
semicontinuous symmetric extended transform. -/
theorem upperSemicontinuous_cTransformSymmExtended [TopologicalSpace X]
    (hc : ∀ y, UpperSemicontinuous fun x ↦ c (x, y)) (ψ : Y → EReal) :
    UpperSemicontinuous (cTransformSymmExtended c ψ) := by
  rw [cTransformSymmExtended_eq_cTransformExtended]
  exact upperSemicontinuous_cTransformExtended hc ψ

/-- On a nonempty compact source, lower semicontinuity of the residual at fixed target
gives a minimizer, including when the optimal value is infinite. -/
theorem exists_cTransformExtended_eq [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (h : LowerSemicontinuous fun x ↦ AddQuantale.rightAddResiduation (φ x) (c (x, y))) :
    ∃ x, cTransformExtended c φ y = AddQuantale.rightAddResiduation (φ x) (c (x, y)) := by
  rw [cTransformExtended_apply]
  exact h.exists_iInf_eq

/-- On a nonempty compact target, lower semicontinuity of the residual at fixed source
gives a minimizer for the symmetric extended transform. -/
theorem exists_cTransformSymmExtended_eq [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (h : LowerSemicontinuous fun y ↦ AddQuantale.rightAddResiduation (ψ y) (c (x, y))) :
    ∃ y, cTransformSymmExtended c ψ x = AddQuantale.rightAddResiduation (ψ y) (c (x, y)) := by
  rw [cTransformSymmExtended_apply]
  exact h.exists_iInf_eq

section Compact

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Joint lower semicontinuity of the residual passes to the extended transform over a
compact source. -/
theorem lowerSemicontinuous_cTransformExtended [CompactSpace X]
    (h : LowerSemicontinuous fun z : X × Y ↦ AddQuantale.rightAddResiduation (φ z.1) (c z)) :
    LowerSemicontinuous (cTransformExtended c φ) := by
  rw [funext (cTransformExtended_apply c φ)]
  exact h.iInf_of_compactSpace

/-- Joint lower semicontinuity of the residual passes to the symmetric extended transform
over a compact target. -/
theorem lowerSemicontinuous_cTransformSymmExtended [CompactSpace Y]
    (h : LowerSemicontinuous fun z : X × Y ↦ AddQuantale.rightAddResiduation (ψ z.2) (c z)) :
    LowerSemicontinuous (cTransformSymmExtended c ψ) := by
  rw [cTransformSymmExtended_eq_cTransformExtended]
  exact lowerSemicontinuous_cTransformExtended (h.comp continuous_swap)

/-- Over a compact source the extended transform is continuous if the residual is jointly
lower semicontinuous and the cost is upper semicontinuous in the target variable. -/
theorem continuous_cTransformExtended [CompactSpace X]
    (h : LowerSemicontinuous fun z : X × Y ↦ AddQuantale.rightAddResiduation (φ z.1) (c z))
    (hc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y)) :
    Continuous (cTransformExtended c φ) :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨lowerSemicontinuous_cTransformExtended h, upperSemicontinuous_cTransformExtended hc φ⟩

/-- Over a compact target the symmetric transform is continuous if the residual is jointly
lower semicontinuous and the cost is upper semicontinuous in the source variable. -/
theorem continuous_cTransformSymmExtended [CompactSpace Y]
    (h : LowerSemicontinuous fun z : X × Y ↦ AddQuantale.rightAddResiduation (ψ z.2) (c z))
    (hc : ∀ y, UpperSemicontinuous fun x ↦ c (x, y)) :
    Continuous (cTransformSymmExtended c ψ) := by
  rw [cTransformSymmExtended_eq_cTransformExtended]
  exact continuous_cTransformExtended (h.comp continuous_swap) hc

/-- Borel measurability of the extended transform in the compact lower semicontinuous regime. -/
theorem measurable_cTransformExtended_of_lowerSemicontinuous [CompactSpace X]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (h : LowerSemicontinuous fun z : X × Y ↦ AddQuantale.rightAddResiduation (φ z.1) (c z)) :
    Measurable (cTransformExtended c φ) :=
  (lowerSemicontinuous_cTransformExtended h).measurable

/-- Borel measurability of the symmetric transform in the compact lower semicontinuous regime. -/
theorem measurable_cTransformSymmExtended_of_lowerSemicontinuous [CompactSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (h : LowerSemicontinuous fun z : X × Y ↦ AddQuantale.rightAddResiduation (ψ z.2) (c z)) :
    Measurable (cTransformSymmExtended c ψ) :=
  (lowerSemicontinuous_cTransformSymmExtended h).measurable

end Compact

/-- Borel measurability from upper semicontinuous cost sections, with no source topology. -/
theorem measurable_cTransformExtended_of_upperSemicontinuous [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y)) (φ : X → EReal) :
    Measurable (cTransformExtended c φ) :=
  (upperSemicontinuous_cTransformExtended hc φ).measurable

/-- Borel measurability of the symmetric transform from upper semicontinuous cost sections,
with no target topology. -/
theorem measurable_cTransformSymmExtended_of_upperSemicontinuous [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (hc : ∀ y, UpperSemicontinuous fun x ↦ c (x, y)) (ψ : Y → EReal) :
    Measurable (cTransformSymmExtended c ψ) :=
  (upperSemicontinuous_cTransformSymmExtended hc ψ).measurable

end TauCeti
