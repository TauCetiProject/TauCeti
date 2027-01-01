/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Circle.LinearIsometry
public import TauCeti.MeasureTheory.Group.Circle
import TauCeti.Analysis.Complex.LinearIsometryGroup
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Isometries of the plane preserve arclength on directions

A linear isometry of `ℂ` acts on the unit complex numbers
(`LinearIsometryEquiv.circleHomeomorph`), and this action preserves the arclength measure
`TauCeti.circleArcLength`. On pairs `(x, v)` of a point `x` of the plane and a direction `v`, the
motion `(x, v) ↦ (x + t v, v)` along straight lines preserves the product `Leb ⊗ dθ` of the area and
arclength measures.

## Main results

* `LinearIsometryEquiv.measurePreserving_circleHomeomorph`: linear isometries of the plane preserve
  arclength on directions.
* `TauCeti.measurePreserving_add_mul`: straight motion, followed by an affine isometry of the
  position and a map of the directions that preserves arclength, preserves `Leb ⊗ dθ`.
-/

public section

open MeasureTheory TauCeti

/-- **Linear isometries of the plane preserve arclength on directions.** -/
theorem LinearIsometryEquiv.measurePreserving_circleHomeomorph (f : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving f.circleHomeomorph circleArcLength circleArcLength := by
  rcases TauCeti.Complex.exists_eq_rotation_or_eq_conjReflection f with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have h : ⇑(rotation a).circleHomeomorph = (a * ·) := funext fun v => Circle.ext (by simp)
    rw [h]
    exact measurePreserving_mul_left circleArcLength a
  · have h : ⇑(TauCeti.Complex.conjReflection b).circleHomeomorph = (b * ·) ∘ Inv.inv :=
      funext fun v => Circle.ext (by simp [← Circle.coe_inv_eq_conj])
    rw [h]
    exact (measurePreserving_mul_left circleArcLength b).comp
      (Measure.measurePreserving_inv circleArcLength)

namespace TauCeti

/-- **Unfolded motion preserves `Leb ⊗ dθ`.** Moving `(x, v)` for the time `t` along the straight
line in its direction, and then applying an affine isometry `g` to the position and a map `ψ`
preserving arclength to the direction, preserves the product of the area and arclength measures. For
`g = 1` and `ψ = id` this is the free motion `(x, v) ↦ (x + t v, v)`. -/
theorem measurePreserving_add_mul (t : ℝ) (g : ℂ ≃ᵃⁱ[ℝ] ℂ) {ψ : Circle → Circle}
    (hψ : MeasurePreserving ψ circleArcLength circleArcLength) :
    MeasurePreserving (fun q : ℂ × Circle => (g (q.1 + t * (q.2 : ℂ)), ψ q.2))
      (volume.prod circleArcLength) (volume.prod circleArcLength) := by
  have h : MeasurePreserving (fun p : Circle × ℂ => (ψ p.1, g (p.2 + t * (p.1 : ℂ))))
      (circleArcLength.prod volume) (circleArcLength.prod volume) := by
    refine hψ.skew_product (g := fun v x => g (x + t * (v : ℂ))) ?_
      (Filter.Eventually.of_forall fun v => ?_)
    · have hc : Continuous fun p : Circle × ℂ => g (p.2 + t * (p.1 : ℂ)) :=
        g.continuous.comp (by fun_prop)
      exact hc.measurable
    · exact (g.measurePreserving.comp
        (measurePreserving_add_right volume ((t : ℂ) * (v : ℂ)))).map_eq
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

end TauCeti
