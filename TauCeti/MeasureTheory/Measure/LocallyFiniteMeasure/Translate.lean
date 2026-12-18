/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Basic

/-!
# Translating locally finite measures

On a topological additive group `G` with its Borel σ-algebra, translation by `x` acts on measures
finite on compact sets by pushing forward along `y ↦ y - x`:
`(x +ᵥ μ)(B) = μ(B + x)`, so that a point of `μ` at `x` is moved to the origin. Translating by `0`
is the identity and translating by `x + y` is translating by `y`, then by `x`, so this is an
additive action of `G` on `TauCeti.LocallyFiniteMeasure G`.

## Main definitions

* The `VAdd` and `AddAction` instances of `G` on `TauCeti.LocallyFiniteMeasure G`,
  `x +ᵥ μ = μ.map (· - x)`.

## Main results

* `TauCeti.LocallyFiniteMeasure.toMeasure_vadd`: the underlying measure of `x +ᵥ μ` is
  `μ.map (· - x)`.
* `TauCeti.LocallyFiniteMeasure.vadd_apply`: `(x +ᵥ μ)(B) = μ((· - x)⁻¹' B)` for every set `B`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (8.1), p. 69.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

namespace LocallyFiniteMeasure

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [AddGroup G]
  [IsTopologicalAddGroup G]

/-- Translation `(x +ᵥ μ)(B) = μ(B + x)` of a measure finite on compact sets, by pushing forward
along `y ↦ y - x`. -/
instance : VAdd G (LocallyFiniteMeasure G) where
  vadd x μ :=
    have : IsFiniteMeasureOnCompacts ((μ : Measure G).map (· - x)) := by
      rw [← Homeomorph.coe_subRight]
      exact Measure.IsFiniteMeasureOnCompacts.map (μ : Measure G) (Homeomorph.subRight x)
    mk ((μ : Measure G).map (· - x))

/-- The underlying measure of the translate `x +ᵥ μ` is the pushforward of `μ` along
`y ↦ y - x`. -/
@[simp]
theorem toMeasure_vadd (x : G) (μ : LocallyFiniteMeasure G) :
    ((x +ᵥ μ : LocallyFiniteMeasure G) : Measure G) = (μ : Measure G).map (· - x) :=
  -- The instance argument is the one built in the definition, found by unification.
  @toMeasure_mk _ _ _ _ (_)

/-- Translation is an additive action: translating by `0` is the identity, and translating by
`x + y` is translating by `y`, then by `x`, since `z - (x + y) = (z - y) - x`. -/
instance : AddAction G (LocallyFiniteMeasure G) where
  zero_vadd μ := ext (by simp)
  add_vadd x y μ := ext <| by
    rw [toMeasure_vadd, toMeasure_vadd, toMeasure_vadd,
      Measure.map_map (continuous_sub_right x).measurable (continuous_sub_right y).measurable]
    congr 1
    funext z
    simp only [Function.comp_apply, sub_add_eq_sub_sub_swap]

/-- The translate `x +ᵥ μ` gives a set `B` the mass of `(· - x)⁻¹' B = B + x`; no measurability
of `B` is needed, since translation is a measurable equivalence. -/
theorem vadd_apply (x : G) (μ : LocallyFiniteMeasure G) (B : Set G) :
    ((x +ᵥ μ : LocallyFiniteMeasure G) : Measure G) B = (μ : Measure G) ((· - x) ⁻¹' B) := by
  rw [toMeasure_vadd]
  exact (Homeomorph.subRight x).toMeasurableEquiv.map_apply B

end LocallyFiniteMeasure

end TauCeti
