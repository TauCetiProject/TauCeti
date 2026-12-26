/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Combinatorics.PosetPolytope.Transfer
import TauCeti.MeasureTheory.Constructions.Pi.Shear
import TauCeti.Topology.Order.Lattice

/-!
# The transfer map is continuous and preserves Lebesgue measure

Stanley's transfer map `TauCeti.transfer` subtracts from the value `f x` a function of the values
of `f` strictly below `x`. For finite `P` it is therefore a triangular shear of `ℝ^P`. This file
proves the two consequences for the map on the whole space `ℝ^P`, not only on the order polytope or
on the cells of the unit cube.

## Main results

* `TauCeti.continuous_posetTransfer`: the transfer map of a finite type is continuous.
* `TauCeti.continuous_inverseTransfer`: so is its inverse, for a finite partial order.
* `TauCeti.measurePreserving_transfer`: the transfer map preserves Lebesgue measure on `ℝ^P`.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Definition 3.1 and
  Theorem 3.2.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {P : Type*}

/-- The transfer map of a finite type is continuous. -/
@[fun_prop]
theorem continuous_posetTransfer [Finite P] [LT P] : Continuous (transfer : (P → ℝ) → P → ℝ) :=
  continuous_pi fun x ↦ by
    simp_rw [transfer_apply, image_eq_range, ← Option.range_elim]
    exact (continuous_apply x).sub (continuous_ciSup_of_finite (Option.forall.2
      ⟨continuous_const, fun y ↦ continuous_apply y.val⟩))

/-- The inverse transfer map of a finite partial order is continuous. -/
@[fun_prop]
theorem continuous_inverseTransfer [Finite P] [PartialOrder P] :
    Continuous (inverseTransfer : (P → ℝ) → P → ℝ) :=
  continuous_pi fun x ↦ by
    induction x using WellFoundedLT.induction with
    | _ x ih =>
    simp_rw [inverseTransfer_eq_add _ x, image_eq_range, ← Option.range_elim]
    exact (continuous_apply x).add (continuous_ciSup_of_finite (Option.forall.2
      ⟨continuous_const, fun y ↦ ih y.val y.property⟩))

/-- **The transfer map preserves Lebesgue measure** on `ℝ^P`, for a finite type with a
well-founded `<`: it changes the coordinate `f x` by a function of the coordinates below `x`. -/
theorem measurePreserving_transfer [Fintype P] [LT P] [WellFoundedLT P] :
    MeasurePreserving (transfer : (P → ℝ) → P → ℝ) volume volume := by
  have h := measurePreserving_pi_add_of_dependsOn (fun _ : P ↦ (volume : Measure ℝ))
    (h := fun x f ↦ -sSup (insert 0 (f '' {y | y < x})))
    (fun x ↦ by
      -- The shear in the coordinate `x` is `f ↦ transfer f x - f x`.
      have : Continuous fun f : P → ℝ ↦ transfer f x - f x := by fun_prop
      simpa [transfer_apply] using this.measurable)
    (fun x f g hfg ↦ congrArg (fun s ↦ -sSup (insert 0 s)) (image_congr hfg))
  simpa only [volume_pi, ← sub_eq_add_neg, ← transfer_apply] using! h

end TauCeti
