/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.AlgebraicTopology.ConfigurationSpace.Plane

/-!
# Configuration spaces of the open unit disc

The configuration spaces of `n` points of the open unit disc `D = {w ∈ ℂ | ‖w‖ < 1}` are
`TauCeti.OrderedConfiguration (Fin n) (Metric.ball (0 : ℂ) 1)` and
`TauCeti.UnorderedConfiguration (Fin n) (Metric.ball (0 : ℂ) 1)`. This file compares them with the
configuration spaces of the plane and fixes their basepoints.

Mathlib's `Homeomorph.unitBall` is the homeomorphism `z ↦ z / √(1 + ‖z‖²)` of `ℂ` onto `D`, with
inverse `w ↦ w / √(1 - ‖w‖²)`. Moving every point of a configuration by it gives the homeomorphism
`Homeomorph.unitBall.orderedConfigurationCongr` of ordered configuration spaces, which commutes with
relabelling by `Equiv.Perm (Fin n)`, and the homeomorphism
`Homeomorph.unitBall.unorderedConfigurationCongr` of unordered configuration spaces, which commutes
with the order-forgetting projections. Their inverses are induced by `Homeomorph.unitBall.symm`.
In particular the configuration spaces of the disc are path connected, as those of the plane are.

The basepoint `TauCeti.OrderedConfiguration.discBase n` is the image of the plane basepoint
`(0, 1, …, n - 1)`: the points `k / √(1 + k²)` of the horizontal diameter of `D`, which increase
with `k`. The unordered basepoint `TauCeti.UnorderedConfiguration.discBase n` is its image, and it
is the image of the unordered plane basepoint.

## Main declarations

* `TauCeti.OrderedConfiguration.instPathConnectedSpaceBall`: the ordered configuration space of the
  open unit disc is path connected.
* `TauCeti.OrderedConfiguration.discBase`, `TauCeti.UnorderedConfiguration.discBase`: the
  basepoints of the configuration spaces of the disc.
* `TauCeti.OrderedConfiguration.coe_discBase_apply`: the points of the basepoint are the real
  numbers `k / √(1 + k²)`.
* `TauCeti.OrderedConfiguration.strictMono_re_discBase`: they increase with their labels.
* `TauCeti.UnorderedConfiguration.unitBall_unorderedConfigurationCongr_planeBase`: the
  homeomorphism of unordered configuration spaces sends the plane basepoint to the disc basepoint.

## References

* J. S. Birman and T. E. Brendle, *Braids: a survey*, arXiv:math/0409205, §1.1, for the
  configuration spaces of the plane and of the disc.
-/

public section

open Metric

namespace TauCeti

variable {n : ℕ}

namespace OrderedConfiguration

/-- The ordered configuration space of the open unit disc is path connected, being homeomorphic to
that of the plane. -/
instance instPathConnectedSpaceBall {ι : Type*} [Countable ι] :
    PathConnectedSpace (OrderedConfiguration ι (ball (0 : ℂ) 1)) :=
  Homeomorph.unitBall.orderedConfigurationCongr.pathConnectedSpace

/-- The standard basepoint of the ordered configuration space of the open unit disc: the image of
the plane basepoint `(0, 1, …, n - 1)` under `z ↦ z / √(1 + ‖z‖²)`, that is, the points
`k / √(1 + k²)` of the horizontal diameter, in this order. -/
noncomputable def discBase (n : ℕ) : OrderedConfiguration (Fin n) (ball (0 : ℂ) 1) :=
  Homeomorph.unitBall.orderedConfigurationCongr (planeBase n)

@[simp]
theorem unitBall_orderedConfigurationCongr_planeBase :
    Homeomorph.unitBall.orderedConfigurationCongr (planeBase n) = discBase n :=
  (rfl)

/-- The `k`-th point of the disc basepoint is the real number `k / √(1 + k²)`. -/
theorem coe_discBase_apply (k : Fin n) :
    ((discBase n).val k : ℂ) = (((k : ℕ) : ℝ) / √(1 + ((k : ℕ) : ℝ) ^ 2) : ℝ) := by
  rw [← unitBall_orderedConfigurationCongr_planeBase,
    Homeomorph.orderedConfigurationCongr_apply_val, Homeomorph.unitBall_apply_coe,
    OpenPartialHomeomorph.univUnitBall_apply, planeBase_apply, Complex.norm_natCast,
    Complex.real_smul, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- The points of the disc basepoint lie on the horizontal diameter. -/
@[simp]
theorem im_discBase_apply (k : Fin n) : ((discBase n).val k : ℂ).im = 0 := by
  rw [coe_discBase_apply, Complex.ofReal_im]

/-- The points of the disc basepoint increase from left to right with their labels. -/
theorem strictMono_re_discBase : StrictMono fun k : Fin n ↦ ((discBase n).val k : ℂ).re := by
  intro a b hab
  simp only [coe_discBase_apply, Complex.ofReal_re]
  set x : ℝ := ((a : ℕ) : ℝ)
  set y : ℝ := ((b : ℕ) : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hxy : x < y := Nat.cast_lt.mpr hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  -- Both sides are nonnegative, so compare the squares `x² (1 + y²) < y² (1 + x²)`.
  have hsqrt {s t : ℝ} (hs : 0 ≤ s) : s * √(1 + t ^ 2) = √(s ^ 2 * (1 + t ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
  rw [hsqrt hx, hsqrt (hx.trans hxy.le)]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

end OrderedConfiguration

namespace UnorderedConfiguration

/-- The standard basepoint of the unordered configuration space of the open unit disc: the set of
points `k / √(1 + k²)` of the horizontal diameter, for `k < n`. -/
noncomputable def discBase (n : ℕ) : UnorderedConfiguration (Fin n) (ball (0 : ℂ) 1) :=
  mk (OrderedConfiguration.discBase n)

@[simp]
theorem mk_discBase (n : ℕ) : mk (OrderedConfiguration.discBase n) = discBase n :=
  (rfl)

/-- The homeomorphism of unordered configuration spaces induced by `z ↦ z / √(1 + ‖z‖²)` sends the
plane basepoint to the disc basepoint. -/
@[simp]
theorem unitBall_unorderedConfigurationCongr_planeBase :
    Homeomorph.unitBall.unorderedConfigurationCongr (planeBase n) = discBase n := by
  rw [← mk_planeBase, Homeomorph.unorderedConfigurationCongr_mk,
    OrderedConfiguration.unitBall_orderedConfigurationCongr_planeBase, mk_discBase]

end UnorderedConfiguration

end TauCeti
