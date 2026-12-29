/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.Basic
public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.Phase

/-!
# Stability functions as weak stability functions

A stability function (`CategoryTheory.StabilityFunction`) sends every nonzero object into the
semi-closed upper half-plane, so it is a weak stability function
(`CategoryTheory.StabilityFunction.toWeakStabilityFunction`) whose zero-charge subcategory
contains only the zero objects. The phase of a nonzero object is the phase of its slope
(`WithTop.phaseOfSlope`), so phases and slopes are ordered alike, and
the semistable objects in the two senses agree.

## Main definitions

* `CategoryTheory.StabilityFunction.toWeakStabilityFunction`: a stability function as a weak
  stability function.

## Main results

* `CategoryTheory.StabilityFunction.zeroCharge_toWeakStabilityFunction`: `A⁰ = 0`.
* `CategoryTheory.StabilityFunction.phase_eq_phaseOfSlope`: the phase of a nonzero object is
  `φ(μ)`, so it is its phase for the weak stability function
  (`CategoryTheory.StabilityFunction.phase_toWeakStabilityFunction`).
* `CategoryTheory.StabilityFunction.isSemistable_toWeakStabilityFunction_iff`: semistability in
  the sense of slopes is semistability in the sense of phases.

## References

* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson–Thomas invariants*, J. reine angew. Math. 747 (2019), §2.1.
* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definitions 2.1 and 2.2.
-/

public section

open TauCeti

namespace CategoryTheory

open Limits

universe w v u

namespace StabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (Z : StabilityFunction C)

/-- A stability function is a weak stability function, with the same central charge. -/
def toWeakStabilityFunction : WeakStabilityFunction C where
  centralCharge := Z.centralCharge
  arg_pos X hX := Z.arg_pos X fun h ↦ hX (by rw [AbelianK0.of_eq_zero_of_isZero h, map_zero])

-- The body is not exposed, so the rewrite rule is written by hand rather than by `@[simps]`.
/-- A stability function and the weak stability function it defines have the same central
charge. -/
@[simp]
lemma toWeakStabilityFunction_centralCharge :
    Z.toWeakStabilityFunction.centralCharge = Z.centralCharge :=
  (rfl)

/-- **`A⁰ = 0`**: the zero-charge subcategory of a stability function consists of the zero
objects. -/
@[simp]
theorem zeroCharge_toWeakStabilityFunction :
    Z.toWeakStabilityFunction.zeroCharge = (IsZero : ObjectProperty C) :=
  funext fun _ ↦ propext <| by
    rw [WeakStabilityFunction.zeroCharge_def, toWeakStabilityFunction_centralCharge,
      centralCharge_eq_zero_iff]

/-- **Phases are phases of slopes**: the phase of a nonzero object is `φ(μ)`, for its slope `μ`
with respect to `Z` as a weak stability function. -/
theorem phase_eq_phaseOfSlope {X : C} (hX : ¬ IsZero X) :
    Z.phase X = (Z.toWeakStabilityFunction.slope X).phaseOfSlope := by
  rw [WeakStabilityFunction.slope_def, toWeakStabilityFunction_centralCharge,
    WithTop.phaseOfSlope_chargeSlope (Z.arg_pos X hX), phase_apply]

/-- The phase of a nonzero object is its phase with respect to `Z` as a weak stability function. For
a zero object the first is `0` and the second is `1`. -/
theorem phase_toWeakStabilityFunction {X : C} (hX : ¬ IsZero X) :
    Z.toWeakStabilityFunction.phase X = Z.phase X := by
  rw [Z.phase_eq_phaseOfSlope hX, WeakStabilityFunction.phase_def]

/-- For nonzero objects, phases are ordered as slopes. -/
theorem phase_le_phase_iff_slope_le_slope {X Y : C} (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    Z.phase X ≤ Z.phase Y ↔
      Z.toWeakStabilityFunction.slope X ≤ Z.toWeakStabilityFunction.slope Y := by
  rw [Z.phase_eq_phaseOfSlope hX, Z.phase_eq_phaseOfSlope hY,
    WithTop.phaseOfSlope_strictMono.le_iff_le]

/-- For nonzero objects, strict phase inequalities agree with strict slope inequalities. -/
theorem phase_lt_phase_iff_slope_lt_slope {X Y : C} (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    Z.phase X < Z.phase Y ↔
      Z.toWeakStabilityFunction.slope X < Z.toWeakStabilityFunction.slope Y :=
  lt_iff_lt_of_le_iff_le (Z.phase_le_phase_iff_slope_le_slope hY hX)

/-- **Semistable objects agree**: an object is semistable for `Z` as a weak stability function,
in the sense of slopes, exactly when it is semistable for `Z`, in the sense of phases. -/
theorem isSemistable_toWeakStabilityFunction_iff {X : C} :
    Z.toWeakStabilityFunction.IsSemistable X ↔ Z.IsSemistable X := by
  rw [WeakStabilityFunction.isSemistable_iff]
  exact ⟨fun ⟨hX, h⟩ ↦ ⟨hX, fun Y i _ hY ↦
      (Z.phase_le_phase_iff_slope_le_slope hY hX).2 (h i hY)⟩,
    fun h ↦ ⟨h.not_isZero, fun Y i _ hY ↦
      (Z.phase_le_phase_iff_slope_le_slope hY h.not_isZero).1 (h.phase_le_of_mono i hY)⟩⟩

end StabilityFunction

end CategoryTheory
