/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Truncation

/-!
# The positive part of the identity of the line

The function `t ↦ max t 0` on `ℝ` has the weak derivative `1_{(0, ∞)}`. Every weak derivative of a
function that agrees with it almost everywhere vanishes almost everywhere where that function is
zero: the derivative vanishes on level sets, whichever representatives are used.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.Examples

/-- `t ↦ max t 0` has the weak derivative `1_{(0, ∞)}` on the line. -/
theorem hasWeakFDerivOn_max_id_zero : HasWeakFDerivOn volume (⊤ : Opens ℝ) (fun t : ℝ ↦ max t 0)
    ((Ioi (0 : ℝ)).indicator fun _ ↦ ContinuousLinearMap.id ℝ ℝ) :=
  (hasWeakFDerivOn_of_eqOn_continuousLinearMap (u := fun t : ℝ ↦ t)
    (A := .id ℝ ℝ)
    fun _ _ ↦ rfl).max_const 0

/-- Every weak derivative of `t ↦ max t 0`, changed on a null set, vanishes almost everywhere where
the changed function is `0`. -/
theorem ae_eq_zero_of_hasWeakFDerivOn_of_ae_eq_max_id_zero {u : ℝ → ℝ} {Du : ℝ → ℝ →L[ℝ] ℝ}
    (hu : u =ᵐ[volume] fun t ↦ max t 0) (hDu : HasWeakFDerivOn volume (⊤ : Opens ℝ) u Du) :
    (∀ᵐ t, u t = 0 → Du t = 0) ∧
      Du =ᵐ[volume] (Ioi (0 : ℝ)).indicator fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
  constructor
  · simpa using hDu.ae_eq_zero_on_level_set 0
  · simpa using hDu.ae_eq (hasWeakFDerivOn_max_id_zero.congr_ae (by simpa using hu.symm))

end TauCeti.Examples
