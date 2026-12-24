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
function that agrees with it almost everywhere is `1_{(0, ∞)}` almost everywhere, and in particular
vanishes almost everywhere on `{t ≤ 0}`: the derivative vanishes on level sets, whichever
representatives are used.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.Examples

/-- `t ↦ max t 0` has the weak derivative `1_{(0, ∞)}` on the line. -/
theorem hasWeakFDerivOn_max_id_zero : HasWeakFDerivOn volume (⊤ : Opens ℝ) (fun t : ℝ ↦ max t 0)
    ({t : ℝ | 0 < t}.indicator fun _ ↦ ContinuousLinearMap.id ℝ ℝ) :=
  (hasWeakFDerivOn_of_eqOn_continuousLinearMap (u := fun t : ℝ ↦ t) (A := .id ℝ ℝ)
    fun t _ ↦ (ContinuousLinearMap.id_apply t).symm).max_const 0

variable {u : ℝ → ℝ} {Du : ℝ → ℝ →L[ℝ] ℝ}

/-- Every weak derivative of `t ↦ max t 0`, changed on a null set, vanishes almost everywhere on
`{t ≤ 0}`, the zero set of `t ↦ max t 0`. -/
theorem ae_eq_zero_of_nonpos_of_ae_eq_max_id_zero (hu : u =ᵐ[volume] fun t ↦ max t 0)
    (hDu : HasWeakFDerivOn volume (⊤ : Opens ℝ) u Du) : ∀ᵐ t, t ≤ 0 → Du t = 0 := by
  have hlevel : ∀ᵐ t, u t = 0 → Du t = 0 := by simpa using hDu.ae_eq_zero_on_level_set 0
  filter_upwards [hu, hlevel] with t ht hDt ht0
  exact hDt (ht.trans (max_eq_right ht0))

/-- Every weak derivative of `t ↦ max t 0`, changed on a null set, is `1_{(0, ∞)}` almost
everywhere. -/
theorem ae_eq_indicator_of_ae_eq_max_id_zero (hu : u =ᵐ[volume] fun t ↦ max t 0)
    (hDu : HasWeakFDerivOn volume (⊤ : Opens ℝ) u Du) :
    Du =ᵐ[volume] {t : ℝ | 0 < t}.indicator fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
  simpa using hDu.ae_eq (hasWeakFDerivOn_max_id_zero.congr_ae (by simpa using hu.symm))

end TauCeti.Examples
