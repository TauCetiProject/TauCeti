/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components

/-!
# `SL(n, ℝ)` is path connected

The group `SL(n, ℝ)` is path connected, being a retract of the path connected group `GL⁺(n, ℝ)` by
`g ↦ (det g)^(-1/n) • g`.

## Main results

* `Matrix.SpecialLinearGroup.pathConnectedSpace_real`: `SL(n, ℝ)` is path connected.
-/

public section

open Matrix

namespace Matrix.SpecialLinearGroup

/-- **`SL(n, ℝ)` is path connected**, for every finite index type `n`. -/
theorem pathConnectedSpace_real (n : Type*) [Fintype n] [DecidableEq n] :
    PathConnectedSpace (SpecialLinearGroup n ℝ) := by
  -- `g ↦ (det g)^(-1/n) • g` retracts `GL⁺(n, ℝ)` onto `SL(n, ℝ)`
  let c : GLPos n ℝ → ℝ := fun g ↦
    ((g : GL n ℝ) : Matrix n n ℝ).det ^ (-(Fintype.card n : ℝ)⁻¹)
  have hpos (g : GLPos n ℝ) : 0 < ((g : GL n ℝ) : Matrix n n ℝ).det := g.property
  let r : GLPos n ℝ → SpecialLinearGroup n ℝ := fun g ↦
    ⟨c g • ((g : GL n ℝ) : Matrix n n ℝ), by
      rcases isEmpty_or_nonempty n with hn | hn
      · simp
      · have hn' : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        rw [det_smul, ← Real.rpow_natCast, ← Real.rpow_mul (hpos g).le,
          neg_mul, inv_mul_cancel₀ hn', Real.rpow_neg_one, inv_mul_cancel₀ (hpos g).ne']⟩
  have hdet : Continuous fun g : GLPos n ℝ ↦ ((g : GL n ℝ) : Matrix n n ℝ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have hr : Continuous r := by
    have hc : Continuous c := hdet.matrix_det.rpow_const fun g ↦ .inl (hpos g).ne'
    exact (hc.smul hdet).subtype_mk _
  refine Function.Surjective.pathConnectedSpace (f := r) (fun g ↦ ⟨⟨toGL g, ?_⟩, ?_⟩) hr
  · simp [GLPos]
  · exact Subtype.ext (by simp [r, c])

end Matrix.SpecialLinearGroup
