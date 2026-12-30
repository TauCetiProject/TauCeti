/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Linear families of functions in Lᵖ

Taking the almost-everywhere class of each member of a linear family of functions
preserves linearity at every exponent.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace LinearMap

variable {X V F R : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
  [NormedRing R] [AddCommMonoid V] [Module R V] [NormedAddCommGroup F]
  [Module R F] [IsBoundedSMul R F] (E : V →ₗ[R] (X → F)) (hE : ∀ v, MemLp (E v) p μ)

/-- Realize a linear family of Lᵖ functions as a linear map into Lᵖ classes. -/
noncomputable def toLp : V →ₗ[R] Lp F p μ where
  toFun v := (hE v).toLp (E v)
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (map_add E u v))
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (map_smul E c v))

@[simp] theorem toLp_apply (v : V) : E.toLp hE v = (hE v).toLp (E v) := (rfl)

end LinearMap
