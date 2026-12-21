/-
Copyright (c) 2026 Jin Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import Mathlib.Data.Fintype.Order

/-!
# Pointwise infima of Boolean-valued functions

For any set `T` of Boolean-valued functions, `Pi.sInf_apply_eq_true_iff` and
`Pi.sInf_apply_eq_false_iff` characterize when `sInf T v` is respectively true or false.
-/

public section

namespace Bool

end Bool

namespace Pi

/-- A pointwise infimum is true exactly when every function in the set is true there. -/
theorem sInf_apply_eq_true_iff {V : Type*} (T : Set (V → Bool)) (v : V) :
    sInf T v = true ↔ ∀ τ ∈ T, τ v = true := by
  rw [sInf_apply]
  simp only [← top_eq_true, iInf_eq_top, SetCoe.forall]

/-- A pointwise infimum is false exactly when some function in the set is false there. -/
theorem sInf_apply_eq_false_iff {V : Type*} (T : Set (V → Bool)) (v : V) :
    sInf T v = false ↔ ∃ τ ∈ T, τ v = false := by
  rw [← Bool.eq_false_eq_not_eq_true, sInf_apply_eq_true_iff]
  push Not
  simp only [Bool.eq_false_eq_not_eq_true]

end Pi
