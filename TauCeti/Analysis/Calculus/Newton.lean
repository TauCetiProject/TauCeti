/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Newton iteration

The Newton map `TauCeti.newtonMap` uses `fderiv` and `ContinuousLinearMap.inverse`
to correct a point. It fixes zeros of the function and points with noninvertible derivative.
The sequence `TauCeti.newtonSeq` iterates this map from a specified starting point.
-/

public section

open Function

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The Newton map subtracts the correction obtained by applying the inverse of `fderiv ℝ f x`
to `f x`. The correction is zero when the derivative is not invertible. -/
noncomputable def newtonMap (f : E → F) (x : E) : E :=
  x - (fderiv ℝ f x).inverse (f x)

/-- The formula for one Newton step at `x` in terms of the inverse derivative. -/
theorem newtonMap_def (f : E → F) (x : E) : newtonMap f x = x - (fderiv ℝ f x).inverse (f x) :=
  newtonMap.eq_def f x

/-- The Newton sequence from `x₀` evaluates the `n`-th iterate of `newtonMap f` at `x₀`. -/
noncomputable def newtonSeq (f : E → F) (x₀ : E) (n : ℕ) : E :=
  (newtonMap f)^[n] x₀

/-- The term of index `n` in the Newton sequence is the corresponding function iterate. -/
theorem newtonSeq_def (f : E → F) (x₀ : E) (n : ℕ) : newtonSeq f x₀ n = (newtonMap f)^[n] x₀ :=
  newtonSeq.eq_def f x₀ n

/-- The Newton map fixes `x` exactly when the inverse-derivative correction is zero. -/
@[simp] theorem newtonMap_eq_self_iff {f : E → F} {x : E} :
    newtonMap f x = x ↔ (fderiv ℝ f x).inverse (f x) = 0 := by
  rw [newtonMap_def, sub_eq_self]

/-- At a point with invertible derivative, the Newton map fixes `x` exactly when `f x = 0`. -/
theorem newtonMap_eq_self_iff_of_isInvertible {f : E → F} {x : E}
    (h : (fderiv ℝ f x).IsInvertible) : newtonMap f x = x ↔ f x = 0 := by
  rw [newtonMap_eq_self_iff, h.inverse_apply_eq, map_zero]

/-- The Newton map fixes `x` when `fderiv ℝ f x` is not invertible. -/
theorem newtonMap_eq_self_of_not_isInvertible {f : E → F} {x : E}
    (h : ¬ (fderiv ℝ f x).IsInvertible) : newtonMap f x = x := by
  have hinv : (fderiv ℝ f x).inverse = (0 : F →L[ℝ] E) :=
    ContinuousLinearMap.inverse_of_not_isInvertible h
  simp only [newtonMap_eq_self_iff, hinv, zero_apply]

/-- The Newton map fixes any zero `x` of `f`, whether or not its derivative is invertible. -/
theorem newtonMap_eq_self_of_eq_zero {f : E → F} {x : E} (h : f x = 0) : newtonMap f x = x := by
  simp only [newtonMap_eq_self_iff, h, map_zero]

/-- The Newton sequence starts at `x₀`. -/
@[simp] theorem newtonSeq_zero (f : E → F) (x₀ : E) : newtonSeq f x₀ 0 = x₀ := by
  simp only [newtonSeq_def, Function.iterate_zero_apply]

/-- The next term of `newtonSeq` is obtained by applying `newtonMap` to the current term. -/
@[simp] theorem newtonSeq_succ (f : E → F) (x₀ : E) (n : ℕ) :
    newtonSeq f x₀ (n + 1) = newtonMap f (newtonSeq f x₀ n) := by
  simp only [newtonSeq_def, Function.iterate_succ_apply']

/-- Newton iteration stops exactly at a zero or at a point with noninvertible derivative.
The latter case reflects the convention for the inverse of a continuous linear map. -/
theorem newtonSeq_succ_eq_iff (f : E → F) (x₀ : E) (n : ℕ) :
    newtonSeq f x₀ (n + 1) = newtonSeq f x₀ n ↔
      f (newtonSeq f x₀ n) = 0 ∨ ¬(fderiv ℝ f (newtonSeq f x₀ n)).IsInvertible := by
  rw [newtonSeq_succ]
  by_cases h : (fderiv ℝ f (newtonSeq f x₀ n)).IsInvertible
  · rw [newtonMap_eq_self_iff_of_isInvertible h, or_iff_left (not_not.mpr h)]
  · exact iff_of_true (newtonMap_eq_self_of_not_isInvertible h) (.inr h)

/-- Once two consecutive Newton iterates agree, all later iterates agree with them. -/
theorem newtonSeq_eq_of_succ_eq {f : E → F} {x₀ : E} {n : ℕ}
    (h : newtonSeq f x₀ (n + 1) = newtonSeq f x₀ n) (k : ℕ) :
    newtonSeq f x₀ (n + k) = newtonSeq f x₀ n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, newtonSeq_succ, ih, ← newtonSeq_succ, h]

end TauCeti
