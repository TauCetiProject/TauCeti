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
The correction it subtracts is the Newton direction `TauCeti.newtonDir`.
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

/-- The Newton direction `d = Df(x)⁻¹ f(x)`; it is `0` where `Df(x)` is not invertible. -/
noncomputable def newtonDir (f : E → F) (x : E) : E :=
  (fderiv ℝ f x).inverse (f x)

/-- The Newton direction in terms of the inverse derivative. -/
theorem newtonDir_def (f : E → F) (x : E) : newtonDir f x = (fderiv ℝ f x).inverse (f x) :=
  newtonDir.eq_def f x

/-- The undamped Newton step is the step along the Newton direction. -/
theorem newtonMap_eq_sub_newtonDir (f : E → F) (x : E) : newtonMap f x = x - newtonDir f x := by
  rw [newtonMap_def, newtonDir_def]

/-- The Newton direction is `0` where `fderiv ℝ f x` is not invertible. -/
@[simp] theorem newtonDir_of_not_isInvertible {f : E → F} {x : E}
    (h : ¬ (fderiv ℝ f x).IsInvertible) : newtonDir f x = 0 := by
  rw [newtonDir_def, ContinuousLinearMap.inverse_of_not_isInvertible h, zero_apply]

/-- The Newton direction is `0` at a zero of `f`. -/
@[simp] theorem newtonDir_of_eq_zero {f : E → F} {x : E} (h : f x = 0) : newtonDir f x = 0 := by
  rw [newtonDir_def, h, map_zero]

/-- Where `fderiv ℝ f x` is invertible, it maps the Newton direction to `f x`. -/
theorem fderiv_apply_newtonDir {f : E → F} {x : E} (h : (fderiv ℝ f x).IsInvertible) :
    fderiv ℝ f x (newtonDir f x) = f x := by
  rw [newtonDir_def, h.self_apply_inverse]

/-- A nonzero Newton direction forces `fderiv ℝ f x` to be invertible. -/
theorem isInvertible_of_newtonDir_ne_zero {f : E → F} {x : E} (h : newtonDir f x ≠ 0) :
    (fderiv ℝ f x).IsInvertible :=
  not_not.1 (mt newtonDir_of_not_isInvertible h)

/-- A nonzero Newton direction forces `f x ≠ 0`. -/
theorem ne_zero_of_newtonDir_ne_zero {f : E → F} {x : E} (h : newtonDir f x ≠ 0) : f x ≠ 0 :=
  mt newtonDir_of_eq_zero h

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

end TauCeti
