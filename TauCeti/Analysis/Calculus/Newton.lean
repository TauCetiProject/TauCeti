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
@[simp] theorem newtonMap_apply (f : E → F) (x : E) :
    newtonMap f x = x - (fderiv ℝ f x).inverse (f x) :=
  newtonMap.eq_def f x

/-- The Newton sequence from `x₀` evaluates the `n`-th iterate of `newtonMap f` at `x₀`. -/
noncomputable def newtonSeq (f : E → F) (x₀ : E) (n : ℕ) : E :=
  (newtonMap f)^[n] x₀

/-- The term of index `n` in the Newton sequence is the corresponding function iterate. -/
@[simp] theorem newtonSeq_apply (f : E → F) (x₀ : E) (n : ℕ) :
    newtonSeq f x₀ n = (newtonMap f)^[n] x₀ :=
  newtonSeq.eq_def f x₀ n

/-- The Newton map fixes `x` when `fderiv ℝ f x` is not invertible. -/
theorem newtonMap_eq_self_of_not_invertible {f : E → F} {x : E}
    (h : ¬ (fderiv ℝ f x).IsInvertible) : newtonMap f x = x := by
  have hinv : (fderiv ℝ f x).inverse = (0 : F →L[ℝ] E) :=
    ContinuousLinearMap.inverse_of_not_isInvertible h
  simp only [newtonMap_apply, hinv, zero_apply, sub_zero]

/-- The Newton map fixes any zero `x` of `f`, whether or not its derivative is invertible. -/
theorem newtonMap_eq_self_of_eq_zero {f : E → F} {x : E} (h : f x = 0) : newtonMap f x = x := by
  simp only [newtonMap_apply, h, map_zero, sub_zero]

/-- The next term of `newtonSeq` is obtained by applying `newtonMap` to the current term. -/
theorem newtonSeq_succ (f : E → F) (x₀ : E) (n : ℕ) :
    newtonSeq f x₀ (n + 1) = newtonMap f (newtonSeq f x₀ n) := by
  simp only [newtonSeq_apply, Function.iterate_succ_apply']

end TauCeti
