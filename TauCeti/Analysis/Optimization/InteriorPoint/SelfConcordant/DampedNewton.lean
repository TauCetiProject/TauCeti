/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Newton.Decrement

/-!
# The damped Newton map and sequence

The *damped Newton map* of a function `f` sends a point `x` to `x + (1 + λ(f, x))⁻¹ e(x)`, where
`e(x) = -D²f(x)⁻¹ Df(x)` is the Newton step at `x` for the equation `fderiv ℝ f = 0` and `λ(f, x)`
is the Newton decrement. The *damped Newton sequence* iterates this map from a starting point.

The local norm of the damped step is `λ(f, x) / (1 + λ(f, x))`
(`TauCeti.localNorm_dampedNewtonMap_sub`), which is less than `1`.

Both definitions make sense for every function. Where the second derivative is not invertible, the
Newton step is `0` and the damped Newton map fixes the point. Where `D²f(x)[e(x), e(x)] < 0`, the
Newton decrement is `0` and the damped Newton map takes the whole Newton step.

The step length `(1 + λ(f, x))⁻¹` depends on the Newton decrement only. The damped Newton method for
a system of equations (`TauCeti.IsDampedNewtonStep`) is a different one: it chooses the step length
by a test on the size of the residual.

The fixed-point and iteration lemmas follow the API of `TauCeti.newtonMap` and `TauCeti.newtonSeq`
in `TauCeti.Analysis.Calculus.Newton`.

## Main definitions

* `TauCeti.dampedNewtonMap f x`: the damped Newton map `x + (1 + λ(f, x))⁻¹ e(x)`.
* `TauCeti.dampedNewtonSeq f x₀ k`: its `k`-th iterate at `x₀`.

## Main results

* `TauCeti.localNorm_dampedNewtonMap_sub`: the local norm of the damped Newton step.
* `TauCeti.dampedNewtonMap_eq_self_iff_of_isInvertible`: where the second derivative is invertible,
  the fixed points of the damped Newton map are the points where the derivative vanishes.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, item V and (2.23).
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The *damped Newton map* `x ↦ x + (1 + λ(f, x))⁻¹ e(x)`, where `e(x) = -D²f(x)⁻¹ Df(x)` is the
Newton step at `x` for the equation `fderiv ℝ f = 0`, and `λ(f, x)` is the Newton decrement. It
fixes the points where the second derivative is not invertible. -/
noncomputable def dampedNewtonMap (f : E → ℝ) (x : E) : E :=
  x + (1 + newtonDecrement f x)⁻¹ • (newtonMap (fderiv ℝ f) x - x)

/-- The defining formula of `TauCeti.dampedNewtonMap`. -/
theorem dampedNewtonMap_def (f : E → ℝ) (x : E) :
    dampedNewtonMap f x =
      x + (1 + newtonDecrement f x)⁻¹ • (newtonMap (fderiv ℝ f) x - x) :=
  (rfl)

/-- The *damped Newton sequence* from `x₀`: its term of index `k` is the `k`-th iterate of the
damped Newton map at `x₀`. -/
noncomputable def dampedNewtonSeq (f : E → ℝ) (x₀ : E) (k : ℕ) : E :=
  (dampedNewtonMap f)^[k] x₀

/-- The defining formula of `TauCeti.dampedNewtonSeq`. -/
theorem dampedNewtonSeq_def (f : E → ℝ) (x₀ : E) (k : ℕ) :
    dampedNewtonSeq f x₀ k = (dampedNewtonMap f)^[k] x₀ :=
  (rfl)

/-- The local norm at `x` of the damped Newton step from `x` is `λ / (1 + λ)`, where `λ` is the
Newton decrement. This holds at every point. -/
@[simp]
theorem localNorm_dampedNewtonMap_sub (f : E → ℝ) (x : E) :
    localNorm f x (dampedNewtonMap f x - x) = newtonDecrement f x / (1 + newtonDecrement f x) := by
  have h := newtonDecrement_nonneg f x
  rw [dampedNewtonMap_def, add_sub_cancel_left, localNorm_smul, localNorm_newtonMap_fderiv_sub,
    abs_of_pos (by positivity), div_eq_inv_mul]

/-- The damped Newton map fixes `x` exactly when the Newton direction of the derivative of `f` at
`x` is `0`. -/
@[simp]
theorem dampedNewtonMap_eq_self_iff {f : E → ℝ} {x : E} :
    dampedNewtonMap f x = x ↔ newtonDir (fderiv ℝ f) x = 0 := by
  have h : (1 + newtonDecrement f x)⁻¹ ≠ 0 := by
    have := newtonDecrement_nonneg f x
    positivity
  rw [dampedNewtonMap_def, add_eq_left, smul_eq_zero_iff_right h, sub_eq_zero,
    newtonMap_eq_self_iff]

/-- Where the second derivative is invertible, the damped Newton map fixes `x` exactly when
`fderiv ℝ f x = 0`. -/
theorem dampedNewtonMap_eq_self_iff_of_isInvertible {f : E → ℝ} {x : E}
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) :
    dampedNewtonMap f x = x ↔ fderiv ℝ f x = 0 := by
  rw [dampedNewtonMap_eq_self_iff, newtonDir_eq_zero_iff hH]

/-- The damped Newton map fixes `x` where the second derivative is not invertible. -/
theorem dampedNewtonMap_eq_self_of_not_isInvertible {f : E → ℝ} {x : E}
    (hH : ¬ (fderiv ℝ (fderiv ℝ f) x).IsInvertible) : dampedNewtonMap f x = x :=
  dampedNewtonMap_eq_self_iff.2 (newtonDir_eq_zero_of_not_isInvertible hH)

/-- The damped Newton map fixes every `x` with `fderiv ℝ f x = 0`, whether or not the second
derivative is invertible. -/
theorem dampedNewtonMap_eq_self_of_fderiv_eq_zero {f : E → ℝ} {x : E} (h : fderiv ℝ f x = 0) :
    dampedNewtonMap f x = x := by
  rw [dampedNewtonMap_eq_self_iff, newtonDir_def, h, map_zero]

/-- The damped Newton sequence starts at `x₀`. -/
@[simp]
theorem dampedNewtonSeq_zero (f : E → ℝ) (x₀ : E) : dampedNewtonSeq f x₀ 0 = x₀ :=
  (rfl)

/-- The next term of the damped Newton sequence is the damped Newton map of the current one. -/
@[simp]
theorem dampedNewtonSeq_succ (f : E → ℝ) (x₀ : E) (k : ℕ) :
    dampedNewtonSeq f x₀ (k + 1) = dampedNewtonMap f (dampedNewtonSeq f x₀ k) := by
  simp only [dampedNewtonSeq_def, Function.iterate_succ_apply']

/-- The damped Newton sequence is constant if it starts at a point where the derivative of `f`
vanishes. -/
@[simp↓]
theorem dampedNewtonSeq_eq_self_of_fderiv_eq_zero {f : E → ℝ} {x : E} (h : fderiv ℝ f x = 0)
    (k : ℕ) : dampedNewtonSeq f x k = x := by
  rw [dampedNewtonSeq_def, Function.iterate_fixed (dampedNewtonMap_eq_self_of_fderiv_eq_zero h)]

end TauCeti
