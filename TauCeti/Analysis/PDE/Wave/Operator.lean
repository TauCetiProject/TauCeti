/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The time derivative and the wave operator

For a function `u : ℝ → E → F` of time `t ∈ ℝ` and position `x ∈ E`, this file defines the time
derivative `∂ₜu(t, x)` and the wave operator `Pu = ∂ₜ²u - Δu`, with Mathlib's derivative `deriv`
in `t` and Mathlib's Laplacian `Δ` in `x`. Both are pointwise: they need no regularity of `u`,
and where a derivative does not exist, Mathlib's convention gives the value `0`.

## Main definitions

* `TauCeti.timeDeriv u t x`: the time derivative `∂ₜu(t, x)`, the derivative of `s ↦ u s x` at `t`.
* `TauCeti.waveOp u t x`: the wave operator `Pu(t, x) = ∂ₜ²u(t, x) - Δu(t, x)` on a
  finite-dimensional real inner product space `E`.

## Main statements

* `TauCeti.timeDeriv_def`, `TauCeti.waveOp_def`: the unfolding lemmas.
* `TauCeti.timeDeriv_comp_const_add`, `TauCeti.waveOp_comp_const_add`: both operators commute
  with translation in time, `u ↦ (t ↦ u (a + t))`.
-/

public section

noncomputable section

open scoped Laplacian

namespace TauCeti

section TimeDeriv

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative `∂ₜu(t, x)` of a function `u` of `(t, x) ∈ ℝ × E`: the derivative of
`s ↦ u s x` at `t`. -/
def timeDeriv (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (fun s ↦ u s x) t

/-- The time derivative unfolds to the derivative of the time section. -/
theorem timeDeriv_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t :=
  (rfl)

/-- The time derivative commutes with translation in time. -/
@[simp]
theorem timeDeriv_comp_const_add (u : ℝ → E → F) (a t : ℝ) (x : E) :
    timeDeriv (fun s ↦ u (a + s)) t x = timeDeriv u (a + t) x := by
  rw [timeDeriv_def, timeDeriv_def, deriv_comp_const_add (fun s ↦ u s x) a t]

end TimeDeriv

section WaveOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The wave operator `Pu = ∂ₜ²u - Δu` of a function `u` of `(t, x) ∈ ℝ × E`: the second
derivative of `s ↦ u s x` at `t` minus the Laplacian of `u t` at `x`. -/
def waveOp (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (deriv fun s ↦ u s x) t - Δ (u t) x

/-- The wave operator unfolds to `∂ₜ²u - Δu`. -/
theorem waveOp_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = deriv (deriv fun s ↦ u s x) t - Δ (u t) x :=
  (rfl)

/-- The wave operator commutes with translation in time. -/
@[simp]
theorem waveOp_comp_const_add (u : ℝ → E → F) (a t : ℝ) (x : E) :
    waveOp (fun s ↦ u (a + s)) t x = waveOp u (a + t) x := by
  have h : (deriv fun s ↦ u (a + s) x) = fun r ↦ deriv (fun s ↦ u s x) (a + r) :=
    funext (deriv_comp_const_add (fun s ↦ u s x) a)
  rw [waveOp_def, waveOp_def, h, deriv_comp_const_add]

end WaveOp

end TauCeti
