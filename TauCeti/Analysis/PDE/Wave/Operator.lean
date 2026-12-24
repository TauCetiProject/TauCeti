/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Calculus.Deriv.Second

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
* `DifferentiableAt.timeDeriv_sub`, `ContDiffAt.waveOp_sub`: subtraction laws for the time
  derivative and the wave operator.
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

/-- The time derivative of a difference `u - v` at `(t, x)` is the difference of the time
derivatives, when both time sections through `x` are differentiable at `t`. -/
@[simp]
theorem _root_.DifferentiableAt.timeDeriv_sub {u v : ℝ → E → F} {t : ℝ} {x : E}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) (hv : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    timeDeriv (u - v) t x = timeDeriv u t x - timeDeriv v t x :=
  deriv_fun_sub hu hv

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

/-- The wave operator of a difference `u - v` at `(t, x)` is the difference of the wave
operators, when the time sections through `x` are `C²` at `t` and the space sections at time
`t` are `C²` at `x`. -/
@[simp]
theorem _root_.ContDiffAt.waveOp_sub {u v : ℝ → E → F} {t : ℝ} {x : E}
    (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t) (hvt : ContDiffAt ℝ 2 (fun s ↦ v s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) (hvx : ContDiffAt ℝ 2 (v t) x) :
    waveOp (u - v) t x = waveOp u t x - waveOp v t x := by
  simp only [waveOp_def, Pi.sub_apply]
  rw [deriv_deriv_fun_sub hut hvt, hux.laplacian_sub hvx]
  abel

end WaveOp

end TauCeti
