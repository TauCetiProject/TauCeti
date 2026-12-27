/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.SecondDerivative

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
* `TauCeti.waveOp_curry_eq_sub_sum`: for a `C²` function `φ` on `ℝ × E`, the wave operator is
  `∂²φ((1, 0), (1, 0)) - ∑ᵢ ∂²φ((0, bᵢ), (0, bᵢ))` in any orthonormal basis `b` of `E`.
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

/-- For a `C²` function `φ` on `ℝ × E`, the wave operator of `φ`, read as a function of `t` and
`x`, is `∂²φ((1, 0), (1, 0)) - ∑ᵢ ∂²φ((0, bᵢ), (0, bᵢ))` for any orthonormal basis `b` of `E`,
with `∂²φ` the second Fréchet derivative. -/
theorem waveOp_curry_eq_sub_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {φ : ℝ × E → F} (hφ : ContDiff ℝ 2 φ) (p : ℝ × E) :
    waveOp (Function.curry φ) p.1 p.2 = fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) -
      ∑ i, fderiv ℝ (fderiv ℝ φ) p (0, b i) (0, b i) := by
  obtain ⟨t, x⟩ := p
  -- The time slice is `φ` along the line `γ s = (s, x)`, with `γ' = (1, 0)` and `γ'' = 0`.
  have hγ : (deriv fun s : ℝ ↦ (s, x)) = fun _ ↦ ((1 : ℝ), (0 : E)) :=
    funext fun s ↦ ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)).deriv
  have htt : deriv (deriv fun s ↦ Function.curry φ s x) t =
      fderiv ℝ (fderiv ℝ φ) (t, x) (1, 0) (1, 0) := by
    have h := iteratedDeriv_two_comp (f := φ) (γ := fun s : ℝ ↦ (s, x)) (t := t) hφ.contDiffAt
      (by fun_prop : ContDiff ℝ 2 fun s : ℝ ↦ (s, x)).contDiffAt
    simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, hγ, deriv_const', id, map_zero, add_zero] at h
    exact h
  have hx : Function.curry φ t = fun y ↦ φ (t, y) := funext (Function.curry_apply φ t)
  rw [waveOp_def, htt, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, hx]
  simp [iteratedFDeriv_two_apply, fderiv_fderiv_slice_right_apply hφ.contDiffAt]

end WaveOp

end TauCeti
