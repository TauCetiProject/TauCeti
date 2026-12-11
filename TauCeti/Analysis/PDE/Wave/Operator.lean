/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The time derivative and wave operator

For functions `u : ℝ → E → F`, `TauCeti.timeDeriv u` differentiates in time while
`TauCeti.waveOp u` is the wave operator `P u = ∂_t² u - Δ u`, with Mathlib's spatial
Laplacian. These operators provide the differential expressions used in wave equations
and null-form identities.

`TauCeti.waveOp_eq_timeDeriv_timeDeriv_sub_laplacian` expresses the wave operator in
terms of the time derivative and the spatial Laplacian.
-/

public section

open Laplacian

namespace TauCeti

section TimeDeriv

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative `∂_t u(t, x)` of a function of `(t, x) ∈ ℝ × E`. -/
noncomputable def timeDeriv (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (fun s ↦ u s x) t

theorem timeDeriv_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t :=
  (rfl)

end TimeDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section WaveOp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The wave operator `P u = ∂_t² u - Δ u`, with Mathlib's Laplacian in `x`. -/
noncomputable def waveOp (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (deriv fun s ↦ u s x) t - Δ (u t) x

theorem waveOp_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = deriv (deriv fun s ↦ u s x) t - Δ (u t) x :=
  (rfl)

/-- The wave operator is the second time derivative minus the spatial Laplacian. -/
theorem waveOp_eq_timeDeriv_timeDeriv_sub_laplacian (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = timeDeriv (timeDeriv u) t x - Δ (u t) x :=
  (rfl)

end WaveOp

end TauCeti
