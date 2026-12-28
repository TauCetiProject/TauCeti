/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes

/-!
# The convective term as the Leray projection of `(u · ∇) v`

Let `E` be a real inner product space of dimension `d ∈ {2, 3, 4}`, and write `H¹_σ(E)` for the
solenoidal Sobolev space `TauCeti.SolenoidalW1p E 2 volume`. The convective term
`B : H¹_σ(E) × H¹_σ(E) → (H¹_σ(E))*`, `B(u, v) w = ∫ ⟪(u · ∇) v, w⟫`, is
`TauCeti.SolenoidalW1p.convectiveFormL`. It is the nonlinear term of the weak formulation of the
Navier–Stokes equations: a weak solution `u` satisfies `∂ₜu = νΔu - B(u, u) + ℙf` in `(H¹_σ)*`.

This file shows that when `(u · ∇) v` is square integrable, `B(u, v)` is the functional of its
Leray projection `ℙ((u · ∇) v)` in the Gelfand triple `H¹_σ ↪ L²_σ ↪ (H¹_σ)*`. In general
`(u · ∇) v` only lies in `L^{4/3}`, and `B(u, v)` is the weak form of `ℙ((u · ∇) v)`.

## Main declarations

* `TauCeti.SolenoidalW1p.convectiveFormL_apply_apply_eq_gelfandDual`: `B(u, v)` is the functional of
  `ℙ((u · ∇) v)` when `(u · ∇) v ∈ L²`.

The map `B`, its integral formula, its antisymmetry, its bounds and its integrability in time are
in `TauCeti.Analysis.PDE.Incompressible.Convective.Form`.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter II, §1 and Chapter III, §3.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace SolenoidalW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (hd : finrank ℝ E ∈ Icc 2 4) (u v : SolenoidalW1p E 2 volume)

/-- **The convective term is the weak form of `ℙ((u · ∇) v)`.** If the convective derivative
`(u · ∇) v` is almost everywhere equal to a field `g ∈ L²`, then `B(u, v)` is the functional of the
Leray projection `ℙg` in the Gelfand triple `H¹_σ ↪ L²_σ ↪ (H¹_σ)*`. -/
theorem convectiveFormL_apply_apply_eq_gelfandDual {g : Lp E 2 (volume : Measure E)}
    (hg : ⇑g =ᵐ[volume] fun x ↦
      weakFDerivL E 2 volume v x ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)) :
    convectiveFormL hd u v =
      (toLpL E 2 volume).gelfandDual (solenoidalProjection volume g) := by
  ext w
  rw [gelfandDual_toLpL_solenoidalProjection_apply, convectiveFormL_apply_apply_apply,
    L2.inner_def]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

end SolenoidalW1p

end TauCeti
