/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Dini derivatives

The four one-sided Dini derivatives of a real function are the limits superior and inferior of
its secant `slope` in `EReal`. The theorem `hasDerivAt_iff_dini` characterizes a derivative
by their common finite value, using Mathlib's `hasDerivAt_iff_tendsto_slope_left_right` and the
order-topological connection between convergence and `Filter.limsup` and `Filter.liminf`.
-/

public section

open Filter Set Topology

namespace TauCeti.Analysis

/-- The upper right Dini derivative: the `EReal` limit superior of `slope f x y` as `y`
approaches `x` from above. -/
noncomputable def upperRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y ↦ (slope f x y : EReal)) (𝓝[>] x)

/-- The upper right Dini derivative equals the limit superior of the right-hand secant slopes
in `EReal`. -/
theorem upperRightDini_def (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini f x = limsup (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) := (rfl)

/-- The lower right Dini derivative: the `EReal` limit inferior of `slope f x y` as `y`
approaches `x` from above. -/
noncomputable def lowerRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y ↦ (slope f x y : EReal)) (𝓝[>] x)

/-- The lower right Dini derivative equals the limit inferior of the right-hand secant slopes
in `EReal`. -/
theorem lowerRightDini_def (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x = liminf (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) := (rfl)

/-- The upper left Dini derivative: the `EReal` limit superior of `slope f x y` as `y`
approaches `x` from below. -/
noncomputable def upperLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y ↦ (slope f x y : EReal)) (𝓝[<] x)

/-- The upper left Dini derivative equals the limit superior of the left-hand secant slopes
in `EReal`. -/
theorem upperLeftDini_def (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini f x = limsup (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) := (rfl)

/-- The lower left Dini derivative: the `EReal` limit inferior of `slope f x y` as `y`
approaches `x` from below. -/
noncomputable def lowerLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y ↦ (slope f x y : EReal)) (𝓝[<] x)

/-- The lower left Dini derivative equals the limit inferior of the left-hand secant slopes
in `EReal`. -/
theorem lowerLeftDini_def (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x = liminf (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) := (rfl)

/-- A real function has derivative `d` at `x` exactly when all four Dini derivatives there
equal the finite value `(d : EReal)` (Bruckner, *Differentiation of Real Functions*,
Chapter IV, Theorem 1.1). -/
theorem hasDerivAt_iff_dini {f : ℝ → ℝ} {d x : ℝ} :
    HasDerivAt f d x ↔
      upperRightDini f x = (d : EReal) ∧ lowerRightDini f x = (d : EReal) ∧
      upperLeftDini f x = (d : EReal) ∧ lowerLeftDini f x = (d : EReal) := by
  rw [hasDerivAt_iff_tendsto_slope_left_right,
    ← EReal.tendsto_coe (f := 𝓝[<] x), ← EReal.tendsto_coe (f := 𝓝[>] x)]
  simp only [upperRightDini_def, lowerRightDini_def, upperLeftDini_def, lowerLeftDini_def]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨hr.limsup_eq, hr.liminf_eq, hl.limsup_eq, hl.liminf_eq⟩
  · rintro ⟨hrSup, hrInf, hlSup, hlInf⟩
    have hl : Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) (𝓝 (d : EReal)) :=
      tendsto_of_liminf_eq_limsup hlInf hlSup
    have hr : Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) (𝓝 (d : EReal)) :=
      tendsto_of_liminf_eq_limsup hrInf hrSup
    exact ⟨hl, hr⟩

end TauCeti.Analysis
