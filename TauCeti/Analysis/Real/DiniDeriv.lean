/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Dini derivatives of real functions

The four one-sided Dini derivatives are the `limsup` and `liminf` of the
`EReal`-valued difference quotient, formed using `slope`.
`hasDerivAt_iff_dini` characterizes the ordinary derivative by agreement
of these four values at a finite limit.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.Real

/-- The upper right Dini derivative is the `limsup` of the slope as the second point approaches
`x` from the right, taken in `EReal` (Hewitt–Stromberg, (17.1)). -/
noncomputable def upperRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y ↦ (slope f x y : EReal)) (𝓝[>] x)

/-- The lower right Dini derivative is the `liminf` of the slope as the second point approaches
`x` from the right, taken in `EReal` (Hewitt–Stromberg, (17.1)). -/
noncomputable def lowerRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y ↦ (slope f x y : EReal)) (𝓝[>] x)

/-- The upper left Dini derivative is the `limsup` of the slope as the second point approaches
`x` from the left, taken in `EReal` (Hewitt–Stromberg, (17.2)). -/
noncomputable def upperLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y ↦ (slope f x y : EReal)) (𝓝[<] x)

/-- The lower left Dini derivative is the `liminf` of the slope as the second point approaches
`x` from the left, taken in `EReal` (Hewitt–Stromberg, (17.2)). -/
noncomputable def lowerLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y ↦ (slope f x y : EReal)) (𝓝[<] x)

/-- The upper right Dini derivative is the `limsup` along the right neighborhood filter. -/
@[simp] theorem upperRightDini_apply (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini f x = limsup (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) := by
  rw [upperRightDini]

/-- The lower right Dini derivative is the `liminf` along the right neighborhood filter. -/
@[simp] theorem lowerRightDini_apply (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x = liminf (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) := by
  rw [lowerRightDini]

/-- The upper left Dini derivative is the `limsup` along the left neighborhood filter. -/
@[simp] theorem upperLeftDini_apply (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini f x = limsup (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) := by
  rw [upperLeftDini]

/-- The lower left Dini derivative is the `liminf` along the left neighborhood filter. -/
@[simp] theorem lowerLeftDini_apply (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x = liminf (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) := by
  rw [lowerLeftDini]

/-- A real function has derivative `d` at `x` exactly when all four Dini derivatives equal
 the finite value `d` (Bruckner, Chapter IV, Theorem 1.1). -/
theorem hasDerivAt_iff_dini {f : ℝ → ℝ} {d x : ℝ} :
    HasDerivAt f d x ↔
      upperRightDini f x = (d : EReal) ∧ lowerRightDini f x = (d : EReal) ∧
      upperLeftDini f x = (d : EReal) ∧ lowerLeftDini f x = (d : EReal) := by
  simp only [hasDerivAt_iff_tendsto_slope_left_right, upperRightDini_apply, lowerRightDini_apply,
    upperLeftDini_apply, lowerLeftDini_apply]
  constructor
  · rintro ⟨hleft, hright⟩
    have hleftE : Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) (𝓝 (d : EReal)) :=
      EReal.tendsto_coe.mpr hleft
    have hrightE : Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) (𝓝 (d : EReal)) :=
      EReal.tendsto_coe.mpr hright
    exact ⟨hrightE.limsup_eq, hrightE.liminf_eq, hleftE.limsup_eq, hleftE.liminf_eq⟩
  · rintro ⟨hrightSup, hrightInf, hleftSup, hleftInf⟩
    have hleftE : Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) (𝓝 (d : EReal)) :=
      tendsto_of_liminf_eq_limsup hleftInf hleftSup
    have hrightE : Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) (𝓝 (d : EReal)) :=
      tendsto_of_liminf_eq_limsup hrightInf hrightSup
    exact ⟨EReal.tendsto_coe.mp hleftE, EReal.tendsto_coe.mp hrightE⟩

end TauCeti.Real
