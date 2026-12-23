/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Nontangential cones

Let `X` be a pseudometric space. As in `TauCeti.MeasureTheory.Measure.Carleson.Basic`, we use
`X × ℝ` as the ambient space for the upper half-space `X × (0, ∞)`. The **nontangential cone** of
aperture `1` with vertex `x` is `Γ(x) = {(y, t) | dist y x < t}`
(`TauCeti.Carleson.nontangentialCone`). All its points have height `t > 0`, and `(y, t) ∈ Γ(x)`
exactly when `x ∈ B(y, t)`. Nontangential maximal functions are suprema, and Lusin area functionals
are integrals, over these cones.

The cone `TauCeti.nontangentialCone α h x` of aperture `α` and height `h` is a set of complex
numbers. For `X = ℝ`, `α = 1` and `h = ∞`, it consists of the `z` with
`(Re z, Im z) ∈ TauCeti.Carleson.nontangentialCone x`.

## Main definitions

* `TauCeti.Carleson.nontangentialCone`: the cone `Γ(x)`, as a subset of `X × ℝ`.

## Main results

* `TauCeti.Carleson.mem_nontangentialCone_iff_mem_ball`: `(y, t) ∈ Γ(x)` if and only if
  `x ∈ B(y, t)`.
* `TauCeti.Carleson.isOpen_nontangentialCone`, `TauCeti.Carleson.measurableSet_nontangentialCone`:
  nontangential cones are open and measurable.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open Metric

namespace TauCeti.Carleson

section Dist

variable {X : Type*} [Dist X]

/-- The **nontangential cone** of aperture `1` with vertex `x`: `Γ(x) = {(y, t) | dist y x < t}`,
a subset of `X × ℝ`. -/
def nontangentialCone (x : X) : Set (X × ℝ) :=
  {p | dist p.1 x < p.2}

/-- The nontangential cone `Γ(x)` is the set of all `(y, t)` in `X × ℝ` with `dist y x < t`. -/
theorem nontangentialCone_def (x : X) : nontangentialCone x = {p | dist p.1 x < p.2} := (rfl)

/-- A point `(y, t)` lies in the nontangential cone `Γ(x)` if and only if `dist y x < t`. -/
@[simp]
theorem mem_nontangentialCone {x : X} {p : X × ℝ} :
    p ∈ nontangentialCone x ↔ dist p.1 x < p.2 := Iff.rfl

end Dist

variable {X : Type*} [PseudoMetricSpace X]

/-- Every point `(y, t)` of a nontangential cone has positive height `t`. -/
theorem snd_pos_of_mem_nontangentialCone {x : X} {p : X × ℝ} (hp : p ∈ nontangentialCone x) :
    0 < p.2 :=
  dist_nonneg.trans_lt (mem_nontangentialCone.1 hp)

/-- A point `(y, t)` lies in the nontangential cone `Γ(x)` if and only if `x` lies in the open
ball `B(y, t)`. -/
theorem mem_nontangentialCone_iff_mem_ball {x : X} {p : X × ℝ} :
    p ∈ nontangentialCone x ↔ x ∈ ball p.1 p.2 := by
  rw [mem_nontangentialCone, mem_ball']

/-- Nontangential cones are open in `X × ℝ`. -/
@[simp]
theorem isOpen_nontangentialCone (x : X) : IsOpen (nontangentialCone x) := by
  rw [nontangentialCone_def]
  exact isOpen_lt (continuous_fst.dist continuous_const) continuous_snd

/-- Nontangential cones are measurable in `X × ℝ` when the open sets of `X` are measurable. -/
@[simp, measurability]
theorem measurableSet_nontangentialCone [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) :
    MeasurableSet (nontangentialCone x) :=
  (isOpen_nontangentialCone x).measurableSet

end TauCeti.Carleson
