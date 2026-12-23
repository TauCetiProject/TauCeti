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
aperture `α` with vertex `x` is `Γ_α(x) = {(y, t) | dist y x < α * t}`
(`TauCeti.Carleson.nontangentialCone`); the cone `Γ(x) = {(y, t) | dist y x < t}` of aperture one is
`nontangentialCone 1 x`. For `0 ≤ α` all points of `Γ_α(x)` have height `t > 0`. For every `α`,
`(y, t) ∈ Γ_α(x)` exactly when `x ∈ B(y, α * t)`. Nontangential maximal functions are suprema, and
Lusin area functionals are integrals, over these cones.

The cone `TauCeti.nontangentialCone α h x` of aperture `α` and height `h` is a set of complex
numbers. For `X = ℝ`, `0 ≤ α` and `h = ∞`, it consists of the `z` with
`(Re z, Im z) ∈ TauCeti.Carleson.nontangentialCone α x`. Inside the namespace `TauCeti.Carleson` the
short name `nontangentialCone` means the cone of this file; write `_root_.TauCeti.nontangentialCone`
there for the complex one.

## Main definitions

* `TauCeti.Carleson.nontangentialCone`: the cone `Γ_α(x)`, as a subset of `X × ℝ`.

## Main results

* `TauCeti.Carleson.mem_nontangentialCone_iff_mem_ball`: `(y, t) ∈ Γ_α(x)` if and only if
  `x ∈ B(y, α * t)`.
* `TauCeti.Carleson.nontangentialCone_mono`: for `0 ≤ α ≤ β`, `Γ_α(x) ⊆ Γ_β(x)`.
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

/-- The **nontangential cone** of aperture `α` with vertex `x`:
`Γ_α(x) = {(y, t) | dist y x < α * t}`, a subset of `X × ℝ`. The cone
`Γ(x) = {(y, t) | dist y x < t}` of aperture one is `nontangentialCone 1 x`. -/
def nontangentialCone (α : ℝ) (x : X) : Set (X × ℝ) :=
  {p | dist p.1 x < α * p.2}

/-- The nontangential cone `Γ_α(x)` is the set of all `(y, t)` in `X × ℝ` with
`dist y x < α * t`. -/
theorem nontangentialCone_def (α : ℝ) (x : X) :
    nontangentialCone α x = {p | dist p.1 x < α * p.2} := (rfl)

/-- A point `(y, t)` lies in the nontangential cone `Γ_α(x)` if and only if `dist y x < α * t`. -/
@[simp]
theorem mem_nontangentialCone {α : ℝ} {x : X} {p : X × ℝ} :
    p ∈ nontangentialCone α x ↔ dist p.1 x < α * p.2 := Iff.rfl

end Dist

variable {X : Type*} [PseudoMetricSpace X]

/-- The nontangential cone of aperture `0` is empty. -/
@[simp]
theorem nontangentialCone_zero (x : X) : nontangentialCone 0 x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  rw [mem_nontangentialCone, zero_mul] at hp
  exact absurd hp (not_lt.2 dist_nonneg)

/-- Every point `(y, t)` of a nontangential cone of aperture `α ≥ 0` has positive height `t`. -/
theorem snd_pos_of_mem_nontangentialCone {α : ℝ} {x : X} {p : X × ℝ} (hα : 0 ≤ α)
    (hp : p ∈ nontangentialCone α x) : 0 < p.2 :=
  pos_of_mul_pos_right (dist_nonneg.trans_lt (mem_nontangentialCone.1 hp)) hα

/-- A point `(y, t)` lies in the nontangential cone `Γ_α(x)` if and only if `x` lies in the open
ball `B(y, α * t)`. -/
theorem mem_nontangentialCone_iff_mem_ball {α : ℝ} {x : X} {p : X × ℝ} :
    p ∈ nontangentialCone α x ↔ x ∈ ball p.1 (α * p.2) := by
  rw [mem_nontangentialCone, mem_ball']

/-- Nontangential cones grow with the aperture: `Γ_α(x) ⊆ Γ_β(x)` for `0 ≤ α ≤ β`. -/
@[gcongr]
theorem nontangentialCone_mono {α β : ℝ} {x : X} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    nontangentialCone α x ⊆ nontangentialCone β x := fun _ hp =>
  mem_nontangentialCone.2 <| (mem_nontangentialCone.1 hp).trans_le <|
    mul_le_mul_of_nonneg_right hαβ (snd_pos_of_mem_nontangentialCone hα hp).le

/-- Nontangential cones are open in `X × ℝ`. -/
@[simp]
theorem isOpen_nontangentialCone (α : ℝ) (x : X) : IsOpen (nontangentialCone α x) := by
  rw [nontangentialCone_def]
  exact isOpen_lt (continuous_fst.dist continuous_const) (continuous_const.mul continuous_snd)

/-- Nontangential cones are measurable in `X × ℝ` when the open sets of `X` are measurable. -/
@[simp, measurability]
theorem measurableSet_nontangentialCone [MeasurableSpace X] [OpensMeasurableSpace X] (α : ℝ)
    (x : X) : MeasurableSet (nontangentialCone α x) :=
  (isOpen_nontangentialCone α x).measurableSet

end TauCeti.Carleson
