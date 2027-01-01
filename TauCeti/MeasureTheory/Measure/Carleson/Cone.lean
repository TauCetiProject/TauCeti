/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Nontangential cones

Let `X` be a pseudometric space. As in `TauCeti.MeasureTheory.Measure.Carleson.Basic`, we use
`X × ℝ` as the ambient space for the upper half-space `X × (0, ∞)`. The **nontangential cone** of
aperture `α` with vertex `x` is `Γ_α(x) = {(y, t) | dist y x < α * t}`
(`TauCeti.Carleson.coneAt`); the cone `Γ(x) = {(y, t) | dist y x < t}` of aperture one is
`coneAt 1 x`. For `0 ≤ α` all points of `Γ_α(x)` have height `t > 0`. For every `α`,
`(y, t) ∈ Γ_α(x)` exactly when `x ∈ B(y, α * t)`. Nontangential maximal functions are suprema, and
Lusin area functionals are integrals, over these cones. For every aperture, the supremum of a
function with values in a complete linear order over the cone is lower semicontinuous in the vertex.

This is the cone of aperture `α` over a point of a pseudometric space, distinct from the cone
`TauCeti.nontangentialCone` in the complex upper half-plane.

## Main definitions

* `TauCeti.Carleson.coneAt`: the cone `Γ_α(x)`, as a subset of `X × ℝ`.

## Main results

* `TauCeti.Carleson.mem_coneAt_iff_mem_ball`: `(y, t) ∈ Γ_α(x)` if and only if
  `x ∈ B(y, α * t)`.
* `TauCeti.Carleson.coneAt_mono`: for `0 ≤ α ≤ β`, `Γ_α(x) ⊆ Γ_β(x)`.
* `TauCeti.Carleson.isOpen_coneAt`, `TauCeti.Carleson.measurableSet_coneAt`: nontangential cones
  are open and measurable.
* `TauCeti.Carleson.measurableSet_setOf_snd_mem_coneAt`: if the distance is measurable on `X × X`,
  the cone relation `{(x, p) | p ∈ Γ_α(x)}` is measurable in `X × (X × ℝ)`.
* `TauCeti.Carleson.lowerSemicontinuous_biSup_coneAt`: for every aperture `α` and every `f` with
  values in a complete linear order, `x ↦ ⨆ p ∈ Γ_α(x), f p` is lower semicontinuous.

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
`Γ(x) = {(y, t) | dist y x < t}` of aperture one is `coneAt 1 x`. -/
def coneAt (α : ℝ) (x : X) : Set (X × ℝ) :=
  {p | dist p.1 x < α * p.2}

/-- The nontangential cone `Γ_α(x)` is the set of all `(y, t)` in `X × ℝ` with
`dist y x < α * t`. -/
theorem coneAt_def (α : ℝ) (x : X) : coneAt α x = {p | dist p.1 x < α * p.2} := (rfl)

/-- A point `(y, t)` lies in the nontangential cone `Γ_α(x)` if and only if `dist y x < α * t`. -/
@[simp]
theorem mem_coneAt {α : ℝ} {x : X} {p : X × ℝ} :
    p ∈ coneAt α x ↔ dist p.1 x < α * p.2 := Iff.rfl

end Dist

variable {X : Type*} [PseudoMetricSpace X]

/-- The nontangential cone of aperture `0` is empty. -/
@[simp]
theorem coneAt_zero (x : X) : coneAt 0 x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  rw [mem_coneAt, zero_mul] at hp
  exact absurd hp (not_lt.2 dist_nonneg)

/-- Every point `(y, t)` of a nontangential cone of aperture `α ≥ 0` has positive height `t`. -/
theorem snd_pos_of_mem_coneAt {α : ℝ} {x : X} {p : X × ℝ} (hα : 0 ≤ α)
    (hp : p ∈ coneAt α x) : 0 < p.2 :=
  pos_of_mul_pos_right (dist_nonneg.trans_lt (mem_coneAt.1 hp)) hα

/-- A point `(y, t)` lies in the nontangential cone `Γ_α(x)` if and only if `x` lies in the open
ball `B(y, α * t)`. -/
theorem mem_coneAt_iff_mem_ball {α : ℝ} {x : X} {p : X × ℝ} :
    p ∈ coneAt α x ↔ x ∈ ball p.1 (α * p.2) := by
  rw [mem_coneAt, mem_ball']

/-- Nontangential cones grow with the aperture: `Γ_α(x) ⊆ Γ_β(x)` for `0 ≤ α ≤ β`. -/
@[gcongr]
theorem coneAt_mono {α β : ℝ} {x : X} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    coneAt α x ⊆ coneAt β x := fun _ hp =>
  mem_coneAt.2 <| (mem_coneAt.1 hp).trans_le <|
    mul_le_mul_of_nonneg_right hαβ (snd_pos_of_mem_coneAt hα hp).le

/-- Nontangential cones are open in `X × ℝ`. -/
@[simp]
theorem isOpen_coneAt (α : ℝ) (x : X) : IsOpen (coneAt α x) := by
  rw [coneAt_def]
  exact isOpen_lt (continuous_fst.dist continuous_const) (continuous_const.mul continuous_snd)

/-- Nontangential cones are measurable in `X × ℝ` when the open sets of `X` are measurable. -/
@[simp, measurability]
theorem measurableSet_coneAt [MeasurableSpace X] [OpensMeasurableSpace X] (α : ℝ)
    (x : X) : MeasurableSet (coneAt α x) :=
  (isOpen_coneAt α x).measurableSet

/-- If the distance is a measurable function on `X × X`, then the cone relation
`{(x, p) | p ∈ Γ_α(x)}` is a measurable subset of `X × (X × ℝ)`. -/
theorem measurableSet_setOf_snd_mem_coneAt [MeasurableSpace X]
   (hd : Measurable fun q : X × X => dist q.1 q.2) (α : ℝ) :
    MeasurableSet {q : X × (X × ℝ) | q.2 ∈ coneAt α q.1} := by
  simp only [mem_coneAt]
  exact measurableSet_lt (hd.comp (measurable_snd.fst.prodMk measurable_fst))
    (measurable_snd.snd.const_mul α)

variable {β : Type*} [CompleteLinearOrder β] in
/-- For every aperture `α` and every `f : X × ℝ → β` with values in a complete linear order,
`x ↦ ⨆ p ∈ Γ_α(x), f p` is lower semicontinuous: the set where it exceeds `s` is the union of
the balls `B(p.1, α * p.2)` over the points `p` with `s < f p`. For `f p = ‖F p‖ₑ` this is the
nontangential maximal function of `F`. -/
theorem lowerSemicontinuous_biSup_coneAt (α : ℝ) (f : X × ℝ → β) :
    LowerSemicontinuous fun x => ⨆ p ∈ coneAt α x, f p := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro s
  have hEq : (fun x => ⨆ p ∈ coneAt α x, f p) ⁻¹' Set.Ioi s =
      ⋃ (p : X × ℝ) (_ : s < f p), ball p.1 (α * p.2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_iSup_iff, Set.mem_iUnion, exists_prop,
      mem_coneAt_iff_mem_ball, and_comm]
  rw [hEq]
  exact isOpen_iUnion fun p => isOpen_iUnion fun _ => isOpen_ball

end TauCeti.Carleson
