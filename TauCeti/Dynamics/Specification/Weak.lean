/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Weak and strong specification

A shadowing orbit starts the first segment at time zero. Between successive segments it has
a nonnegative gap bounded by a common constant for weak specification, or exactly equal to
that constant for strong specification. An empty family still requires a shadowing point.
Map segments contain the integer times strictly below their length. Flow segments include
both endpoints, so a flow segment of length zero still requires closeness at its start.
-/

public section

open Set Function
open scoped Function

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- Any finite list of orbit segments can be shadowed with bounded nonnegative gaps. -/
def HasWeakSpecification (T : X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
    ∃ (y : X) (start : Fin k → ℕ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 →
        start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
      ∀ i n, n < length i → dist (T^[start i + n] y) (T^[n] (x i)) < ε

/-- Any finite list of orbit segments can be shadowed with a fixed gap at a given scale. -/
def HasStrongSpecification (T : X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
    ∃ (y : X) (start : Fin k → ℕ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 → start j = start i + length i + τ) ∧
      ∀ i n, n < length i → dist (T^[start i + n] y) (T^[n] (x i)) < ε

/-- A uniformly bounded list of real gluing gaps gives weak specification for a flow. -/
def HasFlowWeakSpecification (g : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
      ∃ (y : X) (start : Fin k → ℝ),
        (∀ i, i.val = 0 → start i = 0) ∧
        (∀ i j, j.val = i.val + 1 →
          start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
        ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε

/-- Strong specification for a flow uses the same real gap between each pair of segments. -/
def HasFlowStrongSpecification (g : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
      ∃ (y : X) (start : Fin k → ℝ),
        (∀ i, i.val = 0 → start i = 0) ∧
        (∀ i j, j.val = i.val + 1 → start j = start i + length i + τ) ∧
        ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε

/-- Strong specification implies weak specification with the same gap bound. -/
theorem HasStrongSpecification.hasWeakSpecification {T : X → X}
    (h : HasStrongSpecification T) : HasWeakSpecification T := by
  intro ε hε
  obtain ⟨τ, hτ⟩ := h ε hε
  refine ⟨τ, fun k x length ↦ ?_⟩
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hτ k x length
  exact ⟨y, start, hzero, fun i j hij ↦
    ⟨by rw [hstep i j hij]; exact Nat.le_add_right _ _, (hstep i j hij).le⟩, hclose⟩

/-- Strong flow specification implies weak flow specification with the same real gap bound. -/
theorem HasFlowStrongSpecification.hasFlowWeakSpecification {g : Flow ℝ X}
    (h : HasFlowStrongSpecification g) : HasFlowWeakSpecification g := by
  intro ε hε
  obtain ⟨τ, hτ, hglue⟩ := h ε hε
  refine ⟨τ, hτ, fun k x length hlength ↦ ?_⟩
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue k x length hlength
  exact ⟨y, start, hzero, fun i j hij ↦
    ⟨by rw [hstep i j hij]; exact le_add_of_nonneg_right hτ, (hstep i j hij).le⟩, hclose⟩

/-- The empty family in weak specification forces the space to be nonempty. -/
theorem HasWeakSpecification.nonempty {T : X → X} (h : HasWeakSpecification T) : Nonempty X := by
  obtain ⟨_, hglue⟩ := h 1 one_pos
  obtain ⟨y, _, _, _, _⟩ := hglue 0 Fin.elim0 Fin.elim0
  exact ⟨y⟩

/-- The empty family in weak flow specification forces the space to be nonempty. -/
theorem HasFlowWeakSpecification.nonempty {g : Flow ℝ X}
    (h : HasFlowWeakSpecification g) : Nonempty X := by
  obtain ⟨_, _, hglue⟩ := h 1 one_pos
  obtain ⟨y, _, _, _, _⟩ := hglue 0 Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)
  exact ⟨y⟩

/-- Weak specification gives a positive-time visit from any nonempty open set to any other. -/
theorem HasWeakSpecification.exists_positive_iterate_mem {T : X → X}
    (h : HasWeakSpecification T) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hu : U.Nonempty) (hv : V.Nonempty) :
    ∃ n : ℕ, 0 < n ∧ ∃ y ∈ U, T^[n] y ∈ V := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain ⟨εu, hεu, hballU⟩ := Metric.isOpen_iff.1 hU u hu
  obtain ⟨εv, hεv, hballV⟩ := Metric.isOpen_iff.1 hV v hv
  let x (i : Fin 2) := if i.val = 0 then u else v
  obtain ⟨_, hglue⟩ := h (min εu εv) (lt_min hεu hεv)
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue 2 x (fun _ ↦ 1)
  have h0 : start 0 = 0 := hzero 0 rfl
  have h1 : 0 < start 1 := by
    have hs := (hstep 0 1 rfl).1
    simpa only [h0, zero_add, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hs
  have hu' : dist y u < min εu εv := by
    simpa [h0, x] using hclose 0 0 zero_lt_one
  have hv' : dist (T^[start 1] y) v < min εu εv := by
    simpa [x] using hclose 1 0 zero_lt_one
  exact ⟨start 1, h1, y, hballU (hu'.trans_le (min_le_left _ _)),
    hballV (hv'.trans_le (min_le_right _ _))⟩

/-- Weak flow specification gives a positive-time visit from any nonempty open set to any other. -/
theorem HasFlowWeakSpecification.exists_positive_time_mem {g : Flow ℝ X}
    (h : HasFlowWeakSpecification g) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hu : U.Nonempty) (hv : V.Nonempty) :
    ∃ t : ℝ, 0 < t ∧ ∃ y ∈ U, g t y ∈ V := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain ⟨εu, hεu, hballU⟩ := Metric.isOpen_iff.1 hU u hu
  obtain ⟨εv, hεv, hballV⟩ := Metric.isOpen_iff.1 hV v hv
  let x (i : Fin 2) := if i.val = 0 then u else v
  obtain ⟨_, _, hglue⟩ := h (min εu εv) (lt_min hεu hεv)
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue 2 x (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have h0 : start 0 = 0 := hzero 0 rfl
  have h1 : 0 < start 1 := by
    have hs := (hstep 0 1 rfl).1
    rw [h0, zero_add] at hs
    exact zero_lt_one.trans_le hs
  have hu' : dist y u < min εu εv := by
    simpa [h0, x, g.map_zero_apply] using hclose 0 0 ⟨le_rfl, zero_le_one⟩
  have hv' : dist (g (start 1) y) v < min εu εv := by
    simpa [x, g.map_zero_apply] using hclose 1 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨start 1, h1, y, hballU (hu'.trans_le (min_le_left _ _)),
    hballV (hv'.trans_le (min_le_right _ _))⟩

/-- A uniformly continuous surjective semiconjugacy transfers weak specification. -/
theorem HasWeakSpecification.of_semiconj_surjective {Y : Type*} [PseudoMetricSpace Y]
    {T : X → X} {S : Y → Y} (h : HasWeakSpecification T) {e : X → Y}
    (he : UniformContinuous e) (hs : Surjective e) (hc : Semiconj e T S) :
    HasWeakSpecification S := by
  intro δ hδ
  obtain ⟨ε, hε, hεclose⟩ := Metric.uniformContinuous_iff.1 he δ hδ
  obtain ⟨τ, hglue⟩ := h ε hε
  refine ⟨τ, fun k x length ↦ ?_⟩
  choose x' hx' using fun i ↦ hs (x i)
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue k x' length
  refine ⟨e y, start, hzero, hstep, fun i n hn ↦ ?_⟩
  simpa only [(hc.iterate_right (start i + n)) y, (hc.iterate_right n) (x' i), hx' i]
    using hεclose (hclose i n hn)

/-- A uniformly continuous surjective flow semiconjugacy transfers weak specification. -/
theorem HasFlowWeakSpecification.of_semiconj_surjective {Y : Type*} [PseudoMetricSpace Y]
    {g : Flow ℝ X} {h : Flow ℝ Y} (hg : HasFlowWeakSpecification g) {e : X → Y}
    (he : UniformContinuous e) (hs : Surjective e) (hc : ∀ t, Semiconj e (g t) (h t)) :
    HasFlowWeakSpecification h := by
  intro δ hδ
  obtain ⟨ε, hε, hεclose⟩ := Metric.uniformContinuous_iff.1 he δ hδ
  obtain ⟨τ, hτ, hglue⟩ := hg ε hε
  refine ⟨τ, hτ, fun k x length hlength ↦ ?_⟩
  choose x' hx' using fun i ↦ hs (x i)
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue k x' length hlength
  refine ⟨e y, start, hzero, hstep, fun i t ht ↦ ?_⟩
  simpa only [hc (start i + t) y, hc t (x' i), hx' i] using hεclose (hclose i t ht)

end TauCeti
