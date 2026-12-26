/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Transitive
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.MetricSpace.Basic

import TauCeti.Data.Fin.PartialProd

/-!
# Weak and strong specification

A system has *weak specification* when, at every scale `ε > 0`, there is a gap bound `τ`,
independent of the number, base points and lengths of the segments, such that every finite list
of orbit segments is `ε`-shadowed by a single orbit, the successive segments being separated by
gluing gaps in `[0, τ]`. *Strong specification* asks that every gap be exactly `τ`.
Specification is one of the hypotheses of Bowen's uniqueness criterion for equilibrium states,
and weak specification on a collection of orbit segments is one of the hypotheses of the
non-uniform version by Climenhaga and Thompson.

This file defines both properties for maps and for real flows on pseudometric spaces and proves
their first consequences.

A shadowing orbit starts the first segment at time zero. The definitions record the start time
of each segment; `hasWeakSpecification_iff` and its variants restate them with the gluing gaps,
each start time being the sum of the lengths and gaps of the earlier segments. An empty family
still requires a shadowing point. Map segments contain the integer times strictly below their
length. Flow segments include both endpoints, so a flow segment of length zero still requires
closeness at its start.

## Main definitions

* `TauCeti.HasWeakSpecification T`, `TauCeti.HasStrongSpecification T`: weak and strong
  specification of a map `T`.
* `Flow.HasWeakSpecification g`, `Flow.HasStrongSpecification g`: weak and strong specification
  of a real flow `g`.

## Main results

* `TauCeti.HasStrongSpecification.hasWeakSpecification`,
  `Flow.HasStrongSpecification.hasWeakSpecification`: strong specification implies weak
  specification.
* `TauCeti.HasWeakSpecification.nonempty`, `Flow.HasWeakSpecification.nonempty`: a system with
  weak specification lives on a nonempty space.
* `TauCeti.HasWeakSpecification.exists_shadow_three`: the form of weak specification for three
  orbit segments, with explicit gaps.
* `TauCeti.HasWeakSpecification.isTopologicallyTransitive_fromIter`,
  `Flow.HasWeakSpecification.isTopologicallyTransitive_restrictNonneg`: weak specification
  gives transitivity in forward time, through a visit at a positive time
  (`TauCeti.HasWeakSpecification.exists_pos_iterate_mem`,
  `Flow.HasWeakSpecification.exists_pos_apply_mem`).
* `TauCeti.HasWeakSpecification.of_semiconj_surjective`,
  `Flow.HasWeakSpecification.of_isSemiconjugacy` and their strong versions: weak and strong
  specification pass to factors by uniformly continuous surjective semiconjugacies.

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803. The definitions follow its
  orbit-segment formulation of specification with bounded gluing times.
* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974), the
  uniqueness criterion under expansivity, specification and the Bowen property that Climenhaga
  and Thompson generalize.
-/

public section

open Set Function
open scoped Function

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- A map `T` has *weak specification* when for every `ε > 0` there is a gap bound `τ`,
independent of the list, such that every finite list of orbit segments is `ε`-shadowed by one
orbit with successive gaps in `[0, τ]`. -/
def HasWeakSpecification (T : X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
    ∃ (y : X) (start : Fin k → ℕ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 →
        start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
      ∀ i n, n < length i → dist (T^[start i + n] y) (T^[n] (x i)) < ε

/-- A map `T` has *strong specification* when for every `ε > 0` there is a single gap `τ`,
independent of the list, such that every finite list of orbit segments is `ε`-shadowed by one
orbit with all successive gaps exactly `τ`. -/
def HasStrongSpecification (T : X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
    ∃ (y : X) (start : Fin k → ℕ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 → start j = start i + length i + τ) ∧
      ∀ i n, n < length i → dist (T^[start i + n] y) (T^[n] (x i)) < ε

/-- The definition of weak specification of a map, through the start times of its segments. -/
theorem hasWeakSpecification_def {T : X → X} :
    HasWeakSpecification T ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
        ∃ (y : X) (start : Fin k → ℕ),
          (∀ i, i.val = 0 → start i = 0) ∧
          (∀ i j, j.val = i.val + 1 →
            start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
          ∀ i n, n < length i → dist (T^[start i + n] y) (T^[n] (x i)) < ε :=
  Iff.rfl

/-- The definition of strong specification of a map, through the start times of its segments. -/
theorem hasStrongSpecification_def {T : X → X} :
    HasStrongSpecification T ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
        ∃ (y : X) (start : Fin k → ℕ),
          (∀ i, i.val = 0 → start i = 0) ∧
          (∀ i j, j.val = i.val + 1 → start j = start i + length i + τ) ∧
          ∀ i n, n < length i → dist (T^[start i + n] y) (T^[n] (x i)) < ε :=
  Iff.rfl

/-- Weak specification in terms of gluing gaps: the `i`-th segment starts after the lengths and
gaps of the earlier segments, and every gap is at most `τ`. -/
theorem hasWeakSpecification_iff {T : X → X} :
    HasWeakSpecification T ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
        ∃ (y : X) (gap : Fin k → ℕ), (∀ i, gap i ≤ τ) ∧
          ∀ i n, n < length i →
            dist (T^[(∑ l ∈ Finset.Iio i, (length l + gap l)) + n] y) (T^[n] (x i)) < ε := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun τ ↦ forall₃_congr fun k x length ↦
    ⟨fun ⟨y, start, hzero, hstep, hclose⟩ ↦ ?_, fun ⟨y, gap, hgap, hclose⟩ ↦ ?_⟩
  · let gap (i : Fin k) : ℕ :=
      if h : i.val + 1 < k then start ⟨i.val + 1, h⟩ - (start i + length i) else 0
    have hsum := (Fin.forall_eq_sum_Iio_iff start fun l ↦ length l + gap l).2
      ⟨hzero, fun i j hij ↦ by
        have hj : i.val + 1 < k := hij ▸ j.isLt
        have hindex : (⟨i.val + 1, hj⟩ : Fin k) = j := Fin.ext hij.symm
        have := (hstep i j hij).1
        simp only [gap, hj, ↓reduceDIte, hindex]
        omega⟩
    refine ⟨y, gap, fun i ↦ ?_, fun i n hn ↦ hsum i ▸ hclose i n hn⟩
    by_cases h : i.val + 1 < k
    · have := (hstep i ⟨i.val + 1, h⟩ rfl).2
      simp only [gap, h, ↓reduceDIte]
      omega
    · simp [gap, h]
  · obtain ⟨hzero, hstep⟩ := (Fin.forall_eq_sum_Iio_iff _ fun l ↦ length l + gap l).1
      fun _ ↦ rfl
    refine ⟨y, _, hzero, fun i j hij ↦ ?_, hclose⟩
    have := hgap i
    rw [hstep i j hij]
    omega

/-- Strong specification in terms of gluing gaps: the `i`-th segment starts after the lengths of
the earlier segments and a gap `τ` after each of them. -/
theorem hasStrongSpecification_iff {T : X → X} :
    HasStrongSpecification T ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℕ, ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℕ),
        ∃ y : X, ∀ i n, n < length i →
          dist (T^[(∑ l ∈ Finset.Iio i, (length l + τ)) + n] y) (T^[n] (x i)) < ε := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun τ ↦ forall₃_congr fun k x length ↦
    ⟨fun ⟨y, start, hzero, hstep, hclose⟩ ↦ ?_, fun ⟨y, hclose⟩ ↦ ?_⟩
  · have hsum := (Fin.forall_eq_sum_Iio_iff start fun l ↦ length l + τ).2
      ⟨hzero, fun i j hij ↦ (hstep i j hij).trans (add_assoc _ _ _)⟩
    exact ⟨y, fun i n hn ↦ hsum i ▸ hclose i n hn⟩
  · obtain ⟨hzero, hstep⟩ := (Fin.forall_eq_sum_Iio_iff _ fun l ↦ length l + τ).1 fun _ ↦ rfl
    exact ⟨y, _, hzero, fun i j hij ↦ (hstep i j hij).trans (add_assoc _ _ _).symm, hclose⟩

/-- Strong specification implies weak specification with the same gap bound. -/
theorem HasStrongSpecification.hasWeakSpecification {T : X → X}
    (h : HasStrongSpecification T) : HasWeakSpecification T := by
  intro ε hε
  obtain ⟨τ, hτ⟩ := h ε hε
  refine ⟨τ, fun k x length ↦ ?_⟩
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hτ k x length
  exact ⟨y, start, hzero, fun i j hij ↦
    ⟨by rw [hstep i j hij]; exact Nat.le_add_right _ _, (hstep i j hij).le⟩, hclose⟩

/-- The empty family in weak specification forces the space to be nonempty. -/
theorem HasWeakSpecification.nonempty {T : X → X} (h : HasWeakSpecification T) : Nonempty X := by
  obtain ⟨_, hglue⟩ := h 1 one_pos
  obtain ⟨y, _, _, _, _⟩ := hglue 0 Fin.elim0 Fin.elim0
  exact ⟨y⟩

/-- Weak specification for three segments: an orbit follows `u` for `a` steps, then, after a gap
`g ≤ τ`, `x` for `n` steps and, after a gap `g' ≤ τ`, `v` for `b` steps. -/
theorem HasWeakSpecification.exists_shadow_three {T : X → X} (h : HasWeakSpecification T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℕ, ∀ (u x v : X) (a n b : ℕ), ∃ (z : X) (g g' : ℕ), g ≤ τ ∧ g' ≤ τ ∧
      (∀ i < a, dist (T^[i] z) (T^[i] u) < δ) ∧
      (∀ i < n, dist (T^[i] (T^[a + g] z)) (T^[i] x) < δ) ∧
      ∀ i < b, dist (T^[i] (T^[a + g + n + g'] z)) (T^[i] v) < δ := by
  obtain ⟨τ, hτ⟩ := hasWeakSpecification_iff.1 h δ hδ
  refine ⟨τ, fun u x v a n b ↦ ?_⟩
  obtain ⟨z, gap, hgap, hz⟩ := hτ 3 ![u, x, v] ![a, n, b]
  have h₀ : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h₁ : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h₂ : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
  refine ⟨z, gap 0, gap 1, hgap 0, hgap 1, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [h₀] using hz 0 i hi
  · rw [← iterate_add_apply, add_comm i]
    simpa [h₁] using hz 1 i hi
  · rw [← iterate_add_apply, add_comm i]
    simpa [h₂, add_assoc] using hz 2 i hi

/-- Weak specification gives a positive-time visit from any nonempty open set to any other. -/
theorem HasWeakSpecification.exists_pos_iterate_mem {T : X → X}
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
    have hs : start 0 + 1 ≤ start 1 := (hstep 0 1 rfl).1
    omega
  have hu' : dist y u < min εu εv := by
    simpa [h0, x] using hclose 0 0 zero_lt_one
  have hv' : dist (T^[start 1] y) v < min εu εv := by
    simpa [x] using hclose 1 0 zero_lt_one
  exact ⟨start 1, h1, y, hballU (hu'.trans_le (min_le_left _ _)),
    hballV (hv'.trans_le (min_le_right _ _))⟩

/-- Weak specification of a continuous map gives transitivity in forward time: the `ℕ`-flow of
its iterates is topologically transitive. -/
theorem HasWeakSpecification.isTopologicallyTransitive_fromIter {T : X → X}
    (h : HasWeakSpecification T) (hT : Continuous T) :
    (Flow.fromIter hT).IsTopologicallyTransitive := by
  refine Flow.isTopologicallyTransitive_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  obtain ⟨n, -, y, hy, hn⟩ := h.exists_pos_iterate_mem hU hV hU₀ hV₀
  exact ⟨n, T^[n] y, ⟨y, hy, rfl⟩, hn⟩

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

/-- A uniformly continuous surjective semiconjugacy transfers strong specification. -/
theorem HasStrongSpecification.of_semiconj_surjective {Y : Type*} [PseudoMetricSpace Y]
    {T : X → X} {S : Y → Y} (h : HasStrongSpecification T) {e : X → Y}
    (he : UniformContinuous e) (hs : Surjective e) (hc : Semiconj e T S) :
    HasStrongSpecification S := by
  intro δ hδ
  obtain ⟨ε, hε, hεclose⟩ := Metric.uniformContinuous_iff.1 he δ hδ
  obtain ⟨τ, hglue⟩ := h ε hε
  refine ⟨τ, fun k x length ↦ ?_⟩
  choose x' hx' using fun i ↦ hs (x i)
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue k x' length
  refine ⟨e y, start, hzero, hstep, fun i n hn ↦ ?_⟩
  simpa only [(hc.iterate_right (start i + n)) y, (hc.iterate_right n) (x' i), hx' i]
    using hεclose (hclose i n hn)

end TauCeti

namespace Flow

variable {X : Type*} [PseudoMetricSpace X]

/-- A real flow `g` has *weak specification* when for every `ε > 0` there is a gap bound
`τ ≥ 0`, independent of the list, such that every finite list of flow orbit segments of
nonnegative lengths, endpoints included, is `ε`-shadowed by one orbit with successive real gaps
in `[0, τ]`. -/
def HasWeakSpecification (g : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
      ∃ (y : X) (start : Fin k → ℝ),
        (∀ i, i.val = 0 → start i = 0) ∧
        (∀ i j, j.val = i.val + 1 →
          start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
        ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε

/-- A real flow `g` has *strong specification* when for every `ε > 0` there is a single gap
`τ ≥ 0`, independent of the list, such that every finite list of flow orbit segments of
nonnegative lengths, endpoints included, is `ε`-shadowed by one orbit with all successive gaps
exactly `τ`. -/
def HasStrongSpecification (g : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
      ∃ (y : X) (start : Fin k → ℝ),
        (∀ i, i.val = 0 → start i = 0) ∧
        (∀ i j, j.val = i.val + 1 → start j = start i + length i + τ) ∧
        ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε

/-- The definition of weak specification of a flow, through the start times of its segments. -/
theorem hasWeakSpecification_def {g : Flow ℝ X} :
    g.HasWeakSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
        ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
          ∃ (y : X) (start : Fin k → ℝ),
            (∀ i, i.val = 0 → start i = 0) ∧
            (∀ i j, j.val = i.val + 1 →
              start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
            ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε :=
  Iff.rfl

/-- The definition of strong specification of a flow, through the start times of its segments. -/
theorem hasStrongSpecification_def {g : Flow ℝ X} :
    g.HasStrongSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
        ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
          ∃ (y : X) (start : Fin k → ℝ),
            (∀ i, i.val = 0 → start i = 0) ∧
            (∀ i j, j.val = i.val + 1 → start j = start i + length i + τ) ∧
            ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε :=
  Iff.rfl

/-- Weak flow specification in terms of gluing gaps: the `i`-th segment starts after the lengths
and gaps of the earlier segments, and every gap lies in `[0, τ]`. -/
theorem hasWeakSpecification_iff {g : Flow ℝ X} :
    g.HasWeakSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
        ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
          ∃ (y : X) (gap : Fin k → ℝ), (∀ i, gap i ∈ Icc 0 τ) ∧
            ∀ i t, t ∈ Icc 0 (length i) →
              dist (g ((∑ l ∈ Finset.Iio i, (length l + gap l)) + t) y) (g t (x i)) < ε := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun τ ↦ and_congr_right fun hτ ↦
    forall₄_congr fun k x length _ ↦
      ⟨fun ⟨y, start, hzero, hstep, hclose⟩ ↦ ?_, fun ⟨y, gap, hgap, hclose⟩ ↦ ?_⟩
  · let gap (i : Fin k) : ℝ :=
      if h : i.val + 1 < k then start ⟨i.val + 1, h⟩ - start i - length i else 0
    have hsum := (Fin.forall_eq_sum_Iio_iff start fun l ↦ length l + gap l).2
      ⟨hzero, fun i j hij ↦ by
        have hj : i.val + 1 < k := hij ▸ j.isLt
        have hindex : (⟨i.val + 1, hj⟩ : Fin k) = j := Fin.ext hij.symm
        simp only [gap, hj, ↓reduceDIte, hindex]
        ring⟩
    refine ⟨y, gap, fun i ↦ ?_, fun i t ht ↦ hsum i ▸ hclose i t ht⟩
    by_cases h : i.val + 1 < k
    · have := hstep i ⟨i.val + 1, h⟩ rfl
      simp only [gap, h, ↓reduceDIte, mem_Icc]
      constructor <;> linarith
    · simp [gap, h, hτ]
  · obtain ⟨hzero, hstep⟩ := (Fin.forall_eq_sum_Iio_iff _ fun l ↦ length l + gap l).1
      fun _ ↦ rfl
    refine ⟨y, _, hzero, fun i j hij ↦ ?_, hclose⟩
    have := hgap i
    rw [hstep i j hij]
    constructor <;> linarith [this.1, this.2]

/-- Strong flow specification in terms of gluing gaps: the `i`-th segment starts after the
lengths of the earlier segments and a gap `τ` after each of them. -/
theorem hasStrongSpecification_iff {g : Flow ℝ X} :
    g.HasStrongSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧
        ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, 0 ≤ length i) →
          ∃ y : X, ∀ i t, t ∈ Icc 0 (length i) →
            dist (g ((∑ l ∈ Finset.Iio i, (length l + τ)) + t) y) (g t (x i)) < ε := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun τ ↦ and_congr_right fun _ ↦
    forall₄_congr fun k x length _ ↦
      ⟨fun ⟨y, start, hzero, hstep, hclose⟩ ↦ ?_, fun ⟨y, hclose⟩ ↦ ?_⟩
  · have hsum := (Fin.forall_eq_sum_Iio_iff start fun l ↦ length l + τ).2
      ⟨hzero, fun i j hij ↦ (hstep i j hij).trans (add_assoc _ _ _)⟩
    exact ⟨y, fun i t ht ↦ hsum i ▸ hclose i t ht⟩
  · obtain ⟨hzero, hstep⟩ := (Fin.forall_eq_sum_Iio_iff _ fun l ↦ length l + τ).1 fun _ ↦ rfl
    exact ⟨y, _, hzero, fun i j hij ↦ (hstep i j hij).trans (add_assoc _ _ _).symm, hclose⟩

/-- Strong flow specification implies weak flow specification with the same real gap bound. -/
theorem HasStrongSpecification.hasWeakSpecification {g : Flow ℝ X}
    (h : g.HasStrongSpecification) : g.HasWeakSpecification := by
  intro ε hε
  obtain ⟨τ, hτ, hglue⟩ := h ε hε
  refine ⟨τ, hτ, fun k x length hlength ↦ ?_⟩
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue k x length hlength
  exact ⟨y, start, hzero, fun i j hij ↦
    ⟨by rw [hstep i j hij]; exact le_add_of_nonneg_right hτ, (hstep i j hij).le⟩, hclose⟩

/-- The empty family in weak flow specification forces the space to be nonempty. -/
theorem HasWeakSpecification.nonempty {g : Flow ℝ X}
    (h : g.HasWeakSpecification) : Nonempty X := by
  obtain ⟨_, _, hglue⟩ := h 1 one_pos
  obtain ⟨y, _, _, _, _⟩ := hglue 0 Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)
  exact ⟨y⟩

/-- Weak flow specification gives a positive-time visit from any nonempty open set to any other. -/
theorem HasWeakSpecification.exists_pos_apply_mem {g : Flow ℝ X}
    (h : g.HasWeakSpecification) {U V : Set X}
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
    have hs : start 0 + 1 ≤ start 1 := (hstep 0 1 rfl).1
    linarith
  have hu' : dist y u < min εu εv := by
    simpa [h0, x, g.map_zero_apply] using hclose 0 0 ⟨le_rfl, zero_le_one⟩
  have hv' : dist (g (start 1) y) v < min εu εv := by
    simpa [x, g.map_zero_apply] using hclose 1 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨start 1, h1, y, hballU (hu'.trans_le (min_le_left _ _)),
    hballV (hv'.trans_le (min_le_right _ _))⟩

/-- Weak flow specification gives transitivity in forward time: the restriction of the flow to
nonnegative times is topologically transitive. -/
theorem HasWeakSpecification.isTopologicallyTransitive_restrictNonneg {g : Flow ℝ X}
    (h : g.HasWeakSpecification) : g.restrictNonneg.IsTopologicallyTransitive := by
  refine isTopologicallyTransitive_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  obtain ⟨t, ht, y, hy, hty⟩ := h.exists_pos_apply_mem hU hV hU₀ hV₀
  exact ⟨⟨t, ht.le⟩, g t y, ⟨y, hy, rfl⟩, hty⟩

/-- A uniformly continuous flow semiconjugacy transfers weak specification to the factor. -/
theorem HasWeakSpecification.of_isSemiconjugacy {Y : Type*} [PseudoMetricSpace Y]
    {g : Flow ℝ X} {h : Flow ℝ Y} (hg : g.HasWeakSpecification) {e : X → Y}
    (he : UniformContinuous e) (hc : IsSemiconjugacy e g h) : h.HasWeakSpecification := by
  intro δ hδ
  obtain ⟨ε, hε, hεclose⟩ := Metric.uniformContinuous_iff.1 he δ hδ
  obtain ⟨τ, hτ, hglue⟩ := hg ε hε
  refine ⟨τ, hτ, fun k x length hlength ↦ ?_⟩
  choose x' hx' using fun i ↦ hc.surj (x i)
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue k x' length hlength
  refine ⟨e y, start, hzero, hstep, fun i t ht ↦ ?_⟩
  simpa only [hc.semiconj (start i + t) y, hc.semiconj t (x' i), hx' i]
    using hεclose (hclose i t ht)

/-- A uniformly continuous flow semiconjugacy transfers strong specification to the factor. -/
theorem HasStrongSpecification.of_isSemiconjugacy {Y : Type*} [PseudoMetricSpace Y]
    {g : Flow ℝ X} {h : Flow ℝ Y} (hg : g.HasStrongSpecification) {e : X → Y}
    (he : UniformContinuous e) (hc : IsSemiconjugacy e g h) : h.HasStrongSpecification := by
  intro δ hδ
  obtain ⟨ε, hε, hεclose⟩ := Metric.uniformContinuous_iff.1 he δ hδ
  obtain ⟨τ, hτ, hglue⟩ := hg ε hε
  refine ⟨τ, hτ, fun k x length hlength ↦ ?_⟩
  choose x' hx' using fun i ↦ hc.surj (x i)
  obtain ⟨y, start, hzero, hstep, hclose⟩ := hglue k x' length hlength
  refine ⟨e y, start, hzero, hstep, fun i t ht ↦ ?_⟩
  simpa only [hc.semiconj (start i + t) y, hc.semiconj t (x' i), hx' i]
    using hεclose (hclose i t ht)

end Flow
