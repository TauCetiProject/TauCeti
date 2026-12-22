/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Specification.Basic

/-!
# Weak specification of a flow from long segments

Weak specification of a real flow asks, at every scale `ε > 0`, for a gap bound `τ` such that
every finite list of orbit segments is `ε`-shadowed by one orbit with gaps in `[0, τ]`. This file
shows that it suffices to shadow the segments of length at least a fixed `T₀ ≥ 0`, at the cost of
the gap bound `τ + T₀`: a segment `(x, t)` with `t < T₀` is the initial part of `(x, T₀)`, a point
shadowing the longer segment shadows the shorter one, and the unused time `T₀ - t` joins the
following gap. For example, with `T₀ = 1` and `τ = 3`, the segments `(x₁, 0.2)`, `(x₂, 5)` are
shadowed by shadowing `(x₁, 1)`, `(x₂, 5)` with a gap `s ≤ 3`, which leaves the gap
`0.8 + s ≤ 4` after the first given segment.

## Main definitions

* `Flow.HasWeakSpecificationAt g ε τ T₀`: every finite list of orbit segments of lengths at
  least `T₀` is `ε`-shadowed by one orbit with gaps in `[0, τ]`.

## Main results

* `Flow.HasWeakSpecificationAt.shorten`: shadowing the segments of length at least `T₀` with
  gap bound `τ` gives, for `T₁ ≤ T₀`, the shadowing of the segments of length at least `T₁` with
  gap bound `τ + (T₀ - T₁)`.
* `Flow.HasWeakSpecificationAt.zero`: shadowing the segments of length at least `T₀ ≥ 0` with gap
  bound `τ` gives the shadowing of all segments with gap bound `τ + T₀`.
* `Flow.hasWeakSpecification_iff_hasWeakSpecificationAt`: a flow has weak specification if and
  only if, at every scale, the segments of length at least a fixed `T₀` can be shadowed with a
  bounded gap.
-/

public section

open Set

namespace Flow

variable {X : Type*} [PseudoMetricSpace X]

/-- `g.HasWeakSpecificationAt ε τ T₀`: every finite list of flow orbit segments of lengths at
least `T₀`, endpoints included, is `ε`-shadowed by one orbit with successive real gaps in
`[0, τ]`. -/
def HasWeakSpecificationAt (g : Flow ℝ X) (ε τ T₀ : ℝ) : Prop :=
  ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, T₀ ≤ length i) →
    ∃ (y : X) (start : Fin k → ℝ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 →
        start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
      ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε

/-- The definition of `Flow.HasWeakSpecificationAt`. -/
theorem hasWeakSpecificationAt_def {g : Flow ℝ X} {ε τ T₀ : ℝ} :
    g.HasWeakSpecificationAt ε τ T₀ ↔
      ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, T₀ ≤ length i) →
        ∃ (y : X) (start : Fin k → ℝ),
          (∀ i, i.val = 0 → start i = 0) ∧
          (∀ i j, j.val = i.val + 1 →
            start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
          ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε :=
  Iff.rfl

/-- `HasWeakSpecificationAt` is monotone in the scale, in the gap bound and in the minimal
length of the segments. -/
theorem HasWeakSpecificationAt.mono {g : Flow ℝ X} {ε τ T₀ ε' τ' T₀' : ℝ}
    (h : g.HasWeakSpecificationAt ε τ T₀) (hε : ε ≤ ε') (hτ : τ ≤ τ') (hT : T₀ ≤ T₀') :
    g.HasWeakSpecificationAt ε' τ' T₀' := by
  intro k x length hlength
  obtain ⟨y, start, hzero, hstep, hclose⟩ := h k x length fun i ↦ hT.trans (hlength i)
  refine ⟨y, start, hzero, fun i j hij ↦ ?_, fun i t ht ↦ (hclose i t ht).trans_le hε⟩
  obtain ⟨h₁, h₂⟩ := hstep i j hij
  exact ⟨h₁, h₂.trans (by linarith)⟩

/-- **Shorter segments from longer ones.** If every finite list of orbit segments of lengths at
least `T₀` is `ε`-shadowed with gaps in `[0, τ]`, then for `T₁ ≤ T₀` so is every finite list of
segments of lengths at least `T₁`, with gaps in `[0, τ + (T₀ - T₁)]`. -/
theorem HasWeakSpecificationAt.shorten {g : Flow ℝ X} {ε τ T₀ T₁ : ℝ}
    (h : g.HasWeakSpecificationAt ε τ T₀) (hT : T₁ ≤ T₀) :
    g.HasWeakSpecificationAt ε (τ + (T₀ - T₁)) T₁ := by
  intro k x length hlength
  obtain ⟨y, start, hzero, hstep, hclose⟩ :=
    h k x (fun i ↦ max (length i) T₀) fun i ↦ le_max_right _ _
  refine ⟨y, start, hzero, fun i j hij ↦ ?_,
    fun i t ht ↦ hclose i t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩⟩
  obtain ⟨h₁, h₂⟩ := hstep i j hij
  have hmax : max (length i) T₀ ≤ length i + (T₀ - T₁) :=
    max_le (by linarith) (by linarith [hlength i])
  constructor <;> linarith [le_max_left (length i) T₀]

/-- **Short segments from long ones.** If every finite list of orbit segments of lengths at
least `T₀ ≥ 0` is `ε`-shadowed with gaps in `[0, τ]`, then so is every finite list of segments of
nonnegative lengths, with gaps in `[0, τ + T₀]`. -/
theorem HasWeakSpecificationAt.zero {g : Flow ℝ X} {ε τ T₀ : ℝ}
    (h : g.HasWeakSpecificationAt ε τ T₀) (hT₀ : 0 ≤ T₀) :
    g.HasWeakSpecificationAt ε (τ + T₀) 0 := by
  simpa using h.shorten hT₀

/-- Weak specification of a flow, phrased through `Flow.HasWeakSpecificationAt` with minimal
segment length `0`. -/
theorem hasWeakSpecification_iff_forall_hasWeakSpecificationAt_zero {g : Flow ℝ X} :
    g.HasWeakSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ 0 :=
  -- The inner clause of `hasWeakSpecification_def` is the body of `HasWeakSpecificationAt`
  -- with `T₀ = 0`, so both sides unfold to the same proposition.
  hasWeakSpecification_def

/-- **Weak specification from long segments.** A real flow has weak specification as soon as,
for a fixed `T₀` and at every scale `ε > 0`, the finite lists of orbit segments of lengths at
least `T₀` are `ε`-shadowed with a bounded gap. -/
theorem hasWeakSpecification_of_hasWeakSpecificationAt {g : Flow ℝ X} {T₀ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ T₀) :
    g.HasWeakSpecification := by
  refine hasWeakSpecification_iff_forall_hasWeakSpecificationAt_zero.2 fun ε hε ↦ ?_
  obtain ⟨τ, hτ, hτε⟩ := h ε hε
  exact ⟨τ + (max T₀ 0 - 0), by linarith [le_max_right T₀ 0],
    (hτε.mono le_rfl le_rfl (le_max_left T₀ 0)).shorten (le_max_right T₀ 0)⟩

/-- Weak specification of a flow is equivalent to shadowing, at every scale with a bounded gap,
the segments of lengths at least any fixed `T₀`. -/
theorem hasWeakSpecification_iff_hasWeakSpecificationAt {g : Flow ℝ X} (T₀ : ℝ) :
    g.HasWeakSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ T₀ := by
  refine ⟨fun h ε hε ↦ ?_, hasWeakSpecification_of_hasWeakSpecificationAt⟩
  obtain ⟨τ, hτ, hτε⟩ := hasWeakSpecification_iff_forall_hasWeakSpecificationAt_zero.1 h ε hε
  exact ⟨τ + (0 - min T₀ 0), by linarith [min_le_right T₀ 0],
    (hτε.shorten (min_le_right T₀ 0)).mono le_rfl le_rfl (min_le_left T₀ 0)⟩

end Flow
