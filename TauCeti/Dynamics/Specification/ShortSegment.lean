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

* `Flow.hasWeakSpecification_iff_hasWeakSpecificationAt`: weak specification is
  `HasWeakSpecificationAt` with `T₀ = 0` at every scale, for some gap bound.
* `Flow.HasWeakSpecificationAt.zero`: shadowing the segments of length at least `T₀` with gap
  bound `τ` gives the shadowing of all segments with gap bound `τ + T₀`.
* `Flow.hasWeakSpecification_of_hasWeakSpecificationAt`: a flow has weak specification as soon
  as, at every scale, the segments of length at least a fixed `T₀ ≥ 0` can be shadowed with a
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

/-- Weak specification of a flow is `HasWeakSpecificationAt` for segments of every nonnegative
length, at every scale and for some nonnegative gap bound. -/
theorem hasWeakSpecification_iff_hasWeakSpecificationAt {g : Flow ℝ X} :
    g.HasWeakSpecification ↔ ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ 0 := by
  rw [hasWeakSpecification_def]
  rfl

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

/-- **Short segments from long ones.** If every finite list of orbit segments of lengths at
least `T₀ ≥ 0` is `ε`-shadowed with gaps in `[0, τ]`, then so is every finite list of segments of
nonnegative lengths, with gaps in `[0, τ + T₀]`: each segment shorter than `T₀` is extended to
length `T₀`, and the unused time joins the following gap. -/
theorem HasWeakSpecificationAt.zero {g : Flow ℝ X} {ε τ T₀ : ℝ}
    (h : g.HasWeakSpecificationAt ε τ T₀) (hT₀ : 0 ≤ T₀) :
    g.HasWeakSpecificationAt ε (τ + T₀) 0 := by
  intro k x length hlength
  obtain ⟨y, start, hzero, hstep, hclose⟩ :=
    h k x (fun i ↦ max (length i) T₀) fun i ↦ le_max_right _ _
  refine ⟨y, start, hzero, fun i j hij ↦ ?_,
    fun i t ht ↦ hclose i t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩⟩
  obtain ⟨h₁, h₂⟩ := hstep i j hij
  have hmax : max (length i) T₀ ≤ length i + T₀ :=
    max_le (le_add_of_nonneg_right hT₀) (le_add_of_nonneg_left (hlength i))
  constructor <;> linarith [le_max_left (length i) T₀]

/-- **Weak specification from long segments.** A real flow has weak specification as soon as,
for a fixed `T₀ ≥ 0` and at every scale `ε > 0`, the finite lists of orbit segments of lengths
at least `T₀` are `ε`-shadowed with a bounded gap; the gap bound for all segments is then the one
for long segments plus `T₀`. -/
theorem hasWeakSpecification_of_hasWeakSpecificationAt {g : Flow ℝ X} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (h : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ T₀) :
    g.HasWeakSpecification := by
  refine hasWeakSpecification_iff_hasWeakSpecificationAt.2 fun ε hε ↦ ?_
  obtain ⟨τ, hτ, hτε⟩ := h ε hε
  exact ⟨τ + T₀, add_nonneg hτ hT₀, hτε.zero hT₀⟩

/-- Weak specification of a flow is equivalent to shadowing, at every scale with a bounded gap,
the segments of lengths at least any fixed `T₀ ≥ 0`. -/
theorem hasWeakSpecification_iff_hasWeakSpecificationAt_of_nonneg {g : Flow ℝ X} {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀) :
    g.HasWeakSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ T₀ := by
  refine ⟨fun h ε hε ↦ ?_, hasWeakSpecification_of_hasWeakSpecificationAt hT₀⟩
  obtain ⟨τ, hτ, hτε⟩ := hasWeakSpecification_iff_hasWeakSpecificationAt.1 h ε hε
  exact ⟨τ, hτ, hτε.mono le_rfl le_rfl hT₀⟩

end Flow
