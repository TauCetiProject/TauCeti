/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Wolfe conditions for line searches

`TauCeti.IsWolfeStep` and `TauCeti.IsStrongWolfeStep` use Mathlib’s `gradient` to
express sufficient decrease and curvature along a search direction.
`TauCeti.IsStrongWolfeStep.isWolfeStep` compares the two curvature conditions.

See Nocedal and Wright, *Numerical Optimization*, 2nd ed., §3.1.
-/

public section

open scoped Gradient InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Wolfe conditions for the step `α` from `x` along `p`: positivity,
sufficient decrease with constant `c₁`, and the lower curvature bound with constant `c₂`
(Nocedal–Wright, (3.6)). -/
def IsWolfeStep (f : E → ℝ) (c₁ c₂ : ℝ) (x p : E) (α : ℝ) : Prop :=
  0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
    c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ

/-- The strong Wolfe conditions for the step `α` from `x` along `p`: positivity,
sufficient decrease with constant `c₁`, and the absolute curvature bound with constant `c₂`
(Nocedal–Wright, (3.7)). -/
def IsStrongWolfeStep (f : E → ℝ) (c₁ c₂ : ℝ) (x p : E) (α : ℝ) : Prop :=
  0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
    |⟪∇ f (x + α • p), p⟫_ℝ| ≤ c₂ * |⟪∇ f x, p⟫_ℝ|

/-- The Wolfe predicate is equivalent to step positivity, sufficient decrease and
the lower curvature bound. This characterization is not a simp lemma so that `simp`
keeps `IsWolfeStep` intact in downstream statements. -/
theorem isWolfeStep_iff {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ} :
    IsWolfeStep f c₁ c₂ x p α ↔
      0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
        c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ := Iff.rfl

/-- The strong Wolfe predicate is equivalent to step positivity, sufficient decrease and
the absolute curvature bound. This characterization is not a simp lemma so that `simp`
keeps `IsStrongWolfeStep` intact in downstream statements. -/
theorem isStrongWolfeStep_iff {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ} :
    IsStrongWolfeStep f c₁ c₂ x p α ↔
      0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
        |⟪∇ f (x + α • p), p⟫_ℝ| ≤ c₂ * |⟪∇ f x, p⟫_ℝ| := Iff.rfl

/-- A strong Wolfe step is a Wolfe step when the pairing of the gradient at `x` with `p`
is nonpositive. -/
theorem IsStrongWolfeStep.isWolfeStep {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ}
    (h : IsStrongWolfeStep f c₁ c₂ x p α) (hp : ⟪∇ f x, p⟫_ℝ ≤ 0) :
    IsWolfeStep f c₁ c₂ x p α := by
  obtain ⟨hα, hDecrease, hCurvature⟩ := isStrongWolfeStep_iff.mp h
  have hLower : c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ := by
    simpa only [abs_of_nonpos hp, mul_neg, neg_neg] using (abs_le.mp hCurvature).1
  exact isWolfeStep_iff.mpr ⟨hα, hDecrease, hLower⟩
end TauCeti
