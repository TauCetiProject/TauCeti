/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Polynomial paths with bounded degree

Each coordinate has degree at most the same natural number. Rescaling the
time parameter preserves this bound.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {ι : Type*} {d : ℕ} {P : ℝ → ι → ℝ}

/-- A path with polynomial coordinates, each of degree at most `d`. -/
def IsPolynomialPath (d : ℕ) (Q : ℝ → ι → ℝ) : Prop :=
  ∀ i, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = Q t i

/-- Each coordinate of a polynomial path has a polynomial representative. -/
theorem isPolynomialPath_iff : IsPolynomialPath d P ↔
    ∀ i, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = P t i := Iff.rfl

/-- A polynomial path is continuous in the product topology. -/
theorem IsPolynomialPath.continuous {f : ℝ → ι → ℝ} (h : IsPolynomialPath d f) :
    Continuous f := by
  apply continuous_pi
  intro i
  obtain ⟨p, _, he⟩ := isPolynomialPath_iff.mp h i
  exact (_root_.funext he : (fun t ↦ p.eval t) = fun t ↦ f t i) ▸ p.continuous

/-- Rescaling time does not increase the degree. -/
theorem IsPolynomialPath.rescale (hp : IsPolynomialPath d P) (a : ℝ) :
    IsPolynomialPath d (fun t ↦ P (a * t)) := by
  apply isPolynomialPath_iff.mpr
  intro j
  obtain ⟨p, hdeg, h⟩ := isPolynomialPath_iff.mp hp j
  refine ⟨p.comp (C a * X), ?_, fun t ↦ by simp [h]⟩
  exact (natDegree_comp_C_mul_X_le a p).trans hdeg

end TauCeti.Polynomial
