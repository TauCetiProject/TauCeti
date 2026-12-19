/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Polynomial paths with bounded degree

Each coordinate has degree at most the same natural number. Rescaling the
time parameter preserves this bound.

`HasPolynomialTranslates` asks for one degree bound on all two-sided translates
of a path in given coordinates. The proof of minimal algebraic support uses
this bound to test each fixed polynomial equation with the same number of
return times for every translate.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {ι : Type*} {d : ℕ} {P : ℝ → ι → ℝ}

/-- A path with polynomial coordinates, each of degree at most `d`. -/
structure IsPolynomialPath (d : ℕ) (Q : ℝ → ι → ℝ) : Prop where
  /-- Each coordinate agrees with a polynomial of degree at most `d`. -/
  exists_polynomial (i : ι) : ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = Q t i

/-- Constant coordinates have degree zero. -/
theorem IsPolynomialPath.const (v : ι → ℝ) : IsPolynomialPath 0 (fun _ ↦ v) :=
  ⟨fun i ↦ ⟨C (v i), (natDegree_C _).le, fun _ ↦ eval_C⟩⟩

/-- A polynomial path also satisfies any larger degree bound. -/
theorem IsPolynomialPath.mono {d' : ℕ} (hp : IsPolynomialPath d P) (h : d ≤ d') :
    IsPolynomialPath d' P := by
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨p, hd, he⟩ := hp.exists_polynomial i
  exact ⟨p, hd.trans h, he⟩

/-- A polynomial path is continuous in the product topology. -/
theorem IsPolynomialPath.continuous {f : ℝ → ι → ℝ} (h : IsPolynomialPath d f) :
    Continuous f := by
  apply continuous_pi
  intro i
  obtain ⟨p, _, he⟩ := h.exists_polynomial i
  exact p.continuous.congr he

/-- Rescaling time does not increase the degree. -/
theorem IsPolynomialPath.rescale (hp : IsPolynomialPath d P) (a : ℝ) :
    IsPolynomialPath d (fun t ↦ P (a * t)) := by
  refine ⟨fun j ↦ ?_⟩
  obtain ⟨p, hdeg, h⟩ := hp.exists_polynomial j
  refine ⟨p.comp (C a * X), ?_, fun t ↦ by simp [h]⟩
  exact (natDegree_comp_C_mul_X_le a p).trans hdeg

end TauCeti.Polynomial

namespace TauCeti

variable {G ι : Type*} [Mul G]

/-- One degree bound applies to the coordinates of every two-sided translate of a path. -/
def HasPolynomialTranslates (c : G → ι → ℝ) (u : ℝ → G) : Prop :=
  ∃ d, ∀ a b : G, Polynomial.IsPolynomialPath d (fun t ↦ c (a * u t * b))

/-- It suffices to give a degree bound independent of the two translating elements. -/
theorem hasPolynomialTranslates_iff {c : G → ι → ℝ} {u : ℝ → G} :
    HasPolynomialTranslates c u ↔
      ∃ d, ∀ a b : G, Polynomial.IsPolynomialPath d (fun t ↦ c (a * u t * b)) := Iff.rfl

end TauCeti
