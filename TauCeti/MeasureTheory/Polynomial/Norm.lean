/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.UnmarkedTimes
public import TauCeti.MeasureTheory.Polynomial.Sublevel
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Sublevel set bounds for polynomial norms

A norm of a polynomial path has a scalar polynomial below it that attains
the norm at any prescribed time. Only this property is needed to bound
sublevel sets. Thus the target space, its dimension and its norm may
vary with the candidate.

This file supplies `UniformSublevelBounds` for the marking argument in
`TauCeti.MeasureTheory.Measure.Lebesgue.UnmarkedTimes`. For the interpolation
step, see Kleinbock and Margulis, *Flows on homogeneous spaces and
Diophantine approximation on manifolds* (1998), Proposition 3.2.
-/

public section

open MeasureTheory Set Polynomial

namespace TauCeti.Polynomial

variable {d e : ℕ} {f : ℝ → ℝ}

/-- At each time, an absolute polynomial of degree at most `d` attains
the value of `f` and is bounded above by `f` at all times. -/
structure IsPolynomialNorm (d : ℕ) (f : ℝ → ℝ) : Prop where
  /-- The norm varies continuously with time. -/
  continuous : Continuous f
  /-- At every time a scalar polynomial attains the bound. -/
  exists_polynomial : ∀ t, ∃ p : ℝ[X], p.natDegree ≤ d ∧ |p.eval t| = f t ∧
    ∀ u, |p.eval u| ≤ f u

namespace IsPolynomialNorm

/-- A larger degree bound still applies. -/
theorem mono (h : IsPolynomialNorm d f) (hde : d ≤ e) : IsPolynomialNorm e f := by
  refine ⟨h.continuous, fun t ↦ ?_⟩
  obtain ⟨p, hd, hp, hb⟩ := h.exists_polynomial t
  exact ⟨p, hd.trans hde, hp, hb⟩

end IsPolynomialNorm

/-- The maximum norm of a polynomial path of degree at most `d` is a polynomial norm
of degree at most `d`. -/
theorem IsPolynomialPath.isPolynomialNorm
    {ι : Type*} [Fintype ι] {Q : ℝ → ι → ℝ}
    (h : IsPolynomialPath d Q) : IsPolynomialNorm d (fun t ↦ ‖Q t‖) := by
  refine ⟨h.continuous.norm, fun t ↦ ?_⟩
  by_cases hz : Q t = 0
  · exact ⟨0, by simp, by simp [hz], fun u ↦ by simp⟩
  have : Nonempty ι := ⟨(Function.ne_iff.mp hz).choose⟩
  obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm (Q t)
  obtain ⟨p, hp, he⟩ := h.exists_polynomial i
  refine ⟨p, hp, ?_, fun u ↦ ?_⟩
  · rw [he, ← Real.norm_eq_abs]
    exact hi
  rw [he, ← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

/-- Scalar interpolation bounds every polynomial norm, with thresholds
that depend only on degree, the upper threshold and the desired proportion. -/
theorem uniformSublevelBounds_isPolynomialNorm (d : ℕ) :
    TauCeti.UniformSublevelBounds (IsPolynomialNorm d) := by
  refine ⟨fun _ h ↦ h.continuous, ?_⟩
  intro ε ρ hε hρ
  obtain ⟨δ, hδ, hb⟩ := exists_polynomial_sublevel_bound d hε hρ
  refine ⟨δ, hδ, ?_⟩
  rintro f hf a b _ ⟨t, ht, hbig⟩
  obtain ⟨p, hd, hp, hsmall⟩ := hf.exists_polynomial t
  let Q := fun u : ℝ ↦ fun _ : Unit ↦ p.eval u
  have hQ : IsPolynomialPath d Q := ⟨fun _ ↦ ⟨p, hd, fun _ ↦ rfl⟩⟩
  have he (u : ℝ) : ‖Q u‖ = |p.eval u| := by simp [Q, pi_norm_const]
  apply (measure_mono _).trans (hb Q hQ ⟨t, ht, by rwa [he, hp]⟩)
  exact fun u hu ↦ ⟨hu.1, by rw [he]; exact (hsmall u).trans_lt hu.2⟩

end TauCeti.Polynomial
