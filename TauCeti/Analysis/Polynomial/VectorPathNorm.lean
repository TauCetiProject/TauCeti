/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Path
public import TauCeti.Analysis.Normed.Group.Pi

/-!
# Polynomial norms

At each time a scalar polynomial attains the given norm and its absolute value
is bounded by the norm at every time. The maximum norm of a polynomial path
has this property with the same degree bound.
-/

public section

open Polynomial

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

end TauCeti.Polynomial
