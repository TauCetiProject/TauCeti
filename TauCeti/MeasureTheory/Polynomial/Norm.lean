/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.UnmarkedTimes
public import TauCeti.MeasureTheory.Polynomial.Sublevel

/-!
# Quantitative nondivergence for polynomial norms

A norm of a polynomial path has a scalar polynomial below it that attains
the norm at any prescribed time. Only this property is needed to bound
sublevel sets. Thus the target space, its dimension and its norm may
vary with the candidate.

The proof uses the interpolation and marking estimates in Kleinbock and
Margulis, *Flows on homogeneous spaces and Diophantine approximation on
manifolds* (1998), Proposition 3.2 and §4.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace TauCeti.Polynomial

/-- Some coordinate attains the maximum norm of a nonzero vector. -/
theorem exists_norm_eq_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    ∃ i, ‖x i‖ = ‖x‖ := by
  by_contra! h
  exact lt_irrefl _ ((pi_norm_lt_iff (norm_pos_iff.mpr hx)).mpr fun i ↦
    lt_of_le_of_ne (norm_le_pi_norm _ i) (h i))

variable {d e : ℕ} {f : ℝ → ℝ}

/-- At each time, an absolute polynomial of degree at most `d` attains
the value of `f` and is bounded above by `f` at all times. -/
structure IsPolynomialNorm (d : ℕ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  exists_polynomial : ∀ t, ∃ p : ℝ[X], p.natDegree ≤ d ∧ |p.eval t| = f t ∧
    ∀ u, |p.eval u| ≤ f u

namespace IsPolynomialNorm

/-- A larger degree bound still applies. -/
theorem mono (h : IsPolynomialNorm d f) (hde : d ≤ e) : IsPolynomialNorm e f := by
  refine ⟨h.continuous, fun t ↦ ?_⟩
  obtain ⟨p, hd, hp, hb⟩ := h.exists_polynomial t
  exact ⟨p, hd.trans hde, hp, hb⟩

/-- A nonnegative scalar preserves the degree bound for a polynomial norm. -/
theorem const_mul (h : IsPolynomialNorm d f) {c : ℝ} (hc : 0 ≤ c) :
    IsPolynomialNorm d (fun t ↦ c * f t) := by
  refine ⟨continuous_const.mul h.continuous, fun t ↦ ?_⟩
  obtain ⟨p, hd, hp, hb⟩ := h.exists_polynomial t
  refine ⟨C c * p, (natDegree_C_mul_le _ _).trans hd, ?_, fun u ↦ ?_⟩
  · rw [eval_mul, eval_C, abs_mul, abs_of_nonneg hc, hp]
  rw [eval_mul, eval_C, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hb u) hc

end IsPolynomialNorm

/-- A path with polynomial coordinates in the maximum norm. -/
theorem IsPolynomialPath.isPolynomialNorm
    {ι : Type*} [Fintype ι] {Q : ℝ → ι → ℝ}
    (h : IsPolynomialPath d Q) : IsPolynomialNorm d (fun t ↦ ‖Q t‖) := by
  refine ⟨h.continuous.norm, fun t ↦ ?_⟩
  by_cases hz : Q t = 0
  · exact ⟨0, by simp, by simp [hz], fun u ↦ by simp⟩
  obtain ⟨i, hi⟩ := exists_norm_eq_of_ne_zero hz
  obtain ⟨p, hp, he⟩ := h.exists_polynomial i
  refine ⟨p, hp, ?_, fun u ↦ ?_⟩
  · rw [he, ← Real.norm_eq_abs]
    exact hi
  rw [he, ← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

/-- Scalar interpolation bounds every polynomial norm, with thresholds
that depend only on degree, the upper threshold and the desired proportion. -/
theorem uniformSublevelBounds_polynomialNorm (d : ℕ) :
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
