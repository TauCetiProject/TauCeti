/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.LebesgueConstant
public import TauCeti.Analysis.Polynomial.Path
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Interpolation for real polynomial paths

Apply the scalar interpolation estimate at separated nodes to each coordinate.
The resulting bound in the maximum norm is independent of the number of coordinates.
-/

public section

open Set Polynomial

namespace TauCeti.Polynomial

variable {ι : Type*} {d : ℕ} {a b η M : ℝ} {s : Finset ℝ}

/-- If a path of degree at most `d` has norm at most `M` at `d + 1` points of `[a,b]`
separated by `η (b - a)`, then its norm is at most `(d + 1) M η⁻¹ ^ d` on `[a,b]`.
The bound is independent of the number of coordinates. -/
theorem IsPolynomialPath.norm_le_of_separated [Fintype ι] {Q : ℝ → ι → ℝ}
    (hQ : IsPolynomialPath d Q) (hη : 0 < η)
    (hs : ∀ x ∈ s, x ∈ Icc a b)
    (hsep : (s : Set ℝ).Pairwise fun x y ↦ η * (b - a) ≤ |x - y|)
    (hcard : s.card = d + 1) (h : ∀ x ∈ s, ‖Q x‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖Q t‖ ≤ (d + 1 : ℝ) * (M * η⁻¹ ^ d) := by
  have hpos : 0 < s.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hM := (norm_nonneg _).trans (h x hx)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨p, hp, he⟩ := isPolynomialPath_iff.mp hQ i
  rw [← he, Real.norm_eq_abs]
  apply TauCeti.abs_eval_le_of_separated hp hη hs hsep hcard _ ht
  intro x hx
  rw [he]
  exact (norm_le_pi_norm (Q x) i).trans (h x hx)

end TauCeti.Polynomial
