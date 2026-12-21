/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import TauCeti.Algebra.Order.Field.Pi

/-!
# Lexicographic signs of two linear forms

On finitely many vectors one linear form realizes the signs of a lexicographically
ordered pair. This allows a chamber to be selected by a direction at a boundary
point, including when the direction itself lies on some of the walls.
-/

public section

namespace Module.Dual

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E]

/-- A small positive perturbation of `x` towards `y` preserves the strict signs
of `x` on the given vectors and uses the signs of `y` at its zeros. -/
theorem exists_forall_lexicographic_sign [Finite ι] (x y : Dual 𝕜 E) (v : ι → E) :
    ∃ ε : 𝕜, 0 < ε ∧ ∀ i,
      (0 ≤ (x + ε • y) (v i) ↔ 0 ≤ x (v i) ∧ (x (v i) = 0 → 0 ≤ y (v i))) ∧
      ((x + ε • y) (v i) = 0 ↔ x (v i) = 0 ∧ y (v i) = 0) := by
  obtain ⟨δ, hδ, h⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun i : {i // x (v i) ≠ 0} ↦ |y (v i)|)
    (d := fun i ↦ |x (v i)|) (fun i ↦ abs_pos.mpr i.property)
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨ε, hε, fun i ↦ ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hx : x (v i) = 0
  · simp [hx, mul_nonneg_iff_of_pos_left hε, hε.ne']
  have hb : |ε * y (v i)| < |x (v i)| := by
    rw [abs_mul, abs_of_pos hε]
    exact h ε hε hεδ ⟨i, hx⟩
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [abs_of_neg hn] at hb
    have hn' : x (v i) + ε * y (v i) < 0 := by
      simpa using add_lt_add_right (abs_lt.mp hb).2 (x (v i))
    simp [hx, hn.not_ge, hn'.not_ge, hn'.ne]
  rw [abs_of_pos hp] at hb
  have hp' : 0 < x (v i) + ε * y (v i) := by
    simpa using add_lt_add_right (abs_lt.mp hb).1 (x (v i))
  simp [hx, hp.le, hp'.le, hp'.ne']

end Module.Dual
