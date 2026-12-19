/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Comparison

/-!
# The billiard ball map of the circle in the coordinates `(s, δ)` and `(s, cos δ)`: checks

Checks for `TauCeti.cosPhaseHomeomorph` and the billiard ball map
`TauCeti.ConvexTable.billiardHomeomorph` of the circle `TauCeti.ConvexTable.circle R`:

* `Ψ(T(s, δ)) = (s + 2Rδ, cos δ)`, which is the circular formula `β(s, v) = (s + 2R arccos v, v)`
  of the billiard map at `v = cos δ`;
* `δ = π/2` gives the diameters, which return after two bounces and not after one;
* `δ = 2π/3` gives the triangle traversed backwards, and `δ = π/3` the triangle traversed
  forwards, with increment `2Rπ/3`: both return after three bounces and not after one or two;
* `δ = π√2/2` gives no periodic orbit.
-/

public section

noncomputable section

open Function Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableComparison

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- On the circle, `Ψ(T(s, δ)) = (s + 2Rδ, cos δ)`. -/
example (s : ℝ) (δ : Ioo 0 Real.pi) :
    cosPhaseHomeomorph _ ((circle R).billiardHomeomorph ((s : AddCircle (2 * Real.pi * R)), δ)) =
      (((s + 2 * R * δ : ℝ) : AddCircle (2 * Real.pi * R)),
        ⟨Real.cos δ, Real.cosPartialHomeomorph.map_source δ.property⟩) := by
  rw [billiardHomeomorph_circle_mk]
  ext <;> simp

/-- On the circle, `Ψ(T(s, δ))` is the circular formula `(s + 2R arccos v, v)` at `v = cos δ`. -/
example (s : ℝ) (δ : Ioo 0 Real.pi) :
    ((cosPhaseHomeomorph _ ((circle R).billiardHomeomorph
        ((s : AddCircle (2 * Real.pi * R)), δ))).1 : AddCircle (2 * Real.pi * R)) =
      ((s + 2 * R * Real.arccos (Real.cos δ) : ℝ) : AddCircle (2 * Real.pi * R)) := by
  rw [billiardHomeomorph_circle_mk, cosPhaseHomeomorph_apply_fst,
    Real.arccos_cos δ.property.1.le δ.property.2.le]

/-- The state at the angle `π / 2`, in `(0, π)`. -/
def halfPi : Ioo 0 Real.pi := ⟨Real.pi / 2, by constructor <;> linarith [Real.pi_pos]⟩

/-- The state at the angle `2π / 3`, in `(0, π)`. -/
def twoThirdsPi : Ioo 0 Real.pi := ⟨2 * Real.pi / 3, by constructor <;> linarith [Real.pi_pos]⟩

/-- The state at the angle `π / 3`, in `(0, π)`. -/
def thirdPi : Ioo 0 Real.pi := ⟨Real.pi / 3, by constructor <;> linarith [Real.pi_pos]⟩

/-- The state at the angle `π √2 / 2`, in `(0, π)`. -/
def sqrtTwoHalfPi : Ioo 0 Real.pi :=
  ⟨Real.pi * Real.sqrt 2 / 2, by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h₁ : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h₂ : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
    constructor <;> nlinarith [Real.pi_pos, h₁, h₂]⟩

/-- The diameters `δ = π / 2` return after two bounces. -/
example (θ : AddCircle (2 * Real.pi * R)) :
    IsPeriodicPt (circle R).billiardHomeomorph 2 (θ, halfPi) :=
  (isPeriodicPt_billiardHomeomorph_circle_iff R).2 ⟨1, by simp only [halfPi]; push_cast; ring⟩

/-- The diameters `δ = π / 2` are not fixed. -/
example (θ : AddCircle (2 * Real.pi * R)) :
    ¬IsPeriodicPt (circle R).billiardHomeomorph 1 (θ, halfPi) := by
  rw [isPeriodicPt_billiardHomeomorph_circle_iff]
  rintro ⟨m, hm⟩
  have h : (1 : ℝ) = 2 * m := by
    have := Real.pi_pos.ne'
    simp only [halfPi, Nat.cast_one, one_mul] at hm
    field_simp at hm
    linarith
  have h' : (1 : ℤ) = 2 * m := by exact_mod_cast h
  omega

/-- The angle `δ = 2π / 3` returns after three bounces and not after one or two. -/
example (θ : AddCircle (2 * Real.pi * R)) :
    IsPeriodicPt (circle R).billiardHomeomorph 3 (θ, twoThirdsPi) ∧
      ∀ n ∈ ({1, 2} : Set ℕ), ¬IsPeriodicPt (circle R).billiardHomeomorph n (θ, twoThirdsPi) := by
  refine ⟨(isPeriodicPt_billiardHomeomorph_circle_iff R).2
    ⟨2, by simp only [twoThirdsPi]; push_cast; ring⟩, ?_⟩
  rintro n hn
  rw [isPeriodicPt_billiardHomeomorph_circle_iff]
  rintro ⟨m, hm⟩
  have h : 2 * (n : ℝ) = 3 * m := by
    have := Real.pi_pos.ne'
    simp only [twoThirdsPi] at hm
    field_simp at hm
    linarith
  have h' : 2 * (n : ℤ) = 3 * m := by exact_mod_cast h
  rcases hn with rfl | rfl <;> omega

/-- On the circle the angle `δ = π / 3` advances the parameter by `2Rπ / 3`. -/
example (s : ℝ) :
    (circle R).billiardHomeomorph ((s : AddCircle (2 * Real.pi * R)), thirdPi) =
      (((s + 2 * R * Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi * R)), thirdPi) := by
  rw [billiardHomeomorph_circle_mk]
  congr 2
  simp only [thirdPi]
  ring

/-- The angle `δ = π / 3` returns after three bounces and not after one or two. -/
example (θ : AddCircle (2 * Real.pi * R)) :
    IsPeriodicPt (circle R).billiardHomeomorph 3 (θ, thirdPi) ∧
      ∀ n ∈ ({1, 2} : Set ℕ), ¬IsPeriodicPt (circle R).billiardHomeomorph n (θ, thirdPi) := by
  refine ⟨(isPeriodicPt_billiardHomeomorph_circle_iff R).2
    ⟨1, by simp only [thirdPi]; push_cast; ring⟩, ?_⟩
  rintro n hn
  rw [isPeriodicPt_billiardHomeomorph_circle_iff]
  rintro ⟨m, hm⟩
  have h : (n : ℝ) = 3 * m := by
    have := Real.pi_pos.ne'
    simp only [thirdPi] at hm
    field_simp at hm
    linarith
  have h' : (n : ℤ) = 3 * m := by exact_mod_cast h
  rcases hn with rfl | rfl <;> omega

/-- The angle `δ = π √2 / 2` gives no periodic orbit. -/
example (θ : AddCircle (2 * Real.pi * R)) :
    ¬∃ n, 0 < n ∧ IsPeriodicPt (circle R).billiardHomeomorph n (θ, sqrtTwoHalfPi) := by
  rw [exists_isPeriodicPt_billiardHomeomorph_circle_iff]
  rintro ⟨q, hq⟩
  have h : Real.sqrt 2 = (2 * q : ℚ) := by
    have := Real.pi_pos.ne'
    simp only [sqrtTwoHalfPi] at hq
    push_cast
    field_simp at hq
    linarith
  exact irrational_sqrt_two.ne_rat _ h

end TauCeti.Examples.ConvexTableComparison
