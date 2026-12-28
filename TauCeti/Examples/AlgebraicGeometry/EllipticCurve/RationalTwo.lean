/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Cyclic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Examples of rational two-torsion

Three curves over `ℚ` separate the predicates `WeierstrassCurve.FullRationalTwo` and
`WeierstrassCurve.RationalTwo`:

* `y² = x³ - x` has the three rational points `(-1, 0)`, `(0, 0)` and `(1, 0)` of order two, so
  `E(ℚ)[2]` has four elements and both predicates hold;
* `y² = x³ - 2x` has only `(0, 0)`, since `x² = 2` has no rational solution: `E(ℚ)[2]` has two
  elements, the curve has a rational point of order two but not full rational two-torsion;
* `y² = x³ + x + 1` has none, since `x³ + x + 1` has no rational root (a rational root would be an
  integer, and `n³ + n + 1` is odd): neither predicate holds.

In each case the two-division cubic is `4` times the right-hand side of the equation. The first two
curves therefore have a rational cyclic isogeny of degree two
(`WeierstrassCurve.RationalTwo.hasCyclicIsogeny_two`): the quotient by a rational point of order
two, whether or not the other points of order two are rational.
-/

public section

namespace TauCeti.Examples.RationalTwo

open Polynomial WeierstrassCurve

/-! ### `y² = x³ - x`: full rational two-torsion -/

/-- The curve `y² = x³ - x`, of discriminant `64`. -/
def E₁ : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

instance : E₁.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [E₁, Δ, b₂, b₄, b₆, b₈])⟩

/-- `y² = x³ - x` has full rational two-torsion. -/
theorem fullRationalTwo_E₁ : E₁.FullRationalTwo := by
  rw [fullRationalTwo_iff_card_roots_toFinset]
  refine le_antisymm Cubic.card_roots_le ?_
  have hsub : ({-1, 0, 1} : Finset ℚ) ⊆ E₁.twoTorsionPolynomial.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Multiset.mem_toFinset, E₁.mem_roots_twoTorsionPolynomial_iff E₁.isUnit_Δ.ne_zero,
      IsRoot.def, eval_toPoly_twoTorsionPolynomial]
    rcases hx with rfl | rfl | rfl <;> norm_num [E₁, b₂, b₄, b₆]
  have hcard : ({-1, 0, 1} : Finset ℚ).card = 3 := by norm_num
  exact hcard ▸ Finset.card_le_card hsub

example : E₁.RationalTwo := fullRationalTwo_E₁.rationalTwo

example : E₁.HasCyclicIsogeny 2 := fullRationalTwo_E₁.rationalTwo.hasCyclicIsogeny_two

/-! ### `y² = x³ - 2x`: a rational point of order two, but not full rational two-torsion -/

/-- The curve `y² = x³ - 2x`, of discriminant `512`. -/
def E₂ : WeierstrassCurve ℚ := ⟨0, 0, 0, -2, 0⟩

instance : E₂.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [E₂, Δ, b₂, b₄, b₆, b₈])⟩

/-- `y² = x³ - 2x` has the rational point `(0, 0)` of order two. -/
theorem rationalTwo_E₂ : E₂.RationalTwo := by
  rw [rationalTwo_iff_exists_isRoot]
  exact ⟨0, by simp [IsRoot.def, eval_toPoly_twoTorsionPolynomial, E₂, b₂, b₄, b₆]⟩

example : E₂.HasCyclicIsogeny 2 := rationalTwo_E₂.hasCyclicIsogeny_two

example : ¬ E₂.FullRationalTwo := by
  rw [fullRationalTwo_iff_card_roots_toFinset]
  -- The only rational root of `4x³ - 8x` is `0`: any rational root is an integer `n` with
  -- `n (n² - 2) = 0`, and `2` is not a square modulo `3`.
  have hsub : E₂.twoTorsionPolynomial.roots.toFinset ⊆ {0} := by
    intro x hx
    rw [Multiset.mem_toFinset, E₂.mem_roots_twoTorsionPolynomial_iff E₂.isUnit_Δ.ne_zero,
      IsRoot.def, eval_toPoly_twoTorsionPolynomial] at hx
    norm_num [E₂, b₂, b₄, b₆] at hx
    have hmonic : (X ^ 3 - 2 * X : ℤ[X]).Monic := by monicity!
    obtain ⟨n, rfl, -⟩ := exists_integer_of_is_root_of_monic hmonic (r := x)
      (by simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]; linear_combination hx / 4)
    have hn : n * (n ^ 2 - 2) = 0 := by exact_mod_cast (by linear_combination hx / 4 :
      (n : ℚ) * ((n : ℚ) ^ 2 - 2) = 0)
    rcases mul_eq_zero.mp hn with hn | hn
    · simp [hn]
    · have key : ∀ m : ZMod 3, m ^ 2 - 2 ≠ 0 := by decide
      exact absurd (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hn) (key n)
  have := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at this
  omega

/-! ### `y² = x³ + x + 1`: no rational point of order two -/

/-- The curve `y² = x³ + x + 1`, of discriminant `-496`. -/
def E₃ : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 1⟩

instance : E₃.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [E₃, Δ, b₂, b₄, b₆, b₈])⟩

/-- `y² = x³ + x + 1` has no rational point of order two. -/
theorem not_rationalTwo_E₃ : ¬ E₃.RationalTwo := by
  rw [rationalTwo_iff_exists_isRoot]
  rintro ⟨x, hx⟩
  rw [IsRoot.def, eval_toPoly_twoTorsionPolynomial] at hx
  norm_num [E₃, b₂, b₄, b₆] at hx
  -- A rational root of `x³ + x + 1` is an integer `n`, and `n³ + n + 1` is odd.
  have hmonic : (X ^ 3 + X + 1 : ℤ[X]).Monic := by monicity!
  obtain ⟨n, rfl, -⟩ := exists_integer_of_is_root_of_monic hmonic (r := x)
    (by simp only [map_add, map_pow, aeval_X, map_one]; linear_combination hx / 4)
  have hn : n ^ 3 + n + 1 = 0 := by exact_mod_cast (by linear_combination hx / 4 :
    (n : ℚ) ^ 3 + n + 1 = 0)
  have key : ∀ m : ZMod 2, m ^ 3 + m + 1 ≠ 0 := by decide
  exact key n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) hn)

example : ¬ E₃.FullRationalTwo := fun h ↦ not_rationalTwo_E₃ h.rationalTwo

end TauCeti.Examples.RationalTwo
