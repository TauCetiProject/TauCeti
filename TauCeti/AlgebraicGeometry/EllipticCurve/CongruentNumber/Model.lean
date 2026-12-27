/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Short
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Congruent-number curves

The signed family in Burungale and Tian, *A rank zero p-converse to a theorem of
Gross–Zagier, Kolyvagin and Rubin*, Theorem 1.2, uses the equation
`y² = x³ - n²x`. Its sign symmetry and the factor of four in the trace/norm twist
are important when switching from squarefree radicands to fundamental discriminants.

* `congruentTwist_isElliptic_iff` excludes exactly the singular parameter zero.
* `congruentTwist_quadraticTwistOf` computes the native twist on the displayed models.
* `congruentTwist_exists_smul_quadraticTwistOf` removes the extra factor of four
  by a rational change of variables.
-/

public section

open WeierstrassCurve

namespace TauCeti

/-- The congruent-number model `y² = x³ - n²x` over the rationals, including the
singular equation at zero. -/
def congruentTwist (n : ℤ) : WeierstrassCurve ℚ :=
  shortCurve (-(n : ℚ) ^ 2) 0

variable (n : ℤ)

theorem congruentTwist_def : congruentTwist n = shortCurve (-(n : ℚ) ^ 2) 0 := (rfl)

instance : (congruentTwist n).IsShortNF := by
  rw [congruentTwist_def]
  infer_instance

@[simp] theorem congruentTwist_a₄ : (congruentTwist n).a₄ = -(n : ℚ) ^ 2 := by
  simp [congruentTwist_def]

@[simp] theorem congruentTwist_a₆ : (congruentTwist n).a₆ = 0 := by
  simp [congruentTwist_def]

@[simp] theorem congruentTwist_neg : congruentTwist (-n) = congruentTwist n := by
  simp [congruentTwist_def]

/-- The discriminant of the displayed integral equation, without minimalization. -/
@[simp↓] theorem congruentTwist_Δ : (congruentTwist n).Δ = 64 * (n : ℚ) ^ 6 := by
  rw [Δ_of_isShortNF, congruentTwist_a₄, congruentTwist_a₆]
  ring

/-- Precisely the nonzero parameters give elliptic curves. -/
@[simp] theorem congruentTwist_isElliptic_iff : (congruentTwist n).IsElliptic ↔ n ≠ 0 := by
  simp [isElliptic_iff, isUnit_iff_ne_zero]

instance [NeZero n] : (congruentTwist n).IsElliptic :=
  (congruentTwist_isElliptic_iff n).mpr (NeZero.ne n)

/-- All elliptic members have the exceptional invariant `1728`. -/
@[simp] theorem congruentTwist_j [(congruentTwist n).IsElliptic] :
    (congruentTwist n).j = 1728 := by
  rw [j_eq_1728_iff, c₆_of_isShortNF, congruentTwist_a₆, mul_zero]

/-- The trace/norm parameter pair `(0, -d)` has discriminant `4d`. -/
theorem congruentTwist_quadraticTwistOf (d : ℤ) :
    (congruentTwist n).quadraticTwistOf 0 (-(d : ℚ)) = congruentTwist (4 * d * n) := by
  rw [congruentTwist_def, quadraticTwistOf_zero_shortCurve, congruentTwist_def]
  push_cast
  congr 1 <;> ring

/-- Twisting the model at `n` by `d` gives the model at `dn` up to pointed isomorphism.
The change of variables also works on the singular equations. -/
theorem congruentTwist_exists_smul_quadraticTwistOf (d : ℤ) :
    ∃ C : VariableChange ℚ,
      C • (congruentTwist n).quadraticTwistOf 0 (-(d : ℚ)) = congruentTwist (d * n) := by
  rw [congruentTwist_def, congruentTwist_def]
  simpa [mul_pow] using exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve
    (-(n : ℚ) ^ 2) 0 (by norm_num) (d : ℚ)

/-- The pointed comparison used when the fundamental discriminant is four times
the squarefree radicand. -/
theorem congruentTwist_exists_smul_four_mul :
    ∃ C : VariableChange ℚ, C • congruentTwist (4 * n) = congruentTwist n := by
  simpa only [congruentTwist_quadraticTwistOf, mul_one] using
    congruentTwist_exists_smul_quadraticTwistOf 1 n

/-- For nonzero `n` the orbit of the congruent-number model is the image of the
squareclass of `n` under the twist map for `y² = x³ - x`. -/
theorem congruentTwist_twistClass (hn : n ≠ 0) :
    twistClass (-1 : ℚ) 0 (squareClass (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn))) =
      Quotient.mk'' (congruentTwist n) := by
  simp [congruentTwist_def]

end TauCeti
