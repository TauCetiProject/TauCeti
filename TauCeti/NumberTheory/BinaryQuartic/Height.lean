/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Northcott
import Mathlib.Data.Int.Interval

/-!
# The height of a pair of binary quartic invariants

Bhargava and Shankar order integral binary quartic forms, and through them elliptic curves over
`ℚ`, by the height `H(I, J) = max (|I|³, J²/4)` of their pair of invariants `(I, J)`
(`TauCeti.BinaryQuartic.invI`, `TauCeti.BinaryQuartic.invJ`). The two terms have the same weight:
under `(I, J) ↦ (t²I, t³J)`, the scaling of the invariants of `t f`, the height is multiplied by
`t⁶`. The factor `1/4` on `J²` is a normalisation on which the constants of their counting
theorems depend.

The height is defined for real `I`, `J`. On integer pairs `4 H` is the natural number
`max (4|I|³, J²)`, and only finitely many integer pairs have bounded height.

## Main definitions

* `TauCeti.BinaryQuartic.pairHeight I J`: the height `max (|I|³, J²/4)`.

## Main results

* `TauCeti.BinaryQuartic.pairHeight_eq_zero_iff`: the height vanishes only at `(0, 0)`.
* `TauCeti.BinaryQuartic.pairHeight_sq_mul_pow_three_mul`: `H(t²I, t³J) = t⁶ H(I, J)`.
* `TauCeti.BinaryQuartic.setOf_pairHeight_lt_one_eq_prod`: the pairs with `H(I, J) < 1` form the
  box `|I| < 1`, `|J| < 2`.
* `TauCeti.BinaryQuartic.abs_le_rpow_of_pairHeight_le` and
  `TauCeti.BinaryQuartic.abs_le_two_mul_sqrt_of_pairHeight_le`: `H(I, J) ≤ X` bounds
  `|I| ≤ X^(1/3)` and `|J| ≤ 2 √X`.
* `TauCeti.BinaryQuartic.four_mul_pairHeight_intCast`: `4 H(I, J) = max (4|I|³, J²)` on integers.
* `TauCeti.BinaryQuartic.instNorthcottPairHeight`: the height is Northcott on `ℤ × ℤ`.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §1.2 and §2,
  (6); §3, (49).
-/

public section

namespace TauCeti

namespace BinaryQuartic

/-- **The height of a pair of binary quartic invariants**, `H(I, J) = max (|I|³, J²/4)`. Evaluated
at the invariants `(I(f), J(f))` it orders integral binary quartic forms `f`, and at `(-3A, -27B)`
the elliptic curves `y² = x³ + Ax + B`. -/
noncomputable def pairHeight (I J : ℝ) : ℝ :=
  max (|I| ^ 3) (J ^ 2 / 4)

/-- `BinaryQuartic.pairHeight`, unfolded. -/
theorem pairHeight_def (I J : ℝ) : pairHeight I J = max (|I| ^ 3) (J ^ 2 / 4) := (rfl)

/-- The height is nonnegative. -/
theorem pairHeight_nonneg (I J : ℝ) : 0 ≤ pairHeight I J :=
  le_max_of_le_left (by positivity)

/-- The height vanishes exactly at the pair `(0, 0)`. -/
@[simp]
theorem pairHeight_eq_zero_iff {I J : ℝ} : pairHeight I J = 0 ↔ I = 0 ∧ J = 0 := by
  rw [pairHeight_def]
  constructor
  · intro h
    have hI : |I| ^ 3 ≤ 0 := h ▸ le_max_left _ _
    have hJ : J ^ 2 / 4 ≤ 0 := h ▸ le_max_right _ _
    constructor
    · exact abs_eq_zero.mp (pow_eq_zero_iff three_ne_zero |>.mp
        (le_antisymm hI (by positivity)))
    · nlinarith [sq_nonneg J]
  · rintro ⟨rfl, rfl⟩
    simp

/-- **Weighted homogeneity**: `H(t²I, t³J) = t⁶ H(I, J)`. Scaling a form by `t` scales its
invariants this way, so `H(t f) = t⁶ H(f)`. -/
theorem pairHeight_sq_mul_pow_three_mul (t I J : ℝ) :
    pairHeight (t ^ 2 * I) (t ^ 3 * J) = t ^ 6 * pairHeight I J := by
  rw [pairHeight_def, pairHeight_def, mul_max_of_nonneg _ _ (by positivity), abs_mul,
    abs_of_nonneg (sq_nonneg t)]
  congr 1 <;> ring

/-- The height is a continuous function of the pair `(I, J)`. -/
@[fun_prop]
theorem continuous_pairHeight : Continuous fun p : ℝ × ℝ ↦ pairHeight p.1 p.2 := by
  simp only [pairHeight_def]
  fun_prop

/-- The pairs of height below one form the box `|I| < 1`, `|J| < 2`. -/
theorem setOf_pairHeight_lt_one_eq_prod :
    {p : ℝ × ℝ | pairHeight p.1 p.2 < 1} = Set.Ioo (-1) 1 ×ˢ Set.Ioo (-2) 2 := by
  ext ⟨I, J⟩
  simp only [Set.mem_ofPred_eq, pairHeight_def, max_lt_iff, Set.mem_prod, Set.mem_Ioo, ← abs_lt]
  refine and_congr (pow_lt_one_iff_of_nonneg (abs_nonneg I) three_ne_zero) ?_
  rw [div_lt_one four_pos, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]

/-- A bound `H(I, J) ≤ X` bounds the first invariant: `|I| ≤ X^(1/3)`. -/
theorem abs_le_rpow_of_pairHeight_le {I J X : ℝ} (h : pairHeight I J ≤ X) :
    |I| ≤ X ^ (1 / 3 : ℝ) := by
  have hX : 0 ≤ X := (pairHeight_nonneg I J).trans h
  have hI : |I| ^ 3 ≤ (X ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [one_div, ← Nat.cast_ofNat (R := ℝ) (n := 3), Real.rpow_inv_natCast_pow hX three_ne_zero]
    exact (le_max_left _ _).trans h
  exact (pow_le_pow_iff_left₀ (abs_nonneg I) (by positivity) three_ne_zero).mp hI

/-- A bound `H(I, J) ≤ X` bounds the second invariant: `|J| ≤ 2 √X`. -/
theorem abs_le_two_mul_sqrt_of_pairHeight_le {I J X : ℝ} (h : pairHeight I J ≤ X) :
    |J| ≤ 2 * √X := by
  have hJ : (J / 2) ^ 2 ≤ X := by
    have := (le_max_right _ _).trans h
    rw [div_pow]
    linarith
  have := Real.abs_le_sqrt hJ
  rw [abs_div, abs_two] at this
  linarith

/-- On integer pairs `4 H(I, J)` is the natural number `max (4|I|³, J²)`. -/
theorem four_mul_pairHeight_intCast (I J : ℤ) :
    4 * pairHeight I J = (max (4 * I.natAbs ^ 3) (J.natAbs ^ 2) : ℕ) := by
  simp [pairHeight_def, mul_max_of_nonneg, mul_div_cancel₀, Nat.cast_natAbs, sq_abs]

/-- **Northcott property**: only finitely many integer pairs `(I, J)` have `H(I, J) ≤ X`. -/
instance instNorthcottPairHeight :
    Northcott fun p : ℤ × ℤ ↦ pairHeight (p.1 : ℝ) (p.2 : ℝ) where
  finite_le X := by
    -- `4 H(I, J) = max (4|I|³, J²) ≤ 4X` bounds both `|I|` and `|J|` by `N = ⌊4X⌋₊`.
    set N := ⌊4 * X⌋₊
    refine ((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_Icc (-(N : ℤ)) N)).subset ?_
    rintro ⟨I, J⟩ hX
    rw [Set.mem_ofPred_eq] at hX
    have hmax : max (4 * I.natAbs ^ 3) (J.natAbs ^ 2) ≤ N := by
      refine Nat.le_floor ?_
      rw [← four_mul_pairHeight_intCast]
      linarith
    have hI : I.natAbs ≤ N :=
      (Nat.le_self_pow three_ne_zero _).trans <| (Nat.le_mul_of_pos_left _ four_pos).trans <|
        (le_max_left _ _).trans hmax
    have hJ : J.natAbs ≤ N :=
      (Nat.le_self_pow two_ne_zero _).trans <| (le_max_right _ _).trans hmax
    simp only [Set.mem_prod, Set.mem_Icc]
    omega

example : pairHeight 1 2 = 1 := by norm_num [pairHeight_def]

example : pairHeight 2 2 = 8 := by norm_num [pairHeight_def]

end BinaryQuartic

end TauCeti
