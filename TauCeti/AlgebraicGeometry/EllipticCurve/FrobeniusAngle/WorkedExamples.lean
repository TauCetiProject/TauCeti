/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FrobeniusAngle
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Torsion

/-!
# Frobenius angles of `y² = x³ - x + 1` at `5` and `7`

The curve `E : y² = x³ - x + 1` has discriminant `-368 = -2⁴ · 23`, so its integral equation is
minimal at every prime and has good reduction exactly away from `2` and `23`. This file computes
some of its good and bad primes, and its Frobenius angles and Frobenius roots at `5` and `7`,
through the definitions `WeierstrassCurve.goodReductionPrimes` and
`WeierstrassCurve.frobeniusAngle`, which read everything off the minimal equation over `ℚ_p`.

* At `5` the reduction has `7` affine points and the point at infinity, so `a₅ = 5 + 1 - 8 = -2`,
  `cos θ₅ = -1/√5` and the Frobenius root with nonnegative imaginary part is `-1 + 2i`.
* At `7` the reduction has `11` affine points and the point at infinity, so `a₇ = -4`,
  `cos θ₇ = -2/√7` and the root is `-2 + i√3`.
* In both cases the trace is negative, so the angle lies above `π/2`.

The angles are computed through `WeierstrassCurve.cos_frobeniusAngle_baseChange_of_not_dvd`, which
reads `a_p` off the integral equation modulo `p`, and the point counts modulo `p` are evaluated by
the kernel.

The second half treats the isomorphic equation `E' : y² = x³ - 625x + 15625`, obtained by
`x' = 25x`, `y' = 125y`. Its discriminant is `5¹² · (-368)`, and the reduction of the displayed
equation modulo `5` is the singular curve `y² = x³`. Its minimal equation over `ℚ_5` is that of
`E`, so `5` is still a good prime of `E'` and `E'` has the same angle there: testing the displayed
equation without minimizing would get both wrong.

## Main results

* `TauCeti.WorkedExamples.seven_mem_goodReductionPrimes_curveX3SubXAddOne`,
  `TauCeti.WorkedExamples.seven_notMem_goodReductionPrimes_curveX3SubXAddOne_six` and
  `TauCeti.WorkedExamples.twentyThree_notMem_goodReductionPrimes_curveX3SubXAddOne`: `7` is a good
  prime from the bound `7` on, and `23` is bad.
* `TauCeti.WorkedExamples.card_point_curveX3SubXAddOne_zmod_seven`: the reduction modulo `7` has
  `12` points.
* `TauCeti.WorkedExamples.cos_frobeniusAngle_curveX3SubXAddOne_five` and
  `TauCeti.WorkedExamples.cos_frobeniusAngle_curveX3SubXAddOne_seven`: `cos θ₅ = -1/√5` and
  `cos θ₇ = -2/√7`, so both angles exceed `π/2`
  (`TauCeti.WorkedExamples.pi_div_two_lt_frobeniusAngle_curveX3SubXAddOne_five` and `_seven`).
* `TauCeti.WorkedExamples.sqrt_mul_exp_frobeniusAngle_curveX3SubXAddOne_five` and `_seven`: the
  Frobenius roots `-1 + 2i` and `-2 + i√3`.
* `TauCeti.WorkedExamples.not_isElliptic_curveX3Sub625XAdd15625_zmod_five`,
  `TauCeti.WorkedExamples.five_mem_goodReductionPrimes_curveX3Sub625XAdd15625` and
  `TauCeti.WorkedExamples.frobeniusAngle_curveX3Sub625XAdd15625_five`: the displayed reduction of
  `E'` at `5` is singular, yet `5` is a good prime of `E'` with the angle of `E`.

## References

* K. S. Kedlaya, *Notes on the Sato–Tate conjecture*, §24.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.1.
-/

public section

open WeierstrassCurve

namespace TauCeti.WorkedExamples

private instance prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private instance elliptic_zmod_seven :
    (curveX3SubXAddOne.map (Int.castRingHom (ZMod 7))).IsElliptic := by
  rw [isElliptic_iff]
  decide

/-! ### The good prime `7` and the bad prime `23` -/

/-- `7` is a good prime of `y² = x³ - x + 1` up to the bound `7`. -/
theorem seven_mem_goodReductionPrimes_curveX3SubXAddOne :
    ⟨7, Nat.prime_seven⟩ ∈ (curveX3SubXAddOne.baseChange ℚ).goodReductionPrimes 7 :=
  mem_goodReductionPrimes _ |>.2
    ⟨le_rfl, hasGoodReductionAt_baseChange_of_not_dvd _ _ (by rw [Δ_curveX3SubXAddOne]; norm_num)⟩

/-- `7` is not among the good primes of `y² = x³ - x + 1` up to the bound `6`. -/
theorem seven_notMem_goodReductionPrimes_curveX3SubXAddOne_six :
    ⟨7, Nat.prime_seven⟩ ∉ (curveX3SubXAddOne.baseChange ℚ).goodReductionPrimes 6 :=
  fun h ↦ absurd ((mem_goodReductionPrimes _).1 h).1 (by decide)

/-- **`23` is a bad prime of `y² = x³ - x + 1`**, at every bound: `23` exactly divides the
discriminant `-368`, so the equation is minimal at `23` and its reduction there is singular. -/
theorem twentyThree_notMem_goodReductionPrimes_curveX3SubXAddOne (x : ℕ) :
    ⟨23, by norm_num⟩ ∉ (curveX3SubXAddOne.baseChange ℚ).goodReductionPrimes x :=
  fun h ↦ ((hasGoodReductionAt_baseChange_iff_not_dvd _ _
    (by rw [Δ_curveX3SubXAddOne]; norm_num)).1 ((mem_goodReductionPrimes _).1 h).2)
    (by rw [Δ_curveX3SubXAddOne]; norm_num)

/-! ### The point count modulo `7` -/

/-- The reduction of `y² = x³ - x + 1` modulo `7` has `12` points, including infinity. -/
theorem card_point_curveX3SubXAddOne_zmod_seven :
    Nat.card (curveX3SubXAddOne.map (Int.castRingHom (ZMod 7))).toAffine.Point = 12 := by
  rw [card_point_curveX3SubXAddOne_zmod]
  decide

/-! ### Frobenius angles and Frobenius roots -/

/-- **`cos θ₅ = -1/√5`** for `y² = x³ - x + 1`: the reduction modulo `5` has `8` points, so
`a₅ = 5 + 1 - 8 = -2` and `cos θ₅ = a₅ / (2√5)`. -/
theorem cos_frobeniusAngle_curveX3SubXAddOne_five :
    Real.cos ((curveX3SubXAddOne.baseChange ℚ).frobeniusAngle ⟨5, Nat.prime_five⟩) = -1 / √5 := by
  -- the count over `ZMod 5`, read at the prime `⟨5, _⟩ : Nat.Primes` whose value is `5`
  have hc : Nat.card (curveX3SubXAddOne.map
      (Int.castRingHom (ZMod (⟨5, Nat.prime_five⟩ : Nat.Primes)))).toAffine.Point = 8 :=
    card_point_curveX3SubXAddOne_zmod_five
  refine (cos_frobeniusAngle_baseChange_of_not_dvd _ _
    (by rw [Δ_curveX3SubXAddOne]; norm_num)).trans ?_
  rw [hc]
  have : (0 : ℝ) < √5 := by positivity
  field_simp
  norm_num

/-- **`cos θ₇ = -2/√7`** for `y² = x³ - x + 1`: the reduction modulo `7` has `12` points, so
`a₇ = 7 + 1 - 12 = -4` and `cos θ₇ = a₇ / (2√7)`. -/
theorem cos_frobeniusAngle_curveX3SubXAddOne_seven :
    Real.cos ((curveX3SubXAddOne.baseChange ℚ).frobeniusAngle ⟨7, Nat.prime_seven⟩) = -2 / √7 := by
  -- the count over `ZMod 7`, read at the prime `⟨7, _⟩ : Nat.Primes` whose value is `7`
  have hc : Nat.card (curveX3SubXAddOne.map
      (Int.castRingHom (ZMod (⟨7, Nat.prime_seven⟩ : Nat.Primes)))).toAffine.Point = 12 :=
    card_point_curveX3SubXAddOne_zmod_seven
  refine (cos_frobeniusAngle_baseChange_of_not_dvd _ _
    (by rw [Δ_curveX3SubXAddOne]; norm_num)).trans ?_
  rw [hc]
  have : (0 : ℝ) < √7 := by positivity
  field_simp
  norm_num

/-- The Frobenius angle of `y² = x³ - x + 1` at `5` lies above `π/2`, since `a₅ = -2 < 0`. -/
theorem pi_div_two_lt_frobeniusAngle_curveX3SubXAddOne_five :
    Real.pi / 2 < (curveX3SubXAddOne.baseChange ℚ).frobeniusAngle ⟨5, Nat.prime_five⟩ := by
  refine (Real.pi_div_two_lt_arccos.2 ?_).trans_eq
    (Real.arccos_cos (frobeniusAngle_nonneg _ _) (frobeniusAngle_le_pi _ _))
  rw [cos_frobeniusAngle_curveX3SubXAddOne_five]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- The Frobenius angle of `y² = x³ - x + 1` at `7` lies above `π/2`, since `a₇ = -4 < 0`. -/
theorem pi_div_two_lt_frobeniusAngle_curveX3SubXAddOne_seven :
    Real.pi / 2 < (curveX3SubXAddOne.baseChange ℚ).frobeniusAngle ⟨7, Nat.prime_seven⟩ := by
  refine (Real.pi_div_two_lt_arccos.2 ?_).trans_eq
    (Real.arccos_cos (frobeniusAngle_nonneg _ _) (frobeniusAngle_le_pi _ _))
  rw [cos_frobeniusAngle_curveX3SubXAddOne_seven]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- **The Frobenius root of `y² = x³ - x + 1` at `5` is `-1 + 2i`**: the root of
`X² + 2X + 5` with nonnegative imaginary part, of squared modulus `5`. -/
theorem sqrt_mul_exp_frobeniusAngle_curveX3SubXAddOne_five :
    (√5 : ℂ) * Complex.exp
      ((curveX3SubXAddOne.baseChange ℚ).frobeniusAngle ⟨5, Nat.prime_five⟩ * Complex.I) =
      -1 + 2 * Complex.I := by
  -- the count over `ZMod 5`, read at the prime `⟨5, _⟩ : Nat.Primes` whose value is `5`
  have hc : Nat.card (curveX3SubXAddOne.map
      (Int.castRingHom (ZMod (⟨5, Nat.prime_five⟩ : Nat.Primes)))).toAffine.Point = 8 :=
    card_point_curveX3SubXAddOne_zmod_five
  refine (sqrt_mul_exp_frobeniusAngle_baseChange_of_not_dvd _ ⟨5, Nat.prime_five⟩
    (by rw [Δ_curveX3SubXAddOne]; norm_num)).trans ?_
  rw [hc]
  have h16 : √16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h16]
  ring

/-- **The Frobenius root of `y² = x³ - x + 1` at `7` is `-2 + i√3`**: the root of
`X² + 4X + 7` with nonnegative imaginary part, of squared modulus `7`. -/
theorem sqrt_mul_exp_frobeniusAngle_curveX3SubXAddOne_seven :
    (√7 : ℂ) * Complex.exp
      ((curveX3SubXAddOne.baseChange ℚ).frobeniusAngle ⟨7, Nat.prime_seven⟩ * Complex.I) =
      -2 + √3 * Complex.I := by
  -- the count over `ZMod 7`, read at the prime `⟨7, _⟩ : Nat.Primes` whose value is `7`
  have hc : Nat.card (curveX3SubXAddOne.map
      (Int.castRingHom (ZMod (⟨7, Nat.prime_seven⟩ : Nat.Primes)))).toAffine.Point = 12 :=
    card_point_curveX3SubXAddOne_zmod_seven
  refine (sqrt_mul_exp_frobeniusAngle_baseChange_of_not_dvd _ ⟨7, Nat.prime_seven⟩
    (by rw [Δ_curveX3SubXAddOne]; norm_num)).trans ?_
  rw [hc]
  have h12 : √12 = 2 * √3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  norm_num [h12]
  ring

/-! ### The non-minimal equation `y² = x³ - 625x + 15625` -/

/-- The integral equation `y² = x³ - 625x + 15625`, the image of `y² = x³ - x + 1` under
`x' = 25x`, `y' = 125y`. It is not minimal at `5`. -/
abbrev curveX3Sub625XAdd15625 : WeierstrassCurve ℤ := ⟨0, 0, 0, -625, 15625⟩

/-- The discriminant of `y² = x³ - 625x + 15625` is `5¹²` times that of `y² = x³ - x + 1`. -/
theorem Δ_curveX3Sub625XAdd15625 : curveX3Sub625XAdd15625.Δ = 5 ^ 12 * (-368) := by
  norm_num [Δ, b₂, b₄, b₆, b₈]

/-- Over `ℚ`, `y² = x³ - 625x + 15625` is the change of variables of `y² = x³ - x + 1` with
scaling factor `u = 1/5`, which is `x' = 25x`, `y' = 125y`. -/
theorem baseChange_curveX3Sub625XAdd15625 :
    curveX3Sub625XAdd15625.baseChange ℚ =
      (⟨(Units.mk0 5 (by norm_num))⁻¹, 0, 0, 0⟩ : VariableChange ℚ) •
        curveX3SubXAddOne.baseChange ℚ := by
  ext <;> simp [baseChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆] <;> norm_num

/-- **The displayed reduction of `y² = x³ - 625x + 15625` modulo `5` is singular**: it is
`y² = x³`, whose discriminant vanishes. -/
theorem not_isElliptic_curveX3Sub625XAdd15625_zmod_five :
    ¬ (curveX3Sub625XAdd15625.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]
  decide

/-- **`5` is nevertheless a good prime of `y² = x³ - 625x + 15625`**: good reduction is tested
on the minimal equation over `ℚ_5`, which is that of the isomorphic curve `y² = x³ - x + 1`. -/
theorem five_mem_goodReductionPrimes_curveX3Sub625XAdd15625 :
    ⟨5, Nat.prime_five⟩ ∈ (curveX3Sub625XAdd15625.baseChange ℚ).goodReductionPrimes 5 := by
  rw [baseChange_curveX3Sub625XAdd15625, goodReductionPrimes_smul]
  exact mem_goodReductionPrimes _ |>.2
    ⟨le_rfl, hasGoodReductionAt_baseChange_of_not_dvd _ _ (by rw [Δ_curveX3SubXAddOne]; norm_num)⟩

/-- **`y² = x³ - 625x + 15625` has the Frobenius angle of `y² = x³ - x + 1` at `5`**, so its
cosine is `-1/√5`, although its displayed reduction modulo `5` is singular. -/
theorem frobeniusAngle_curveX3Sub625XAdd15625_five :
    (curveX3Sub625XAdd15625.baseChange ℚ).frobeniusAngle ⟨5, Nat.prime_five⟩ =
      (curveX3SubXAddOne.baseChange ℚ).frobeniusAngle ⟨5, Nat.prime_five⟩ := by
  rw [baseChange_curveX3Sub625XAdd15625]
  exact frobeniusAngle_smul _ _ _

end TauCeti.WorkedExamples
