/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.NumberTheory.EulerPolynomials.Basic
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# The Euler polynomials are not orthogonal

Monic orthogonal polynomials satisfy a three-term recurrence
`p_{n+2} = (X - α_{n+1}) p_{n+1} - β_{n+1} p_n`. The Euler polynomials `Eₙ` do not: the relation

`E₄ = E₁ E₃ - (3/4) E₂ + 1/8`

has a nonzero constant left over. As `E₃`, `E₂` and `1` are linearly independent, this excludes
every three-term recurrence, with coefficients in any nontrivial commutative `ℚ`-algebra. It also
excludes orthogonality with respect to a measure directly: since `E₀ = 1`, the products `E₀ E₄`,
`E₁ E₃` and `E₀ E₂` would all have integral `0`, and so would the constant `1/8`.

## Main statements

* `Polynomial.euler_four_eq_euler_one_mul_euler_three_sub_add`: the relation above.
* `Polynomial.not_exists_monicThreeTerm_euler`: over a nontrivial commutative `ℚ`-algebra, the
  Euler polynomials of degree at most `4` satisfy no monic three-term recurrence.
* `Polynomial.not_isOrthogonal_euler_of_ne_zero`: the Euler polynomials are not orthogonal for any
  nonzero finite measure on `ℝ` with finite fourth moment.
* `Polynomial.not_isOrthogonal_euler`: they are not orthogonal for any orthogonality measure.
-/

public section

open MeasureTheory TauCeti TauCeti.OrthogonalPolynomials

namespace Polynomial

/-- The relation `E₄ = E₁ E₃ - (3/4) E₂ + 1/8`. The constant `1/8`, left over after subtracting the
recurrence terms `E₁ E₃` and `-(3/4) E₂` from `E₄`, is the obstruction to a three-term recurrence
and to orthogonality. -/
theorem euler_four_eq_euler_one_mul_euler_three_sub_add :
    euler 4 = euler 1 * euler 3 - C (3 / 4) * euler 2 + C (1 / 8) := by
  refine Polynomial.funext fun x => ?_
  simp only [euler_one, euler_two, euler_three, euler_four, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_C, eval_ofNat]
  ring

/-- Over a nontrivial commutative `ℚ`-algebra `R`, the Euler polynomials satisfy no monic
three-term recurrence `p_{n+2} = (X - α_{n+1}) p_{n+1} - β_{n+1} p_n`, not even through degree
`4`. -/
theorem not_exists_monicThreeTerm_euler {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    ¬ ∃ α β : ℕ → R, ∀ n ≤ 4, (euler n).map (algebraMap ℚ R) = monicThreeTerm α β n := by
  rintro ⟨α, β, h⟩
  have hrec := h 4 le_rfl
  rw [monicThreeTerm_add_two, ← h 3 (by omega), ← h 2 (by omega)] at hrec
  -- `E₂` and `E₄` vanish at `0` and at `1`, while `E₃(0) = 1/4 = -E₃(1)`.
  have h0 := congrArg (eval 0) hrec
  have h1 := congrArg (eval 1) hrec
  have e20 : (euler 2).eval 0 = 0 := by simp [euler_two]
  have e21 : (euler 2).eval 1 = 0 := by simp [euler_two]
  have e30 : (euler 3).eval 0 = 1 / 4 := by norm_num [euler_three]
  have e31 : (euler 3).eval 1 = -(1 / 4) := by norm_num [euler_three]
  have e40 : (euler 4).eval 0 = 0 := by simp [euler_four]
  have e41 : (euler 4).eval 1 = 0 := by norm_num [euler_four]
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_zero_map, eval_one_map, e20, e21, e30, e31,
    e40, e41, map_zero, map_neg] at h0 h1
  have hzero : algebraMap ℚ R (1 / 4) = 0 := by linear_combination h0 + h1
  simpa using (algebraMap ℚ R).injective (hzero.trans (map_zero _).symm)

/-- The Euler polynomials are not orthogonal for any nonzero finite measure on `ℝ` with finite
fourth moment. -/
theorem not_isOrthogonal_euler_of_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (h4 : Integrable (fun x : ℝ => x ^ 4) μ) :
    ¬ IsOrthogonal μ (fun n => (euler n).map (algebraMap ℚ ℝ)) := by
  intro h
  let e (n : ℕ) (x : ℝ) : ℝ := ((euler n).map (algebraMap ℚ ℝ)).eval x
  have hint (m n : ℕ) (hmn : m + n < 5) : Integrable (fun x => e m x * e n x) μ := by
    simp only [e, ← eval_mul]
    refine integrable_eval_of_degree_lt (g := id) (N := 5)
      (fun k hk => integrable_pow_of_integrable_pow_two_mul (k := 2) (by omega) h4) ?_
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
    simpa using hmn
  have horth (m n : ℕ) (hmn : m ≠ n) : ∫ x, e m x * e n x ∂μ = 0 :=
    (pairing_def μ _ _).symm.trans (h.pairing_eq_zero m n hmn)
  -- `E₄ = E₁ E₃ - (3/4) E₂ + 1/8`, solved for the constant, with `E₀ = 1` inserted.
  have hrel (x : ℝ) : 1 / 8 = e 0 x * e 4 x - e 1 x * e 3 x + 3 / 4 * (e 0 x * e 2 x) := by
    simp [e, euler_four_eq_euler_one_mul_euler_three_sub_add, -euler_one]
    ring
  have hsub : Integrable (fun x => e 0 x * e 4 x - e 1 x * e 3 x) μ :=
    (hint 0 4 (by omega)).sub (hint 1 3 (by omega))
  have key : ∫ _, (1 / 8 : ℝ) ∂μ = 0 := by
    rw [integral_congr_ae (.of_forall hrel), integral_add hsub
      ((hint 0 2 (by omega)).const_mul _), integral_sub (hint 0 4 (by omega))
      (hint 1 3 (by omega)), integral_const_mul, horth 0 4 (by decide), horth 1 3 (by decide),
      horth 0 2 (by decide)]
    simp
  rw [integral_const, smul_eq_mul, mul_eq_zero, measureReal_eq_zero_iff,
    Measure.measure_univ_eq_zero] at key
  exact key.elim hμ (by norm_num)

/-- **The Euler polynomials are not orthogonal** for any orthogonality measure on `ℝ`. -/
theorem not_isOrthogonal_euler :
    ¬ ∃ μ : Measure ℝ, IsOrthogonalityMeasure μ ∧
      IsOrthogonal μ (fun n => (euler n).map (algebraMap ℚ ℝ)) := by
  rintro ⟨μ, hμ, h⟩
  have := hμ.isFiniteMeasure
  refine not_isOrthogonal_euler_of_ne_zero ?_ (hμ.integrable_pow 4) h
  rintro rfl
  simpa using hμ.support_infinite

end Polynomial
