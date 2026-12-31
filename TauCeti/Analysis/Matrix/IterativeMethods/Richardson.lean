/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.EnergyNorm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Ring.Commute
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order

/-!
# The smoothing function of Richardson's iteration

Hackbusch's smoothing function is `η₀(ν) = ν ^ ν / (ν + 1) ^ (ν + 1)`, with `η₀(0) = 1`. It is
the maximum of `x (1 - x) ^ ν` over `0 ≤ x ≤ 1`, attained at `x = 1 / (ν + 1)`, and it bounds
the norm of `X (I - X) ^ ν` for every `X` with `0 ≤ X ≤ I`. With `X = Λ⁻¹ A` for a positive
semidefinite matrix `A` and a bound `Λ ≥ ‖A‖`, `I - X` is the iteration matrix of Richardson's
iteration with damping `Λ⁻¹`, so this bound is the smoothing estimate
`‖A (I - Λ⁻¹ A) ^ ν‖ ≤ η₀(ν) Λ` of multigrid theory; the sharpest choice is `Λ = ‖A‖`.

The operator bound is proved for an element `a` of a normed algebra with an isometric continuous
functional calculus for self-adjoint elements, such as a C⋆-algebra, through `‖f(a)‖ ≤ sup |f|`
on the spectrum of `a`; matrices with the `ℓ²` operator norm are a special case.

## Main declarations

* `TauCeti.richardsonEta ν`: the smoothing function `η₀(ν) = ν ^ ν / (ν + 1) ^ (ν + 1)`.
* `TauCeti.isGreatest_richardsonEta`: `η₀(ν)` is the greatest value of `x (1 - x) ^ ν` on
  `[0, 1]`.
* `TauCeti.mul_richardsonEta_lt_one`: `c η₀(ν) < 1` for `ν ≥ 1` and `c ≤ 1 + ν`.
* `TauCeti.tendsto_richardsonEta`: `η₀(ν) → 0` as `ν → ∞`.
* `TauCeti.exists_abs_richardsonEta_sub_le`: `η₀(ν) = 1 / (e ν) + O(ν⁻²)`.
* `TauCeti.norm_mul_one_sub_pow_le_of_le`: if `0 ≤ a ≤ Γ • 1`, then
  `‖a (1 - a) ^ ν‖ ≤ max (η₀(ν), Γ |1 - Γ| ^ ν)`.
* `TauCeti.norm_mul_one_sub_pow_le`: if `0 ≤ a ≤ 1`, then `‖a (1 - a) ^ ν‖ ≤ η₀(ν)`.
* `Matrix.PosSemidef.norm_mul_one_sub_pow_le`: if `X` and `I - X` are positive semidefinite, then
  the `ℓ²` operator norm of `X (I - X) ^ ν` is at most `η₀(ν)`.
* `Matrix.PosSemidef.posSemidef_inv_smul_and_one_sub`: if `‖A‖ ≤ Λ`, then `0 ≤ Λ⁻¹ A ≤ I`
  for positive semidefinite `A`.
* `Matrix.PosDef.energyOpNorm_one_sub_inv_smul_pow_le_one`: if `‖A‖ ≤ Λ`, every power of
  `I - Λ⁻¹ A` is nonexpansive in the energy norm of the positive definite matrix `A`.
* `Matrix.PosSemidef.norm_mul_one_sub_inv_smul_pow_le`: the smoothing estimate
  `‖A (I - Λ⁻¹ A) ^ ν‖ ≤ η₀(ν) Λ` for a positive semidefinite matrix `A` and `‖A‖ ≤ Λ`.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: (11.56) and Lemma 11.23(a,b), p. 294, and
  Theorem 11.27, p. 294, for the smoothing estimate; Lemma 11.48, p. 307, for the polynomial
  bound with a general upper spectral bound.
-/

public section

open Filter Topology

namespace TauCeti

/-- Hackbusch's smoothing function `η₀(ν) = ν ^ ν / (ν + 1) ^ (ν + 1)`, with `η₀(0) = 1`. -/
noncomputable def richardsonEta (ν : ℕ) : ℝ :=
  (ν : ℝ) ^ ν / ((ν : ℝ) + 1) ^ (ν + 1)

/-- The defining closed formula `η₀(ν) = ν ^ ν / (ν + 1) ^ (ν + 1)`. -/
theorem richardsonEta_def (ν : ℕ) :
    richardsonEta ν = (ν : ℝ) ^ ν / ((ν : ℝ) + 1) ^ (ν + 1) := by
  rw [richardsonEta]

@[simp]
theorem richardsonEta_zero : richardsonEta 0 = 1 := by
  simp [richardsonEta]

/-- `η₀(ν)` is positive for every `ν`. -/
theorem richardsonEta_pos (ν : ℕ) : 0 < richardsonEta ν := by
  rcases ν.eq_zero_or_pos with rfl | hν
  · simp
  · exact div_pos (pow_pos (Nat.cast_pos.2 hν) ν) (by positivity)

/-- `η₀(ν)` is the value of `x (1 - x) ^ ν` at `x = 1 / (ν + 1)`. -/
theorem richardsonEta_eq_inv_mul_one_sub_inv_pow (ν : ℕ) :
    richardsonEta ν = ((ν : ℝ) + 1)⁻¹ * (1 - ((ν : ℝ) + 1)⁻¹) ^ ν := by
  have hν : (ν : ℝ) + 1 ≠ 0 := by positivity
  have h : 1 - ((ν : ℝ) + 1)⁻¹ = ν / (ν + 1) := by field_simp; ring
  rw [richardsonEta, h, div_pow, pow_succ]
  field_simp

/-- For every real `x ≤ 1`, `x (1 - x) ^ ν ≤ η₀(ν)` (Hackbusch, Lemma 11.23(a), scalar case,
where `0 ≤ x` is assumed; for `x < 0` the left side is negative). -/
theorem mul_one_sub_pow_le_richardsonEta {x : ℝ} (h1 : x ≤ 1) (ν : ℕ) :
    x * (1 - x) ^ ν ≤ richardsonEta ν := by
  rcases ν.eq_zero_or_pos with rfl | hν
  · simpa using h1
  -- Both factors are bounded through `t ≤ exp (t - 1)`; the exponents cancel in the product.
  have hn : (0 : ℝ) < ν := Nat.cast_pos.2 hν
  have hx : ((ν : ℝ) + 1) * x ≤ Real.exp ((ν + 1) * x - 1) := by
    simpa using Real.add_one_le_exp (((ν : ℝ) + 1) * x - 1)
  have hy : ((ν : ℝ) + 1) * (1 - x) ≤ ν * Real.exp ((ν + 1) * (1 - x) / ν - 1) := by
    have := Real.add_one_le_exp (((ν : ℝ) + 1) * (1 - x) / ν - 1)
    rw [sub_add_cancel, div_le_iff₀ hn] at this
    linarith
  have hyν : (((ν : ℝ) + 1) * (1 - x)) ^ ν ≤ (ν : ℝ) ^ ν * Real.exp ((ν + 1) * (1 - x) - ν) :=
    calc (((ν : ℝ) + 1) * (1 - x)) ^ ν ≤ (ν * Real.exp ((ν + 1) * (1 - x) / ν - 1)) ^ ν :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.2 h1)) hy ν
      _ = (ν : ℝ) ^ ν * Real.exp ((ν + 1) * (1 - x) - ν) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 2
        field_simp
  rw [richardsonEta, le_div_iff₀ (by positivity)]
  calc x * (1 - x) ^ ν * ((ν : ℝ) + 1) ^ (ν + 1) = (ν + 1) * x * ((ν + 1) * (1 - x)) ^ ν := by
        rw [mul_pow, pow_succ]
        ring
    _ ≤ Real.exp ((ν + 1) * x - 1) * ((ν : ℝ) ^ ν * Real.exp ((ν + 1) * (1 - x) - ν)) :=
        mul_le_mul hx hyν (by positivity) (by positivity)
    _ = (ν : ℝ) ^ ν := by
        have hsum : ((ν : ℝ) + 1) * x - 1 + ((ν + 1) * (1 - x) - ν) = 0 := by ring
        rw [mul_left_comm, ← Real.exp_add, hsum, Real.exp_zero, mul_one]

/-- `η₀(ν)` is the greatest value of `x (1 - x) ^ ν` on `[0, 1]` (Hackbusch, Lemma 11.23(a),
scalar case, with its maximiser `x = 1 / (ν + 1)`). -/
theorem isGreatest_richardsonEta (ν : ℕ) :
    IsGreatest ((fun x : ℝ ↦ x * (1 - x) ^ ν) '' Set.Icc 0 1) (richardsonEta ν) := by
  refine ⟨⟨((ν : ℝ) + 1)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩,
    (richardsonEta_eq_inv_mul_one_sub_inv_pow ν).symm⟩, ?_⟩
  rintro _ ⟨x, ⟨-, h1⟩, rfl⟩
  exact mul_one_sub_pow_le_richardsonEta h1 ν

/-- `η₀(ν) ≤ 1 / (ν + 1)`. -/
theorem richardsonEta_le_inv (ν : ℕ) : richardsonEta ν ≤ ((ν : ℝ) + 1)⁻¹ := by
  have h : ((ν : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  rw [richardsonEta_eq_inv_mul_one_sub_inv_pow]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (sub_nonneg.2 h) (sub_le_self _ (by positivity)))

/-- For `ν ≥ 1` and `c ≤ 1 + ν`, `c η₀(ν) < 1`, since `(1 + ν) η₀(ν) = (ν / (ν + 1)) ^ ν`. -/
theorem mul_richardsonEta_lt_one {c : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hc : c ≤ 1 + ν) :
    c * richardsonEta ν < 1 := by
  have hinv : ((ν : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  calc c * richardsonEta ν ≤ ((ν : ℝ) + 1) * richardsonEta ν := by
        rw [add_comm] at hc
        exact mul_le_mul_of_nonneg_right hc (richardsonEta_pos ν).le
    _ = (1 - ((ν : ℝ) + 1)⁻¹) ^ ν := by
        rw [richardsonEta_eq_inv_mul_one_sub_inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
    _ < 1 := pow_lt_one₀ (sub_nonneg.2 hinv) (sub_lt_self _ (by positivity)) (by omega)

/-- `η₀(ν)` tends to `0` as `ν → ∞`. -/
theorem tendsto_richardsonEta : Tendsto richardsonEta atTop (𝓝 0) :=
  squeeze_zero (fun ν ↦ (richardsonEta_pos ν).le) richardsonEta_le_inv
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- For every natural number `ν`, the smoothing function is at least `1 / (e (ν + 1))`. -/
theorem inv_exp_one_div_add_one_le_richardsonEta (ν : ℕ) :
    (Real.exp 1)⁻¹ / ((ν : ℝ) + 1) ≤ richardsonEta ν := by
  rcases ν.eq_zero_or_pos with rfl | hν
  · simpa using inv_le_one_of_one_le₀ (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1))
  have hn : (0 : ℝ) < ν := Nat.cast_pos.2 hν
  have hb : 1 + (ν : ℝ)⁻¹ = ((ν : ℝ) + 1) / ν := by field_simp [hn.ne']
  calc
    (Real.exp 1)⁻¹ / ((ν : ℝ) + 1) ≤
        ((1 + (ν : ℝ)⁻¹) ^ ν)⁻¹ / ((ν : ℝ) + 1) := by
      gcongr
      exact Real.one_add_inv_pow_le_exp
    _ = richardsonEta ν := by
      rw [hb, richardsonEta_def]
      simp only [div_pow, inv_div, pow_succ]
      field_simp

/-- For every positive natural number `ν`, the smoothing function is at most `1 / (e ν)`. -/
theorem richardsonEta_le_one_div_exp_mul {ν : ℕ} (hν : 1 ≤ ν) :
    richardsonEta ν ≤ 1 / (Real.exp 1 * ν) := by
  have hn : (0 : ℝ) < ν := Nat.cast_pos.2 (by omega)
  have hb : 1 - 1 / ((ν : ℝ) + 1) = (ν : ℝ) / (ν + 1) := by field_simp; ring
  have h := Real.one_sub_div_pow_le_exp_neg (n := ν + 1) (t := 1) (by simp)
  rw [Nat.cast_succ, hb, div_pow, Real.exp_neg] at h
  calc
    richardsonEta ν ≤ (Real.exp 1)⁻¹ / ν := by
      rw [le_div_iff₀ hn, richardsonEta_def, div_mul_eq_mul_div, ← pow_succ]
      exact h
    _ = 1 / (Real.exp 1 * ν) := by ring

/-- For positive `ν`, the error in approximating `η₀(ν)` by `1 / (e ν)` is at most
`1 / (e ν²)`. -/
theorem abs_richardsonEta_sub_le {ν : ℕ} (hν : 1 ≤ ν) :
    |richardsonEta ν - 1 / (Real.exp 1 * ν)| ≤ (Real.exp 1)⁻¹ / (ν : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < ν := Nat.cast_pos.2 (by omega)
  rw [abs_of_nonpos (sub_nonpos.2 (richardsonEta_le_one_div_exp_mul hν)), neg_sub]
  calc
    1 / (Real.exp 1 * ν) - richardsonEta ν ≤
        1 / (Real.exp 1 * ν) - (Real.exp 1)⁻¹ / ((ν : ℝ) + 1) :=
      sub_le_sub_left (inv_exp_one_div_add_one_le_richardsonEta ν) _
    _ = (Real.exp 1)⁻¹ / ((ν : ℝ) * (ν + 1)) := by field_simp; ring
    _ ≤ (Real.exp 1)⁻¹ / (ν : ℝ) ^ 2 := by
      gcongr
      nlinarith

/-- **Richardson asymptotics** (Hackbusch, Lemma 11.23(b)):
`η₀(ν) = 1 / (e ν) + O(ν⁻²)`, with a uniform bound for every positive natural number `ν`. -/
theorem exists_abs_richardsonEta_sub_le :
    ∃ C : ℝ, ∀ ν : ℕ, 1 ≤ ν → |richardsonEta ν - 1 / (Real.exp 1 * ν)| ≤ C / (ν : ℝ) ^ 2 :=
  ⟨(Real.exp 1)⁻¹, fun _ hν ↦ abs_richardsonEta_sub_le hν⟩

/-- On the interval `[0, Γ]`, the absolute value of the Richardson polynomial is bounded by
the larger of its maximum on `[0, 1]` and its absolute value at `Γ`. -/
theorem abs_mul_one_sub_pow_le {x Γ : ℝ} (hx : 0 ≤ x) (hΓ : x ≤ Γ) (ν : ℕ) :
    |x * (1 - x) ^ ν| ≤ max (richardsonEta ν) (Γ * |1 - Γ| ^ ν) := by
  by_cases h : x ≤ 1
  · rw [abs_of_nonneg (mul_nonneg hx (pow_nonneg (sub_nonneg.2 h) ν))]
    exact (mul_one_sub_pow_le_richardsonEta h ν).trans (le_max_left _ _)
  · have hx1 : 1 ≤ x := le_of_not_ge h
    simp only [abs_mul, abs_of_nonneg hx, abs_pow, abs_of_nonpos (sub_nonpos.2 hx1),
      abs_of_nonpos (sub_nonpos.2 (hx1.trans hΓ))]
    exact (mul_le_mul hΓ (pow_le_pow_left₀ (by linarith) (by linarith) ν)
      (pow_nonneg (by linarith) ν) (hx.trans hΓ)).trans (le_max_right _ _)

/-- For a nonnegative element bounded above by `Γ • 1` in a real normed star algebra with
isometric continuous functional calculus, the Richardson polynomial is bounded in norm by
the larger of `η₀(ν)` and `Γ |1 - Γ| ^ ν`. -/
theorem norm_mul_one_sub_pow_le_of_le {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [PartialOrder A] [StarOrderedRing A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [NonnegSpectrumClass ℝ A] {a : A} {Γ : ℝ} (h0 : 0 ≤ a) (hΓ : a ≤ algebraMap ℝ A Γ)
    (ν : ℕ) :
    ‖a * (1 - a) ^ ν‖ ≤ max (richardsonEta ν) (Γ * |1 - Γ| ^ ν) := by
  have ha : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg h0
  have hΓ' := (le_algebraMap_iff_spectrum_le (r := Γ) ha).1 hΓ
  have hcfc := cfc_polynomial (Polynomial.X * (1 - Polynomial.X) ^ ν : Polynomial ℝ) a
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at hcfc
  rw [← hcfc]
  refine norm_cfc_le ((richardsonEta_pos ν).le.trans (le_max_left _ _)) fun x hx ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_mul_one_sub_pow_le (spectrum_nonneg_of_nonneg h0 hx) (hΓ' x hx) ν

/-- **The matrix polynomial bound** (Hackbusch, Lemma 11.23(a)), for an element `a` of a normed
algebra with an isometric continuous functional calculus for self-adjoint elements, such as a
C⋆-algebra: if `0 ≤ a ≤ 1`, then `‖a (1 - a) ^ ν‖ ≤ η₀(ν)`. -/
theorem norm_mul_one_sub_pow_le {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [PartialOrder A] [StarOrderedRing A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [NonnegSpectrumClass ℝ A] {a : A} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ν : ℕ) :
    ‖a * (1 - a) ^ ν‖ ≤ richardsonEta ν := by
  have h := norm_mul_one_sub_pow_le_of_le h0 (Γ := 1) (by simpa using h1) ν
  cases ν with
  | zero => simpa using h
  | succ ν => simpa [max_eq_left (richardsonEta_pos (ν + 1)).le] using h

end TauCeti

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- **The matrix polynomial bound** (Hackbusch, Lemma 11.23(a)): if `X` and `I - X` are positive
semidefinite, then the `ℓ²` operator norm of `X (I - X) ^ ν` is at most `η₀(ν)`. -/
theorem Matrix.PosSemidef.norm_mul_one_sub_pow_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {X : Matrix n n 𝕜} (h0 : X.PosSemidef) (h1 : (1 - X).PosSemidef) (ν : ℕ) :
    ‖X * (1 - X) ^ ν‖ ≤ TauCeti.richardsonEta ν := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.norm_mul_one_sub_pow_le (Matrix.nonneg_iff_posSemidef.2 h0) (Matrix.le_iff.2 h1) ν

/-- For positive semidefinite `A` and `‖A‖ ≤ Λ`, both the normalized matrix `Λ⁻¹ A` and
the Richardson iteration matrix `I - Λ⁻¹ A` are positive semidefinite. -/
theorem Matrix.PosSemidef.posSemidef_inv_smul_and_one_sub {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {Λ : ℝ} (hΛ : ‖A‖ ≤ Λ) :
    (Λ⁻¹ • A).PosSemidef ∧ (1 - Λ⁻¹ • A).PosSemidef := by
  let : NormedSpace ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedSpaceReal
  have hΛ0 := (norm_nonneg _).trans hΛ
  have hX := hA.smul (inv_nonneg.2 hΛ0)
  have hnorm : ‖Λ⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.2 hΛ0)]
    exact inv_mul_le_one_of_le₀ hΛ hΛ0
  exact ⟨hX, Matrix.le_iff.1 (by simpa only [one_smul] using
    hX.isHermitian.le_smul_one_of_l2_opNorm_le hnorm)⟩

/-- For positive definite `A` and `‖A‖ ≤ Λ`, every power of the Richardson iteration matrix
`I - Λ⁻¹ A` has energy operator norm at most `1` with respect to `A`. -/
theorem Matrix.PosDef.energyOpNorm_one_sub_inv_smul_pow_le_one {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) {Λ : ℝ} (hΛ : ‖A‖ ≤ Λ)
    (m : ℕ) : Matrix.energyOpNorm A ((1 - Λ⁻¹ • A) ^ m) ≤ 1 := by
  obtain ⟨hY, hS0⟩ := hA.posSemidef.posSemidef_inv_smul_and_one_sub hΛ
  have hS1 : ‖1 - Λ⁻¹ • A‖ ≤ 1 :=
    (hS0.l2_opNorm_le_iff zero_le_one).2 (by simpa only [one_smul, sub_sub_cancel] using hY)
  rw [hA.energyOpNorm_eq_l2_opNorm_of_commute (((Commute.refl _).one_sub_smul_right _).pow_right m)]
  exact (Matrix.l2_opNorm_pow_le _ m).trans (pow_le_one₀ (norm_nonneg _) hS1)

/-- **Richardson smoothing for one matrix** (Hackbusch, Theorem 11.27, where `Λ = ‖A‖`): for a
positive semidefinite matrix `A` and an upper bound `Λ` of its `ℓ²` operator norm, the `ℓ²`
operator norm of `A (I - Λ⁻¹ A) ^ ν` is at most `η₀(ν) Λ`. -/
theorem Matrix.PosSemidef.norm_mul_one_sub_inv_smul_pow_le {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {Λ : ℝ} (hΛ : ‖A‖ ≤ Λ)
    (ν : ℕ) : ‖A * (1 - Λ⁻¹ • A) ^ ν‖ ≤ TauCeti.richardsonEta ν * Λ := by
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  rcases hΛ0.eq_or_lt with rfl | hpos
  · simp [norm_le_zero_iff.1 hΛ]
  -- With `X = Λ⁻¹ A`, `0 ≤ X ≤ I` and `A = Λ X`.
  set X : Matrix n n 𝕜 := Λ⁻¹ • A
  have hAX : A = Λ • X := by rw [smul_inv_smul₀ hpos.ne']
  obtain ⟨hX0, hX1⟩ := hA.posSemidef_inv_smul_and_one_sub hΛ
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  calc ‖A * (1 - X) ^ ν‖ = Λ * ‖X * (1 - X) ^ ν‖ := by
        nth_rw 1 [hAX]
        rw [Matrix.smul_mul, norm_smul, Real.norm_of_nonneg hΛ0]
    _ ≤ Λ * TauCeti.richardsonEta ν := by gcongr; exact hX0.norm_mul_one_sub_pow_le hX1 ν
    _ = TauCeti.richardsonEta ν * Λ := mul_comm _ _
