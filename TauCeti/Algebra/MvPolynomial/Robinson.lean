/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.Order.Ring.SchurInequality
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# Robinson's form is not a sum of squares

Robinson's form
`R(x, y, z) = x⁶ + y⁶ + z⁶ − (x⁴y² + x²y⁴ + x⁴z² + x²z⁴ + y⁴z² + y²z⁴) + 3x²y²z²`
(`TauCeti.robinson`) is a form of degree `6` in three variables. It is nonnegative over every
linearly ordered commutative ring, such as `ℝ` (`TauCeti.eval_robinson_nonneg`): with `u = x²`,
`v = y²`, `w = z²` it is Schur's expression
`u (u − v)(u − w) + v (v − u)(v − w) + w (w − u)(w − v)`. But it is not a sum of squares of
polynomials (`TauCeti.not_isSumSq_robinson`).

The proof follows Robinson. `R` vanishes on the ten points
`(1, ±1, ±1)`, `(1, ±1, 0)`, `(1, 0, ±1)` and `(0, 1, ±1)`. If `R = ∑ₖ qₖ²`, every `qₖ` is a form
of degree `3`, since `R` is a form of degree `6`
(`MvPolynomial.isHomogeneous_of_isHomogeneous_sum_sq`), and every `qₖ` vanishes at the ten points,
since a sum of squares vanishes only where each square does. The values of the ten cubic monomials
at the ten points form a nonsingular matrix, so every `qₖ` is `0`, and then so is `R`, which is
false. The argument works over every nontrivial formally real coefficient ring, such as `ℚ` or `ℝ`.

## Main definitions

* `TauCeti.robinson R`: Robinson's form in `MvPolynomial (Fin 3) R`.

## Main results

* `TauCeti.isHomogeneous_robinson`: Robinson's form is a form of degree `6`.
* `TauCeti.eval_robinson_nonneg`: Robinson's form is nonnegative.
* `TauCeti.not_isSumSq_robinson`: Robinson's form is not a sum of squares.

## References

* R. M. Robinson, *Some definite polynomials which are not sums of squares of real polynomials*,
  in *Selected questions of algebra and logic*, Nauka, Novosibirsk, 1973, 264–282.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §4b.
-/

public section

open MvPolynomial Finsupp

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- Robinson's form
`x⁶ + y⁶ + z⁶ − (x⁴y² + x²y⁴ + x⁴z² + x²z⁴ + y⁴z² + y²z⁴) + 3x²y²z²`, in the variables `x = X 0`,
`y = X 1` and `z = X 2`. -/
noncomputable def robinson : MvPolynomial (Fin 3) R :=
  X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 - (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
    X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) + 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

theorem robinson_def : robinson R =
    X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 - (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
      X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
      3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := (rfl)

@[simp]
theorem eval_robinson (x : Fin 3 → R) :
    eval x (robinson R) = x 0 ^ 6 + x 1 ^ 6 + x 2 ^ 6 - (x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 +
      x 0 ^ 4 * x 2 ^ 2 + x 0 ^ 2 * x 2 ^ 4 + x 1 ^ 4 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 4) +
      3 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 := by
  simp [robinson]

/-- Robinson's form is a form of degree `6`. -/
theorem isHomogeneous_robinson : (robinson R).IsHomogeneous 6 := by
  have h (a b c : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) R).IsHomogeneous
      (a + b + c) :=
    ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _)
  convert ((((h 6 0 0).add (h 0 6 0)).add (h 0 0 6)).sub
    ((((((h 4 2 0).add (h 2 4 0)).add (h 4 0 2)).add (h 2 0 4)).add (h 0 4 2)).add
      (h 0 2 4))).add ((h 2 2 2).C_mul 3) using 1
  simp only [robinson, pow_zero, mul_one, one_mul, map_ofNat]
  ring

variable {R}

/-- **Robinson's form is nonnegative.** With `u = x²`, `v = y²`, `w = z²` it is
`u (u − v)(u − w) + v (v − u)(v − w) + w (w − u)(w − v)`, which is nonnegative by Schur's
inequality. -/
theorem eval_robinson_nonneg [LinearOrder R] [IsStrictOrderedRing R] (x : Fin 3 → R) :
    0 ≤ eval x (robinson R) := by
  refine (schur_inequality_pow (sq_nonneg (x 0)) (sq_nonneg (x 1)) (sq_nonneg (x 2)) 1).trans_eq ?_
  rw [eval_robinson]
  ring

/-- A form of degree `3` in three variables is a combination of the ten cubic monomials. -/
private theorem exists_eq_of_isHomogeneous_three {q : MvPolynomial (Fin 3) R}
    (hq : q.IsHomogeneous 3) :
    ∃ c : ℕ → ℕ → ℕ → R, q = C (c 3 0 0) * X 0 ^ 3 + C (c 0 3 0) * X 1 ^ 3 +
      C (c 0 0 3) * X 2 ^ 3 + C (c 2 1 0) * X 0 ^ 2 * X 1 + C (c 2 0 1) * X 0 ^ 2 * X 2 +
      C (c 1 2 0) * X 0 * X 1 ^ 2 + C (c 0 2 1) * X 1 ^ 2 * X 2 + C (c 1 0 2) * X 0 * X 2 ^ 2 +
      C (c 0 1 2) * X 1 * X 2 ^ 2 + C (c 1 1 1) * X 0 * X 1 * X 2 := by
  classical
  refine ⟨fun a b c ↦ q.coeff (single 0 a + single 1 b + single 2 c), ?_⟩
  set T : Finset (ℕ × ℕ × ℕ) := {(3, 0, 0), (0, 3, 0), (0, 0, 3), (2, 1, 0), (2, 0, 1), (1, 2, 0),
    (0, 2, 1), (1, 0, 2), (0, 1, 2), (1, 1, 1)}
  set e : ℕ × ℕ × ℕ → (Fin 3 →₀ ℕ) := fun p ↦ single 0 p.1 + single 1 p.2.1 + single 2 p.2.2
  have he : Set.InjOn e T := by
    rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ - h
    have h₀ := congr($h 0)
    have h₁ := congr($h 1)
    have h₂ := congr($h 2)
    simp [e] at h₀ h₁ h₂
    simp [h₀, h₁, h₂]
  -- Every exponent of `q` has degree `3`, so it is `e p` for some `p ∈ T`.
  have hsub : q.support ⊆ T.image e := by
    intro α hα
    have hα3 : α 0 + α 1 + α 2 = 3 := by
      by_contra hne
      refine MvPolynomial.mem_support_iff.1 hα (hq.coeff_eq_zero ?_)
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    refine Finset.mem_image.2 ⟨(α 0, α 1, α 2), ?_, ?_⟩
    · have h0 : α 0 ≤ 3 := by omega
      have h1 : α 1 ≤ 3 := by omega
      interval_cases α 0 <;> interval_cases α 1 <;> simp [T] <;> omega
    · ext i
      fin_cases i <;> simp [e]
  conv_lhs => rw [as_sum q]
  rw [Finset.sum_subset hsub fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.1 hα, monomial_zero], Finset.sum_image he]
  have hm (a b c : ℕ) (r : R) :
      monomial (single 0 a + single 1 b + single 2 c : Fin 3 →₀ ℕ) r =
        C r * X 0 ^ a * X 1 ^ b * X 2 ^ c := by
    simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  simp [T, e, hm]
  ring

variable [IsFormallyReal R]

/-- A form of degree `3` in three variables that vanishes wherever Robinson's form does is `0`.
Robinson's form vanishes at `(1, ±1, 0)`, `(1, 0, ±1)`, `(0, 1, ±1)` and `(1, ±1, ±1)`, and the
values there of the ten cubic monomials form a nonsingular matrix: four times each coefficient is
a combination of the ten values. -/
private theorem eq_zero_of_isHomogeneous_three {q : MvPolynomial (Fin 3) R}
    (hq : q.IsHomogeneous 3) (h : ∀ x, eval x (robinson R) = 0 → eval x q = 0) : q = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_of_isHomogeneous_three hq
  have E₁ := h ![1, 1, 0] (by norm_num)
  have E₂ := h ![1, -1, 0] (by norm_num)
  have E₃ := h ![1, 0, 1] (by norm_num)
  have E₄ := h ![1, 0, -1] (by norm_num)
  have E₅ := h ![0, 1, 1] (by norm_num)
  have E₆ := h ![0, 1, -1] (by norm_num)
  have E₇ := h ![1, 1, 1] (by norm_num)
  have E₈ := h ![1, 1, -1] (by norm_num)
  have E₉ := h ![1, -1, 1] (by norm_num)
  have E₁₀ := h ![1, -1, -1] (by norm_num)
  simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ E₉ E₁₀
  -- A formally real ring has no additive torsion.
  have h4 {a : R} (ha : 4 * a = 0) : a = 0 :=
    IsFormallyReal.eq_zero_of_nsmul_eq_zero four_ne_zero (by rwa [nsmul_eq_mul, Nat.cast_ofNat])
  have h300 := h4 (a := c 3 0 0) (by
    linear_combination 2 * E₁ + 2 * E₂ + 2 * E₃ + 2 * E₄ - E₇ - E₈ - E₉ - E₁₀)
  have h120 := h4 (a := c 1 2 0) (by linear_combination -2 * E₃ - 2 * E₄ + E₇ + E₈ + E₉ + E₁₀)
  have h102 := h4 (a := c 1 0 2) (by linear_combination -2 * E₁ - 2 * E₂ + E₇ + E₈ + E₉ + E₁₀)
  have h030 := h4 (a := c 0 3 0) (by
    linear_combination 2 * E₁ - 2 * E₂ + 2 * E₅ + 2 * E₆ - E₇ - E₈ + E₉ + E₁₀)
  have h210 := h4 (a := c 2 1 0) (by linear_combination -2 * E₅ - 2 * E₆ + E₇ + E₈ - E₉ - E₁₀)
  have h012 := h4 (a := c 0 1 2) (by linear_combination -2 * E₁ + 2 * E₂ + E₇ + E₈ - E₉ - E₁₀)
  have h003 := h4 (a := c 0 0 3) (by
    linear_combination 2 * E₃ - 2 * E₄ + 2 * E₅ - 2 * E₆ - E₇ + E₈ - E₉ + E₁₀)
  have h201 := h4 (a := c 2 0 1) (by linear_combination -2 * E₅ + 2 * E₆ + E₇ - E₈ + E₉ - E₁₀)
  have h021 := h4 (a := c 0 2 1) (by linear_combination -2 * E₃ + 2 * E₄ + E₇ - E₈ + E₉ - E₁₀)
  have h111 := h4 (a := c 1 1 1) (by linear_combination E₇ - E₈ - E₉ + E₁₀)
  simp [h300, h030, h003, h210, h201, h120, h021, h102, h012, h111]

/-- **Robinson's form is not a sum of squares** (Robinson 1973; Reznick 2000, §4b), over any
nontrivial formally real coefficient ring, such as `ℝ`. -/
theorem not_isSumSq_robinson [Nontrivial R] : ¬ IsSumSq (robinson R) := by
  intro h
  obtain ⟨m, q, hq⟩ := isSumSq_iff_exists_eq_sum_sq.1 h
  -- Each `q i` vanishes wherever `robinson R = ∑ i, q i ^ 2` does.
  have hz (i : Fin m) (x : Fin 3 → R) (hx : eval x (robinson R) = 0) : eval x (q i) = 0 := by
    simp only [hq, map_sum, map_pow] at hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq] at hx
    exact IsFormallyReal.eq_zero_of_mul_self_eq_zero
      (IsFormallyReal.eq_zero_of_add_right (.mul_self _) (.sum_sq _ _) hx)
  -- Each `q i` is a form of degree `3`, so it is `0`, and then so is `robinson R`.
  have h0 : robinson R = 0 := by
    rw [hq]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [eq_zero_of_isHomogeneous_three (isHomogeneous_of_isHomogeneous_sum_sq Finset.univ q
      (d := 3) (hq ▸ isHomogeneous_robinson R) hi) (hz i), sq, zero_mul]
  simpa using congr(eval ![1, 0, 0] $h0)

end TauCeti
