/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Dist
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic

/-!
# Disk polynomials

The disk polynomial `R^α_{p,q}(w)`, for a real parameter `α` and `p q : ℕ`, is the finite sum
`∑_{i ≤ min(p,q)} (-1)ⁱ C(p,i) C(q,i) i!/(α + 1)ᵢ (1 - |w|²)ⁱ w^{p-i} (conj w)^{q-i}`, a form
that is symmetric in `p` and `q` up to complex conjugation. For `p ≥ q` it is
`w^{p-q} ₂F₁(-q, p + α + 1; α + 1; 1 - |w|²)`, a normalized Jacobi polynomial in `2|w|² - 1` times
`w^{p-q}` (Vilenkin–Klimyk, Vol. 2, §11.3.2 (4)–(6), p. 309, and §11.4.5, p. 345, where the
printed case `p < q` has `w` in place of `conj w`). For `α = n - 2`, `n ≥ 2`, the function
`g ↦ R^{n-2}_{p,q}(⟪g η, η⟫)` is the zonal spherical function of the unitary group `U(n)` for the
harmonics of bidegree `(p, q)` (Vilenkin–Klimyk, Vol. 2, §11.3.2); that connection is not
formalized here.

When `(α + 1)ᵢ = 0` for some `i ≤ min(p, q)`, that is for `α ∈ {-1, …, -min(p, q)}`, the
corresponding coefficient divides by zero and its value is Lean's junk value `0`.

## Main definitions and results

* `TauCeti.diskPolynomialCoeff` and its recurrence `TauCeti.diskPolynomialCoeff_succ`.
* `TauCeti.diskPolynomial α p q w`: the disk polynomial `R^α_{p,q}(w)`, with
  `TauCeti.diskPolynomial_def`.
* `TauCeti.diskPolynomial_zero_right`, `TauCeti.diskPolynomial_zero_left`:
  `R^α_{p,0}(w) = w^p` and `R^α_{0,q}(w) = (conj w)^q`.
* `TauCeti.diskPolynomial_one`: `R^α_{p,q}(1) = 1`, for every `α`.
* `TauCeti.diskPolynomial_swap`: the symmetry `R^α_{q,p} = conj R^α_{p,q}`, for every `α`.
* `TauCeti.diskPolynomial_eq_jacobi`: the Jacobi form
  `R^α_{p,q}(w) = (q!/(α + 1)_q) P_q^{(α, p-q)}(2|w|² - 1) w^{p-q}` for `q ≤ p` and `-1 < α`.
* `TauCeti.diskPolynomial_eq_jacobi_mul_pow_mul_conj_pow`: the Jacobi form for all `p`, `q`,
  `R^α_{p,q}(w) = (n!/(α + 1)_n) P_n^{(α, |p-q|)}(2|w|² - 1) w^{p-q} (conj w)^{q-p}` with
  `n = min p q` and truncated subtraction in the exponents, whenever `(α + 1)_n ≠ 0`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 2, Kluwer, 1993, §11.3.2 (4)–(6), p. 309, and §11.4.5, p. 345.
* A. U. Klimyk and N. Ja. Vilenkin, *Representation of Lie Groups and Special Functions: Recent
  Advances*, Kluwer, 1995, Part II, Chapter 2, §2.8, (34), p. 182.

The definition, the value at one and the symmetry follow B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/Spheres/Basic/Disk.lean`
(`diskPolynomial`, `diskPolynomial_zero_right`, `diskPolynomial_zero_left`,
`diskPolynomial_one`, `diskPolynomial_swap`); the Jacobi form is adapted from
`SFVK/Spheres/DiskPolynomials.lean` (`diskPolynomial_eq_jacobiPolynomialP`), rewritten for
`Polynomial.jacobi`.
-/

public section

noncomputable section

open Polynomial Finset
open scoped Nat ComplexConjugate

namespace TauCeti

/-- The coefficient of `(1 - |w|²)ⁱ w^{p-i} (conj w)^{q-i}` in the disk polynomial. -/
def diskPolynomialCoeff (α : ℝ) (p q i : ℕ) : ℝ :=
  (-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) / (ascPochhammer ℝ i).eval (α + 1)

theorem diskPolynomialCoeff_def (α : ℝ) (p q i : ℕ) :
    diskPolynomialCoeff α p q i =
      (-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) / (ascPochhammer ℝ i).eval (α + 1) := by
  rw [diskPolynomialCoeff]

@[simp]
theorem diskPolynomialCoeff_zero (α : ℝ) (p q : ℕ) : diskPolynomialCoeff α p q 0 = 1 := by
  simp [diskPolynomialCoeff_def]

/-- Consecutive coefficients satisfy `c_{i+1}(i+1)(i+α+1) + cᵢ(p-i)(q-i) = 0`. -/
theorem diskPolynomialCoeff_succ {α : ℝ} (hα : -1 < α) (p q i : ℕ) :
    diskPolynomialCoeff α p q (i + 1) * ((i + 1) * (i + α + 1)) +
      diskPolynomialCoeff α p q i * (((p - i : ℕ) : ℝ) * ((q - i : ℕ) : ℝ)) = 0 := by
  have h1 : 0 < α + 1 := by linarith
  have hA := (ascPochhammer_pos i _ h1).ne'
  have hB : α + 1 + i ≠ 0 := by positivity
  have hp : (p.choose (i + 1) : ℝ) = p.choose i * ((p - i : ℕ) : ℝ) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.choose_succ_right_eq p i
  have hq : (q.choose (i + 1) : ℝ) = q.choose i * ((q - i : ℕ) : ℝ) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.choose_succ_right_eq q i
  rw [diskPolynomialCoeff, diskPolynomialCoeff, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  rw [hp, hq]
  field_simp
  ring

/-- The **disk polynomial** `R^α_{p,q}(w) = ∑_{i ≤ min(p,q)} (-1)ⁱ C(p,i) C(q,i) i!/(α + 1)ᵢ
(1 - |w|²)ⁱ w^{p-i} (conj w)^{q-i}`. When `(α + 1)ᵢ = 0` for some `i ≤ min(p, q)` (that is,
`α ∈ {-1, …, -min(p, q)}`), the coefficient of that term is the junk value `0`. -/
def diskPolynomial (α : ℝ) (p q : ℕ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (min p q + 1),
    (diskPolynomialCoeff α p q i : ℂ) *
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ i * w ^ (p - i) * conj w ^ (q - i)

/-- The defining finite sum of `TauCeti.diskPolynomial`. -/
theorem diskPolynomial_def (α : ℝ) (p q : ℕ) (w : ℂ) :
    diskPolynomial α p q w = ∑ i ∈ Finset.range (min p q + 1),
      (diskPolynomialCoeff α p q i : ℂ) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ i *
        w ^ (p - i) * conj w ^ (q - i) := by
  rw [diskPolynomial]

/-- `R^α_{p,0}(w) = w^p`, for every `α`. -/
@[simp]
theorem diskPolynomial_zero_right (α : ℝ) (p : ℕ) (w : ℂ) : diskPolynomial α p 0 w = w ^ p := by
  simp [diskPolynomial_def]

/-- `R^α_{0,q}(w) = (conj w)^q`, for every `α`. -/
@[simp]
theorem diskPolynomial_zero_left (α : ℝ) (q : ℕ) (w : ℂ) :
    diskPolynomial α 0 q w = conj w ^ q := by
  simp [diskPolynomial_def]

/-- `R^α_{p,q}(1) = 1`, for every `α`: only the term `i = 0` survives. -/
@[simp]
theorem diskPolynomial_one (α : ℝ) (p q : ℕ) : diskPolynomial α p q 1 = 1 := by
  rw [diskPolynomial_def, Finset.sum_range_succ']
  simp

/-- **Symmetry**: `R^α_{q,p}(w) = conj R^α_{p,q}(w)`, for every `α`. -/
theorem diskPolynomial_swap (α : ℝ) (p q : ℕ) (w : ℂ) :
    diskPolynomial α q p w = conj (diskPolynomial α p q w) := by
  simp only [diskPolynomial_def, diskPolynomialCoeff_def, map_sum, map_mul, map_pow,
    Complex.conj_ofReal,
    Complex.conj_conj, min_comm q p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (p.choose i : ℝ) (q.choose i : ℝ)]
  ring

/-- For `q ≤ p`, the disk polynomial is a real polynomial in `|w|²` times `w^{p-q}`. -/
private theorem diskPolynomial_eq_sum_mul_pow {α : ℝ} {p q : ℕ} (hqp : q ≤ p) (w : ℂ) :
    diskPolynomial α p q w =
      ((∑ i ∈ range (q + 1), (-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) /
        (ascPochhammer ℝ i).eval (α + 1) * (1 - ‖w‖ ^ 2) ^ i * (‖w‖ ^ 2) ^ (q - i) : ℝ) : ℂ) *
        w ^ (p - q) := by
  have hr : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [diskPolynomial_def, min_eq_right hqp, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiq : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hpow : w ^ (p - i) * conj w ^ (q - i) = ((‖w‖ ^ 2 : ℝ) : ℂ) ^ (q - i) * w ^ (p - q) := by
    rw [← hr, mul_pow, show p - i = (q - i) + (p - q) by omega, pow_add]
    ring
  rw [diskPolynomialCoeff_def, mul_assoc _ (w ^ (p - i)), hpow]
  push_cast
  ring

/-- **Jacobi form** (Vilenkin–Klimyk, Vol. 2, §11.3.2 (6), p. 309): for `q ≤ p`,
`R^α_{p,q}(w) = (q!/(α + 1)_q) P_q^{(α, p-q)}(2|w|² - 1) w^{p-q}`, whenever `(α + 1)_q ≠ 0`.
If `(α + 1)_q = 0` the right side is `0` while the left side need not be. -/
private theorem diskPolynomial_eq_jacobi_of_ne_zero {α : ℝ} {p q : ℕ}
    (hα : (ascPochhammer ℝ q).eval (α + 1) ≠ 0) (hqp : q ≤ p) (w : ℂ) :
    diskPolynomial α p q w =
      (((q ! : ℝ) / (ascPochhammer ℝ q).eval (α + 1) *
        (jacobi α ((p - q : ℕ) : ℝ) q).eval (2 * ‖w‖ ^ 2 - 1) : ℝ) : ℂ) * w ^ (p - q) := by
  rw [diskPolynomial_eq_sum_mul_pow hqp]
  congr 2
  rw [jacobi_def, eval_smul, eval_finsetSum, ← Finset.sum_range_reflect, Rat.smul_def,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiq : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show q + 1 - 1 - i = q - i by omega, show q - (q - i) = i by omega]
  simp only [eval_smul, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, smul_eq_mul,
    jacobiCoeff_def, Rat.smul_def, ← eval_eq_smeval]
  obtain ⟨j, rfl⟩ : ∃ j, q = j + i := ⟨q - i, by omega⟩
  rw [Nat.add_sub_cancel]
  have hB : eval ((↑(p - (j + i)) : ℝ) + ↑i + 1) (ascPochhammer ℝ j) = p.choose j * j ! := by
    rw [show ((↑(p - (j + i)) : ℝ) + ↑i + 1) = ((p - j + 1 : ℕ) : ℝ) by
        push_cast [Nat.cast_sub hqp, Nat.cast_sub (le_of_add_le_left hqp)]; ring,
      ascPochhammer_nat_eq_natCast_descFactorial, show p - j + 1 + j - 1 = p by omega,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hA : eval (α + 1) (ascPochhammer ℝ (j + i)) =
      eval (α + 1) (ascPochhammer ℝ j) * eval (α + ↑j + 1) (ascPochhammer ℝ i) := by
    rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]
    ring_nf
  have hC : ((j + i).choose j : ℝ) * j ! * i ! = (j + i)! := by
    have h := Nat.add_choose_mul_factorial_mul_factorial j i
    rw [← Nat.choose_symm_add] at h
    exact_mod_cast h
  rw [hA] at hα ⊢
  have hAj := left_ne_zero_of_mul hα
  have hAi := right_ne_zero_of_mul hα
  push_cast
  rw [hB, ← hC, show (2 * ‖w‖ ^ 2 - 1 - 1 : ℝ) = -1 * (1 - ‖w‖ ^ 2) * 2 by ring, mul_pow,
    mul_pow]
  field_simp
  ring

/-- **Jacobi form** (Vilenkin–Klimyk, Vol. 2, §11.3.2 (6), p. 309): for `-1 < α` and `q ≤ p`,
`R^α_{p,q}(w) = (q!/(α + 1)_q) P_q^{(α, p-q)}(2|w|² - 1) w^{p-q}`. -/
theorem diskPolynomial_eq_jacobi {α : ℝ} (hα : -1 < α) {p q : ℕ} (hqp : q ≤ p) (w : ℂ) :
    diskPolynomial α p q w =
      (((q ! : ℝ) / (ascPochhammer ℝ q).eval (α + 1) *
        (jacobi α ((p - q : ℕ) : ℝ) q).eval (2 * ‖w‖ ^ 2 - 1) : ℝ) : ℂ) * w ^ (p - q) :=
  diskPolynomial_eq_jacobi_of_ne_zero (ascPochhammer_pos q _ (by linarith)).ne' hqp w

/-- **Jacobi form for all `p`, `q`**: with `n = min p q`,
`R^α_{p,q}(w) = (n!/(α + 1)_n) P_n^{(α, |p-q|)}(2|w|² - 1) w^{p-q} (conj w)^{q-p}`, whenever
`(α + 1)_n ≠ 0`. The exponents use truncated subtraction, so one of the two powers is `1`. -/
theorem diskPolynomial_eq_jacobi_mul_pow_mul_conj_pow {α : ℝ} {p q : ℕ}
    (hα : (ascPochhammer ℝ (min p q)).eval (α + 1) ≠ 0) (w : ℂ) :
    diskPolynomial α p q w =
      ((((min p q)! : ℝ) / (ascPochhammer ℝ (min p q)).eval (α + 1) *
        (jacobi α ((Nat.dist p q : ℕ) : ℝ) (min p q)).eval (2 * ‖w‖ ^ 2 - 1) : ℝ) : ℂ) *
        w ^ (p - q) * conj w ^ (q - p) := by
  rcases le_total q p with h | h
  · rw [min_eq_right h] at hα ⊢
    rw [Nat.dist_eq_sub_of_le_right h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one,
      diskPolynomial_eq_jacobi_of_ne_zero hα h w]
  · rw [min_eq_left h] at hα ⊢
    rw [Nat.dist_eq_sub_of_le h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one,
      diskPolynomial_swap α q p w, diskPolynomial_eq_jacobi_of_ne_zero hα h w, map_mul,
      Complex.conj_ofReal, map_pow]

end TauCeti
