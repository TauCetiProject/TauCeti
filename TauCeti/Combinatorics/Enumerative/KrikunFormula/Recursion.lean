/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Combinatorics.Enumerative.KrikunFormula.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Catalan
import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Krikun's recursion for triangulations with a simple boundary

Let `C(n, m)` be the number of rooted planar triangulations of the `m`-gon with a simple boundary
and `n` edges, where loops and multiple edges are allowed and the single edge is regarded as a
triangulation of the `2`-gon. Removing the triangle on the inner side of the root edge either
uncovers an inner vertex, leaving one triangulation with one edge fewer and a boundary longer by
one, or splits the triangulation in two. From this Krikun (Lemma 2.1) obtains the recursion
`C(n, m) = [n = 1, m = 2] + C(n - 1, m + 1) + ∑ C(n₁, m₁) C(n₂, m₂)` for `n, m ≥ 1`, where the sum
is over `n₁ + n₂ = n - 1` and `m₁ + m₂ = m + 1`, with `C(0, m) = C(n, 0) = 0`.

This file is about the recursion only: it defines `Nat.krikunCount` as its solution and computes it.
That the numbers of triangulations satisfy the recursion is not proved here; `Nat.eq_krikunCount` is
the statement to apply once this is known.

By Euler's formula, a triangulation of the `m`-gon with simple boundary and `p` inner vertices has
`2m + 3p - 3` edges.

## Main definitions

* `Nat.krikunCount n m`: the solution of Krikun's recursion for `n` edges and perimeter `m`.

## Main results

* `Nat.eq_krikunCount`: uniqueness of the solution, with values in any semiring, associative or not.
* `Nat.factorial_mul_doubleFactorial_mul_krikunCount`: **Krikun's formula**
  `4 p! (2m + p - 1)‼ C(2m + 3p - 3, m) = 4^p (2m + 3p - 5)‼ m (2m choose m)` for
  `(m, p) ≠ (1, 0)`.
* `Nat.cast_krikunCount`: `C(2m + 3p - 3, m)` is `TauCeti.krikunNumber p m` for `(m, p) ≠ (1, 0)`.
* `Nat.krikunCount_pos_iff`: `C(n, m)` is positive exactly if `m ≥ 1` and `n + 3 = 2m + 3p` for
  some `p`.
* `Nat.krikunCount_two_mul_add_one`: without inner vertices, `C(2k + 1, k + 2)` is the `k`-th
  Catalan number.

## Proof

The proof uses power series in one variable. Let `w = w(x)` be the solution of `w = x √(1 + 8w³)`,
and define `v` by `2x v = 1 - √(1 + 8w³) + 6x w²`. Then the generating functions
`g_m = ∑ₙ C(n, m) xⁿ` are `g₁ = v` and `g_(m+2) = Cat(m) w^(2m+1) - Cat(m+1) w^(2m+4)`: with the
Catalan generating series, the recursion for these series is an identity between quadratic
expressions. The coefficients of the powers of `w` are given by Lagrange inversion and the expansion
of `(1 + 8x³)^(n/2)`.

## References

* M. Krikun, *Explicit enumeration of triangulations with multiple boundaries*, Electron. J.
  Combin. 14 (2007), R61, Lemma 2.1, Theorem 1 with `r = 0`, and Sections 3 and 4.
-/

public section

open Finset PowerSeries

namespace Nat

/-! ### The recursion -/

/-- The solution `C(n, m)` of **Krikun's recursion** (Krikun, Lemma 2.1):
`C(n + 1, m + 1) = [n = 0, m = 1] + C(n, m + 2) + ∑ C(n₁, m₁ + 1) C(n₂, m₂ + 1)`, where the sum is
over `n₁ + n₂ = n` and `m₁ + m₂ = m`, with `C(0, m) = C(n, 0) = 0`. The index `n` is the number of
edges and `m` is the perimeter. See `Nat.krikunCount_succ_succ`. -/
def krikunCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => (if n = 0 ∧ m = 1 then 1 else 0) + krikunCount n (m + 2) +
      ∑ a ∈ (antidiagonal n).attach, ∑ i ∈ antidiagonal m,
        krikunCount a.val.1 (i.1 + 1) * krikunCount a.val.2 (i.2 + 1)
termination_by n => n
decreasing_by
  · exact n.lt_add_one
  · exact Finset.Nat.antidiagonal.fst_lt a.property
  · exact Finset.Nat.antidiagonal.snd_lt a.property

/-- The initial condition `C(0, m) = 0` of Krikun's recursion. -/
@[simp]
theorem krikunCount_zero_left (m : ℕ) : krikunCount 0 m = 0 := by
  rw [krikunCount]

/-- The boundary condition `C(n, 0) = 0` of Krikun's recursion. -/
@[simp]
theorem krikunCount_zero_right (n : ℕ) : krikunCount n 0 = 0 := by
  cases n <;> rw [krikunCount]

/-- **Krikun's recursion** (Krikun, Lemma 2.1, equation (2)) for its solution `C`:
`C(n + 1, m + 1) = [n = 0, m = 1] + C(n, m + 2) + ∑ C(n₁, m₁ + 1) C(n₂, m₂ + 1)`, where the sum is
over `n₁ + n₂ = n` and `m₁ + m₂ = m`. -/
theorem krikunCount_succ_succ (n m : ℕ) :
    krikunCount (n + 1) (m + 1) = (if n = 0 ∧ m = 1 then 1 else 0) + krikunCount n (m + 2) +
      ∑ a ∈ antidiagonal n, ∑ i ∈ antidiagonal m,
        krikunCount a.1 (i.1 + 1) * krikunCount a.2 (i.2 + 1) := by
  rw [krikunCount, sum_attach (antidiagonal n) fun a ↦ ∑ i ∈ antidiagonal m,
    krikunCount a.1 (i.1 + 1) * krikunCount a.2 (i.2 + 1)]

/-- Krikun's recursion with `C(0, m) = C(n, 0) = 0` has only one solution with values in a given
semiring, which need not be associative: the image of `Nat.krikunCount`. -/
theorem eq_krikunCount {R : Type*} [NonAssocSemiring R] {C : ℕ → ℕ → R} (hleft : ∀ m, C 0 m = 0)
    (hright : ∀ n, C n 0 = 0)
    (hrec : ∀ n m, C (n + 1) (m + 1) = (if n = 0 ∧ m = 1 then 1 else 0) + C n (m + 2) +
      ∑ a ∈ antidiagonal n, ∑ i ∈ antidiagonal m, C a.1 (i.1 + 1) * C a.2 (i.2 + 1))
    (n m : ℕ) : C n m = krikunCount n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    match n, m with
    | 0, m => simp [hleft]
    | n + 1, 0 => simp [hright]
    | n + 1, m + 1 =>
      rw [hrec, krikunCount_succ_succ, ih n n.lt_add_one]
      push_cast
      congr 1
      refine sum_congr rfl fun a ha ↦ sum_congr rfl fun i _ ↦ ?_
      rw [ih _ (Finset.Nat.antidiagonal.fst_lt ha),
        ih _ (Finset.Nat.antidiagonal.snd_lt ha)]

/-- If `C(n, m) ≠ 0`, then `n + 3 = 2m + 3p` for some `p`. Euler's formula gives the same relation
for a planar triangulation of the `m`-gon with a simple boundary, `n` edges and `p` inner
vertices. -/
private theorem exists_of_krikunCount_ne_zero {n m : ℕ} (h : krikunCount n m ≠ 0) :
    ∃ p, n + 3 = 2 * m + 3 * p := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    match n, m with
    | 0, m => simp at h
    | n + 1, 0 => simp at h
    | n + 1, m + 1 =>
      rw [krikunCount_succ_succ] at h
      by_cases h₁ : n = 0 ∧ m = 1
      · exact ⟨0, by omega⟩
      by_cases h₂ : krikunCount n (m + 2) = 0
      · rw [ite_eq_right h₁, h₂, zero_add, zero_add] at h
        obtain ⟨a, ha, h⟩ := exists_ne_zero_of_sum_ne_zero h
        obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero h
        rw [mem_antidiagonal] at ha hi
        obtain ⟨p, hp⟩ := ih a.1 (by omega) (left_ne_zero_of_mul h)
        obtain ⟨q, hq⟩ := ih a.2 (by omega) (right_ne_zero_of_mul h)
        exact ⟨p + q, by omega⟩
      · obtain ⟨p, hp⟩ := ih n n.lt_add_one h₂
        exact ⟨p + 1, by omega⟩

/-! ### The recursion for series -/

section Algebra

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- The quadratic identity behind Krikun's recursion. Here `c` is the Catalan series in `w² y`. -/
private theorem mul_eq_of_catalan_eq {x u w v y c H : R} (hxy : 4 * x * y ≠ 0) (hw : w = x * u)
    (hu : u ^ 2 = 1 + 8 * w ^ 3) (hv : 2 * x * v = 1 - u + 6 * x * w ^ 2)
    (hc : c = 1 + w ^ 2 * y * c ^ 2) (hH : H = v + w * y * c - w ^ 2 * (c - 1)) :
    y * H = x * y ^ 2 + x * (H - v) + x * y * H ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = u - 8 * x * w ^ 2 := ⟨_, rfl⟩
  have hκu : κ * u = 1 := by linear_combination u * hκ + hu + 8 * w ^ 2 * hw
  have hκw : κ * w = x := by linear_combination κ * hw + x * hκu
  -- complete the square in the quadratic equation for `H`
  have hS : 2 * x * y * H - y + x = (x - y * κ) * (1 - 2 * w ^ 2 * y * c) := by
    linear_combination 2 * x * y * hH + y * hv + (y - 2 * w ^ 2 * y ^ 2 * c) * hκ -
      2 * y ^ 2 * c * w * (u * hw + x * hu)
  have hsq : (1 - 2 * w ^ 2 * y * c) ^ 2 = 1 - 4 * w ^ 2 * y := by
    linear_combination -4 * w ^ 2 * y * hc
  refine mul_left_cancel₀ hxy ?_
  linear_combination -(2 * x * y * H - y + x + (x - y * κ) * (1 - 2 * w ^ 2 * y * c)) * hS -
    (x - y * κ) ^ 2 * hsq + 2 * x * y * hv + 4 * y ^ 3 * (w * κ + x) * hκw - y ^ 2 * hκu +
    (2 * x * y - y ^ 2 * κ) * hκ

/-- The recursion satisfied by `g₀ = v`, `g_(m+1) = Cat(m) w^(2m+1) - Cat(m+1) w^(2m+4)`. -/
private theorem eq_of_catalan {x u w v : R} (hx : 4 * x ≠ 0) (hw : w = x * u)
    (hu : u ^ 2 = 1 + 8 * w ^ 3) (hv : 2 * x * v = 1 - u + 6 * x * w ^ 2) {g : ℕ → R}
    (h0 : g 0 = v)
    (hg : ∀ m, g (m + 1) = catalan m * w ^ (2 * m + 1) - catalan (m + 1) * w ^ (2 * m + 4))
    (m : ℕ) :
    g m = (if m = 1 then x else 0) + x * g (m + 1) + x * ∑ i ∈ antidiagonal m, g i.1 * g i.2 := by
  have := nontrivial_of_ne _ _ hx
  -- the Catalan series in `w² X`
  set c : R⟦X⟧ := rescale (w ^ 2) (catalanSeries.map (Nat.castRingHom R)) with hc
  have hcc : c = 1 + C w ^ 2 * X * c ^ 2 := by
    have h := congrArg (rescale (w ^ 2)) (X_mul_map_catalanSeries_sq_sub_add_one R)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, rescale_X] at h
    rw [← map_pow, ← hc] at h
    rw [← map_pow]
    linear_combination -h
  have hc0 : constantCoeff c = 1 := by simpa using congrArg constantCoeff hcc
  have hH : mk g = C v + C w * X * c - C w ^ 2 * (c - 1) := by
    ext k
    cases k with
    | zero => simp [h0, hc0]
    | succ k =>
      simp [hg, mul_assoc, hc, ← map_pow, coeff_one]
      ring
  have h := mul_eq_of_catalan_eq (x := C x) (u := C u) (y := X)
    (mul_ne_zero (by simpa [map_ofNat] using (C_injective (R := R)).ne hx) X_ne_zero)
    (by rw [hw, map_mul]) (by simpa [map_ofNat] using congrArg C hu)
    (by simpa [map_ofNat] using congrArg C hv) hcc hH
  have := congrArg (coeff (m + 1)) h
  simp only [map_add, map_sub, mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_X_pow,
    coeff_succ_C, sub_zero, sq (mk g), coeff_mul m] at this
  simpa using this

end Algebra

/-! ### The series and their coefficients -/

/-- The square root of `1 + 8X³` over `ℚ`. -/
private noncomputable def krikunRoot : ℚ⟦X⟧ :=
  expand 3 three_ne_zero ((rescale 2 TauCeti.sqrtOneAddFour).map (Int.castRingHom ℚ))

private theorem krikunRoot_sq : krikunRoot ^ 2 = 1 + 8 * X ^ 3 := by
  rw [krikunRoot, ← map_pow, ← map_pow, ← map_pow, TauCeti.sqrtOneAddFour_sq]
  simp [map_ofNat, rescale_X]
  ring

private theorem constantCoeff_krikunRoot : constantCoeff krikunRoot = 1 := by
  rw [krikunRoot, constantCoeff_expand, constantCoeff_map, constantCoeff_rescale,
    TauCeti.constantCoeff_sqrtOneAddFour, map_one]

private theorem coeff_krikunRoot_pow {n p : ℕ} (h : 2 * p ≤ n) :
    (p ! * (n - 2 * p)‼ * coeff (3 * p) (krikunRoot ^ n) : ℚ) = 4 ^ p * n‼ := by
  have hpow : krikunRoot ^ n = expand 3 three_ne_zero
      ((rescale 2 (TauCeti.sqrtOneAddFour ^ n)).map (Int.castRingHom ℚ)) := by
    simp only [krikunRoot, map_pow]
  have hcoeff := congrArg (Int.cast (R := ℚ))
    (TauCeti.factorial_mul_doubleFactorial_mul_coeff_sqrtOneAddFour_pow h)
  rw [hpow, coeff_expand_mul, coeff_map, coeff_rescale, eq_intCast]
  push_cast at hcoeff ⊢
  rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
  linear_combination 2 ^ p * hcoeff

/-- The solution of `w = X √(1 + 8w³)`. -/
private noncomputable def krikunW : ℚ⟦X⟧ := lagrangeSolution krikunRoot

/-- The series `√(1 + 8w³)`. -/
private noncomputable def krikunU : ℚ⟦X⟧ := krikunRoot.subst krikunW

private theorem constantCoeff_krikunW : constantCoeff krikunW = 0 :=
  constantCoeff_lagrangeSolution krikunRoot

private theorem krikunW_eq : krikunW = X * krikunU := lagrangeSolution_eq krikunRoot

private theorem krikunU_sq : krikunU ^ 2 = 1 + 8 * krikunW ^ 3 := by
  have hs : HasSubst krikunW := .lagrangeSolution krikunRoot
  have h := congrArg (substAlgHom hs) krikunRoot_sq
  simpa only [krikunU, map_pow, map_add, map_one, map_mul, map_ofNat, substAlgHom_X,
    coe_substAlgHom] using h

/-- The coefficients of the powers of `w`: `p! (k + p)‼ [X^(k + 3p)] wᵏ = k 4^p (k + 3p - 2)‼` for
`k ≥ 1`. -/
private theorem coeff_krikunW_pow {k : ℕ} (hk : k ≠ 0) (p : ℕ) :
    (p ! * (k + p)‼ * coeff (k + 3 * p) (krikunW ^ k) : ℚ) = k * 4 ^ p * (k + 3 * p - 2)‼ := by
  have h₁ := natCast_mul_coeff_lagrangeSolution_pow krikunRoot (Nat.le_add_right k (3 * p))
  have h₂ := coeff_krikunRoot_pow (n := k + 3 * p) (p := p) (by omega)
  have h₃ : (k + 3 * p)‼ = (k + 3 * p) * (k + 3 * p - 2)‼ := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (show k + 3 * p ≠ 0 by omega)
    rw [hj, Nat.doubleFactorial_add_one, Nat.add_sub_add_right]
  rw [Nat.add_sub_cancel_left] at h₁
  rw [show k + 3 * p - 2 * p = k + p by omega, h₃] at h₂
  refine mul_left_cancel₀ (a := ((k + 3 * p : ℕ) : ℚ)) (Nat.cast_ne_zero.2 (by omega)) ?_
  rw [krikunW]
  push_cast at h₁ h₂ ⊢
  linear_combination (p ! * (k + p)‼ : ℚ) * h₁ + k * h₂

/-- The generating function of `C(n, m + 1)`. -/
private noncomputable def krikunG : ℕ → ℚ⟦X⟧
  | 0 => 3 * krikunW ^ 2 - C (1 / 2) * mk fun n ↦ coeff (n + 1) krikunU
  | m + 1 => catalan m * krikunW ^ (2 * m + 1) - catalan (m + 1) * krikunW ^ (2 * m + 4)

private theorem krikunG_eq (m : ℕ) :
    krikunG m = (if m = 1 then X else 0) + X * krikunG (m + 1) +
      X * ∑ i ∈ antidiagonal m, krikunG i.1 * krikunG i.2 := by
  refine eq_of_catalan (u := krikunU) (w := krikunW) (v := krikunG 0)
    (mul_ne_zero (OfNat.ofNat_ne_zero 4) X_ne_zero) krikunW_eq krikunU_sq ?_ rfl
    (fun m ↦ by rw [krikunG]) m
  have h := sub_const_eq_X_mul_shift krikunU
  have hu : constantCoeff krikunU = 1 := by
    rw [krikunU, constantCoeff_subst_of_constantCoeff_zero' constantCoeff_krikunW,
      constantCoeff_krikunRoot, map_one]
  have hC : (2 : ℚ⟦X⟧) * C (1 / 2) = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul]
    norm_num
  rw [hu, map_one] at h
  rw [krikunG]
  linear_combination h - (X * mk fun p ↦ coeff (p + 1) krikunU) * hC

/-- The generating functions of the solution of Krikun's recursion with fixed perimeter. -/
private theorem coeff_krikunG (n m : ℕ) : coeff n (krikunG m) = krikunCount n (m + 1) := by
  have h := eq_krikunCount (C := fun n m ↦ if m = 0 then 0 else coeff n (krikunG (m - 1)))
    (fun m ↦ ?_) (fun n ↦ by simp) (fun n m ↦ ?_) n (m + 1)
  · simpa using h
  · rw [krikunG_eq]
    split_ifs <;> simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
    rw [krikunG_eq]
    simp only [map_add, coeff_succ_X_mul, map_sum]
    simp only [coeff_mul]
    rw [sum_comm]
    congr 2
    rcases eq_or_ne m 1 with rfl | hm
    · simp [coeff_X]
    · simp [hm]

/-! ### Krikun's formula -/

/-- Krikun's formula for perimeter `1` and `q + 1` inner vertices. -/
private theorem factorial_mul_doubleFactorial_mul_krikunCount_one (q : ℕ) :
    4 * (q + 1)! * (q + 2)‼ * krikunCount (3 * q + 2) 1 = 2 * 4 ^ (q + 1) * (3 * q)‼ := by
  have h₁ := coeff_krikunW_pow two_ne_zero q
  have h₂ := coeff_krikunW_pow one_ne_zero (q + 1)
  have hC : (krikunCount (3 * q + 2) 1 : ℚ) =
      3 * coeff (3 * q + 2) (krikunW ^ 2) - 1 / 2 * coeff (3 * q + 4) krikunW := by
    rw [← coeff_krikunG, krikunG, map_sub, coeff_ofNat_mul, coeff_C_mul, coeff_mk, krikunW_eq,
      coeff_succ_X_mul]
  rw [show 2 + 3 * q = 3 * q + 2 by omega, Nat.add_sub_cancel, add_comm 2 q] at h₁
  rw [pow_one, show 1 + 3 * (q + 1) = 3 * q + 4 by omega,
    show 3 * q + 4 - 2 = 3 * q + 2 by omega, show 1 + (q + 1) = q + 2 by omega,
    doubleFactorial_add_two (3 * q)] at h₂
  apply cast_injective (R := ℚ)
  rw [factorial_succ] at h₂ ⊢
  push_cast at h₁ h₂ ⊢
  rw [hC]
  linear_combination 12 * (q + 1) * h₁ - 2 * h₂

/-- Krikun's formula for perimeter `m + 2` and `p` inner vertices, with the central binomial
coefficient written in terms of a Catalan number. -/
private theorem factorial_mul_doubleFactorial_mul_krikunCount_add_two (m p : ℕ) :
    p ! * (2 * m + p + 3)‼ * krikunCount (2 * m + 3 * p + 1) (m + 2) =
      4 ^ p * (2 * m + 3 * p - 1)‼ * ((2 * m + 1) * (2 * m + 3) * catalan m) := by
  have h₁ := coeff_krikunW_pow (k := 2 * m + 1) (by omega) p
  have h₂ : (p ! * (2 * m + p + 3)‼ * coeff (2 * m + 3 * p + 1) (krikunW ^ (2 * m + 4)) : ℚ) =
      p * (m + 2) / 2 * 4 ^ p * (2 * m + 3 * p - 1)‼ := by
    cases p with
    | zero => simp [coeff_pow_eq_zero_of_lt constantCoeff_krikunW]
    | succ q =>
      have h := coeff_krikunW_pow (k := 2 * m + 4) (by omega) q
      rw [show 2 * m + 4 + 3 * q = 2 * m + 3 * (q + 1) + 1 by omega,
        show 2 * m + 4 + q = 2 * m + (q + 1) + 3 by omega,
        show 2 * m + 3 * (q + 1) + 1 - 2 = 2 * m + 3 * (q + 1) - 1 by omega] at h
      rw [factorial_succ]
      push_cast at h ⊢
      linear_combination (q + 1 : ℚ) * h
  have h₃ := congrArg (Nat.cast (R := ℚ)) (add_two_mul_catalan_succ m)
  rw [show 2 * m + 1 + 3 * p = 2 * m + 3 * p + 1 by omega,
    show 2 * m + 3 * p + 1 - 2 = 2 * m + 3 * p - 1 by omega,
    show 2 * m + 1 + p = 2 * m + p + 1 by omega] at h₁
  have hC : (krikunCount (2 * m + 3 * p + 1) (m + 2) : ℚ) =
      catalan m * coeff (2 * m + 3 * p + 1) (krikunW ^ (2 * m + 1)) -
        catalan (m + 1) * coeff (2 * m + 3 * p + 1) (krikunW ^ (2 * m + 4)) := by
    rw [← coeff_krikunG, krikunG, map_sub, coeff_natCast_mul, coeff_natCast_mul]
  apply cast_injective (R := ℚ)
  rw [show 2 * m + p + 3 = 2 * m + p + 1 + 2 by omega, doubleFactorial_add_two] at h₂ ⊢
  push_cast at h₁ h₂ h₃ ⊢
  rw [hC]
  linear_combination (2 * m + p + 3) * catalan m * h₁ - catalan (m + 1) * h₂ -
    p / 2 * 4 ^ p * (2 * m + 3 * p - 1)‼ * h₃

/-- **Krikun's formula** (Krikun, Theorem 1 with `r = 0`) for the solution of his recursion: with
`n = 2m + 3p - 3`, `4 p! (2m + p - 1)‼ C(n, m) = 4^p (2m + 3p - 5)‼ m (2m choose m)`. Here `p` is
the number of inner vertices. At `m = 1`, `p = 0`, where the subtraction in `2m + 3p - 3` is
truncated, the left side is `0` and the right side is `2`. At `m = 2`, `p = 0`, the truncated double
factorial `(2m + 3p - 5)‼ = 0‼ = 1` has the value of the usual convention `(-1)‼ = 1`. -/
theorem factorial_mul_doubleFactorial_mul_krikunCount {m p : ℕ} (h : ¬(m = 1 ∧ p = 0)) :
    4 * p ! * (2 * m + p - 1)‼ * krikunCount (2 * m + 3 * p - 3) m =
      4 ^ p * (2 * m + 3 * p - 5)‼ * m * (2 * m).choose m := by
  match m, p with
  | 0, p => simp
  | 1, 0 => simp at h
  | 1, q + 1 =>
    rw [show 2 * 1 + (q + 1) - 1 = q + 2 by omega,
      show 2 * 1 + 3 * (q + 1) - 3 = 3 * q + 2 by omega,
      show 2 * 1 + 3 * (q + 1) - 5 = 3 * q by omega, mul_one, choose_one_right,
      factorial_mul_doubleFactorial_mul_krikunCount_one]
    ring
  | m + 2, p =>
    rw [show 2 * (m + 2) + p - 1 = 2 * m + p + 3 by omega,
      show 2 * (m + 2) + 3 * p - 3 = 2 * m + 3 * p + 1 by omega,
      show 2 * (m + 2) + 3 * p - 5 = 2 * m + 3 * p - 1 by omega, mul_assoc _ (m + 2),
      ← centralBinom_eq_two_mul_choose, add_two_mul_centralBinom_add_two]
    linear_combination 4 * factorial_mul_doubleFactorial_mul_krikunCount_add_two m p

/-- The solution of Krikun's recursion for `p` inner vertices is `TauCeti.krikunNumber p m`. For
`m = 1` and `p = 0` this fails: `krikunCount 0 1 = 0`, but `TauCeti.krikunNumber 0 1 = 1 / 2`. -/
theorem cast_krikunCount {m p : ℕ} (h : ¬(m = 1 ∧ p = 0)) :
    (krikunCount (2 * m + 3 * p - 3) m : ℝ) = TauCeti.krikunNumber p m := by
  rw [TauCeti.eq_krikunNumber_iff]
  exact_mod_cast factorial_mul_doubleFactorial_mul_krikunCount h

/-- `C(n, m)` is positive exactly if `m ≥ 1` and `n = 2m + 3p - 3` for some number `p` of inner
vertices. For `m = 1` this excludes `p = 0`. -/
theorem krikunCount_pos_iff {n m : ℕ} :
    0 < krikunCount n m ↔ m ≠ 0 ∧ ∃ p, n + 3 = 2 * m + 3 * p := by
  refine ⟨fun h ↦ ⟨?_, exists_of_krikunCount_ne_zero h.ne'⟩, fun ⟨hm, p, hp⟩ ↦ ?_⟩
  · rintro rfl
    simp at h
  · have h := factorial_mul_doubleFactorial_mul_krikunCount (m := m) (p := p) (by omega)
    rw [show 2 * m + 3 * p - 3 = n by omega] at h
    have : 0 < 4 ^ p * (2 * m + 3 * p - 5)‼ * m * (2 * m).choose m := by
      have := choose_pos (show m ≤ 2 * m by omega)
      have := doubleFactorial_pos (2 * m + 3 * p - 5)
      positivity
    exact Nat.pos_of_mul_pos_left (h ▸ this)

/-- Without inner vertices, the solution of Krikun's recursion for perimeter `k + 2` is the `k`-th
Catalan number, the number of triangulations of a convex `(k + 2)`-gon. -/
theorem krikunCount_two_mul_add_one (k : ℕ) : krikunCount (2 * k + 1) (k + 2) = catalan k := by
  have h := factorial_mul_doubleFactorial_mul_krikunCount_add_two k 0
  have h₁ : (2 * k + 3)‼ = (2 * k + 1) * (2 * k + 3) * (2 * k - 1)‼ := by
    rw [doubleFactorial_add_two, doubleFactorial_add_one]
    ring
  simp only [factorial_zero, mul_zero, add_zero, pow_zero, one_mul] at h
  refine Nat.eq_of_mul_eq_mul_left (doubleFactorial_pos (2 * k + 3)) ?_
  rw [h, h₁]
  ring

end Nat
