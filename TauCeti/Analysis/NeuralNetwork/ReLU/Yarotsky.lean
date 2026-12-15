/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Tent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Yarotsky's approximation of the square

Yarotsky's function `f_m(x) = x - ∑_{s = 1}^{m} Δ^[s] x / 4 ^ s`, with `Δ` the tent map, is the
piecewise linear interpolation of `x ↦ x ^ 2` on the grid `k / 2 ^ m` of `[0, 1]`. On `[0, 1]` it
lies above `x ^ 2` by at most `4 ^ (-(m + 1))`, and a ReLU network of depth `m + 1` and width `5`
computes it on all of `ℝ`.

## Main definitions

* `TauCeti.yarotskyApprox`: the function `f_m`.

## Main statements

* `TauCeti.yarotskyApprox_sub_yarotskyApprox_succ`: `f_m - f_(m + 1) = Δ^[m + 1] / 4 ^ (m + 1)`.
* `TauCeti.yarotskyApprox_sub_sq_of_mem_Icc`: on `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`,
  `f_m x - x ^ 2 = (x - k / 2 ^ m) * ((k + 1) / 2 ^ m - x)`.
* `TauCeti.yarotskyApprox_of_mem_Icc`: on the same interval, `f_m` is the affine function
  `(2 k + 1) x / 2 ^ m - k (k + 1) / 4 ^ m`.
* `TauCeti.yarotskyApprox_natCast_div_two_pow`: `f_m (k / 2 ^ m) = (k / 2 ^ m) ^ 2` for
  `k ≤ 2 ^ m`.
* `TauCeti.yarotskyApprox_sub_sq_mem_Icc`: `0 ≤ f_m x - x ^ 2 ≤ 1 / 4 ^ (m + 1)` on `[0, 1]`.
* `TauCeti.reluNetComputes_yarotskyApprox`: a ReLU network of depth `m + 1` whose hidden layers
  all have width `5` computes `f_m`.

## References

* Dmitry Yarotsky, *Error bounds for approximations with deep ReLU networks*, Neural Networks 94
  (2017); arXiv:1610.01145v3, proof of Proposition 2, pp. 7-8, and Figure 2(c).
* Matus Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 (v0.0-e7150f2d),
  Theorem 5.2, p. 40.
-/

public section

open Set Matrix

namespace TauCeti

/-- Yarotsky's approximation `x - ∑_{s = 1}^{m} tent^[s] x / 4 ^ s` of `x ↦ x ^ 2`. -/
noncomputable def yarotskyApprox (m : ℕ) (x : ℝ) : ℝ :=
  x - ∑ s ∈ Finset.range m, tent^[s + 1] x / 4 ^ (s + 1)

/-- The approximation of order `0` is the identity. -/
@[simp] theorem yarotskyApprox_zero (x : ℝ) : yarotskyApprox 0 x = x := by
  simp [yarotskyApprox]

/-- Every approximation vanishes at `0`. -/
@[simp] theorem yarotskyApprox_apply_zero (m : ℕ) : yarotskyApprox m 0 = 0 := by
  simp [yarotskyApprox]

/-- The recursion `f_(m + 1) = f_m - tent^[m + 1] / 4 ^ (m + 1)`. -/
theorem yarotskyApprox_succ (m : ℕ) (x : ℝ) :
    yarotskyApprox (m + 1) x = yarotskyApprox m x - tent^[m + 1] x / 4 ^ (m + 1) := by
  simp only [yarotskyApprox, Finset.sum_range_succ]
  ring

/-- Two consecutive approximations differ by `tent^[m + 1] / 4 ^ (m + 1)`. -/
theorem yarotskyApprox_sub_yarotskyApprox_succ (m : ℕ) (x : ℝ) :
    yarotskyApprox m x - yarotskyApprox (m + 1) x = tent^[m + 1] x / 4 ^ (m + 1) := by
  rw [yarotskyApprox_succ]
  ring

/-- `4 ^ (m + 1) = 4 * (2 ^ m) ^ 2`. -/
private theorem four_pow_succ_eq (m : ℕ) : (4 : ℝ) ^ (m + 1) = 4 * (2 ^ m) ^ 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

/-- On the dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`, the error of
`yarotskyApprox m` is `(x - k / 2 ^ m) * ((k + 1) / 2 ^ m - x)`. -/
theorem yarotskyApprox_sub_sq_of_mem_Icc {m k : ℕ} (hk : k < 2 ^ m) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) / 2 ^ m) ((k + 1) / 2 ^ m)) :
    yarotskyApprox m x - x ^ 2 = (x - k / 2 ^ m) * ((k + 1) / 2 ^ m - x) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    rw [yarotskyApprox_zero]
    simp only [pow_zero, div_one, Nat.cast_zero]
    ring
  | succ m ih =>
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have hpow : (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    obtain ⟨j, hj⟩ := Nat.even_or_odd' k
    have hj' : j < 2 ^ m := by
      rw [pow_succ] at hk
      rcases hj with rfl | rfl <;> omega
    -- `x` lies in the parent interval of index `j = k / 2`.
    have hxj : x ∈ Icc ((j : ℝ) / 2 ^ m) ((j + 1) / 2 ^ m) := by
      obtain ⟨h1, h1'⟩ := hx
      rw [hpow, div_le_iff₀ (by positivity)] at h1
      rw [hpow, le_div_iff₀ (by positivity)] at h1'
      constructor
      · rw [div_le_iff₀ h2]
        rcases hj with rfl | rfl <;> push_cast at h1 <;> linarith
      · rw [le_div_iff₀ h2]
        rcases hj with rfl | rfl <;> push_cast at h1' <;> linarith
    have e : yarotskyApprox m x = x ^ 2 + (x - j / 2 ^ m) * ((j + 1) / 2 ^ m - x) := by
      linarith [ih hj' hxj]
    rw [yarotskyApprox_succ, tent_iterate_of_mem_Icc hk hx, e, four_pow_succ_eq, hpow]
    rcases hj with rfl | rfl
    · simp only [even_two_mul j, ↓reduceIte]
      push_cast
      field_simp
      ring
    · simp only [Nat.not_even_iff_odd.2 (odd_two_mul_add_one j), ↓reduceIte]
      push_cast
      field_simp
      ring

/-- On the dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`, `yarotskyApprox m` is
the affine function `(2 k + 1) x / 2 ^ m - k (k + 1) / 4 ^ m`, the chord of `x ↦ x ^ 2` between
the ends of the interval. -/
theorem yarotskyApprox_of_mem_Icc {m k : ℕ} (hk : k < 2 ^ m) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) / 2 ^ m) ((k + 1) / 2 ^ m)) :
    yarotskyApprox m x = (2 * k + 1) * x / 2 ^ m - k * (k + 1) / 4 ^ m := by
  have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring
  rw [eq_add_of_sub_eq (yarotskyApprox_sub_sq_of_mem_Icc hk hx), h4]
  field_simp
  ring

/-- At the grid points `k / 2 ^ m` of `[0, 1]`, `yarotskyApprox m` agrees with `x ↦ x ^ 2`. -/
theorem yarotskyApprox_natCast_div_two_pow {m k : ℕ} (hk : k ≤ 2 ^ m) :
    yarotskyApprox m ((k : ℝ) / 2 ^ m) = ((k : ℝ) / 2 ^ m) ^ 2 := by
  rcases k with _ | j
  · simp
  · have hx : ((j + 1 : ℕ) : ℝ) / 2 ^ m ∈ Icc ((j : ℝ) / 2 ^ m) ((j + 1) / 2 ^ m) := by
      push_cast
      exact ⟨by gcongr; linarith, le_rfl⟩
    have h := yarotskyApprox_sub_sq_of_mem_Icc (by omega) hx
    push_cast at h ⊢
    rw [sub_self, mul_zero, sub_eq_zero] at h
    exact h

/-- Yarotsky's error bound: on `[0, 1]`, `yarotskyApprox m` lies above `x ^ 2` by at most
`1 / 4 ^ (m + 1)`. -/
theorem yarotskyApprox_sub_sq_mem_Icc (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    yarotskyApprox m x - x ^ 2 ∈ Icc (0 : ℝ) (1 / 4 ^ (m + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  -- `x` lies in a dyadic interval of index `k < 2 ^ m`.
  obtain ⟨k, hk, hkx⟩ : ∃ k : ℕ, k < 2 ^ m ∧ x ∈ Icc ((k : ℝ) / 2 ^ m) ((k + 1) / 2 ^ m) := by
    rcases hx.2.lt_or_eq with hx1 | rfl
    · refine ⟨⌊2 ^ m * x⌋₊, ?_, ?_, ?_⟩
      · have : 2 ^ m * x < ((2 ^ m : ℕ) : ℝ) := by
          push_cast
          nlinarith
        exact (Nat.floor_lt (by nlinarith [hx.1])).2 this
      · rw [div_le_iff₀ h2, mul_comm]
        exact Nat.floor_le (by nlinarith [hx.1])
      · rw [le_div_iff₀ h2, mul_comm]
        exact (Nat.lt_floor_add_one _).le
    · have hone : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hcast : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = 2 ^ m := by
        rw [Nat.cast_sub hone]
        push_cast
        ring
      refine ⟨2 ^ m - 1, by omega, ?_, ?_⟩
      · rw [div_le_iff₀ h2]
        linarith
      · rw [hcast, div_self h2.ne']
  rw [yarotskyApprox_sub_sq_of_mem_Icc hk hkx]
  have hba : ((k : ℝ) + 1) / 2 ^ m - k / 2 ^ m = 1 / 2 ^ m := by
    field_simp
    ring
  have hq : 1 / (4 : ℝ) ^ (m + 1) = (1 / 2 ^ m) ^ 2 / 4 := by
    rw [four_pow_succ_eq]
    field_simp
  rw [hq, ← hba]
  exact ⟨mul_nonneg (sub_nonneg.2 hkx.1) (sub_nonneg.2 hkx.2),
    by nlinarith [sq_nonneg (x - ((k : ℝ) / 2 ^ m + ((k : ℝ) + 1) / 2 ^ m) / 2)]⟩

/-- The check `m = 1`, `x = 1 / 4`: the error is `1 / 16`, the bound `1 / 4 ^ 2`. -/
example : yarotskyApprox 1 (1 / 4) - (1 / 4) ^ 2 = 1 / 16 := by
  rw [yarotskyApprox_sub_sq_of_mem_Icc (k := 0) (by norm_num) ⟨by norm_num, by norm_num⟩]
  norm_num

/-! ### A network for the approximation -/

/-- One block of Yarotsky's network: a ReLU network of depth `2` with hidden units `σ(a)`,
`σ(-a)`, `σ(y)`, `σ(y - 1/2)` and `σ(y - 1)` maps `(a, y)` to `(a - tent y / c, tent y)`. -/
theorem reluNetRealizes_sub_tent_div_tent (c : ℝ) :
    ReLUNetRealizes ![2, 5, 2] fun z : Fin 2 → ℝ => ![z 0 - tent (z 1) / c, tent (z 1)] := by
  rw [← Fin.cons_vecCons, reluNetRealizes_cons_iff one_ne_zero]
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin 2) (Fin 5) ℝ,
      V = !![1, -1, -2 / c, 4 / c, -2 / c; 0, 0, 2, -4, 2] := ⟨_, rfl⟩
  refine ⟨!![1, 0; -1, 0; 0, 1; 0, 1; 0, 1], ![0, 0, 0, -(1 / 2), -1], fun u => V *ᵥ u + 0,
    reluNetRealizes_depth_one_iff.2 ⟨rfl, rfl, V, 0, fun _ => rfl⟩, fun z => ?_⟩
  have h : max 0 (z 0) - max 0 (-z 0) = z 0 := by
    rw [max_comm 0, max_comm 0]
    exact max_zero_sub_max_neg_zero_eq_self (z 0)
  funext i
  fin_cases i
  · simp only [Fin.isValue, tent_def, one_div, Fin.zero_eta, cons_val_zero, hV, mulVec,
      dotProduct, of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_two, cons_val_one,
      cons_mulVec, Fin.sum_univ_five, one_mul, zero_mul, add_zero, neg_mul, cons_val, zero_add,
      empty_mulVec, Pi.add_apply, Pi.zero_apply]
    linear_combination -h
  · simp [hV, Matrix.mulVec, dotProduct, Fin.sum_univ_five, tent_def, sub_eq_add_neg]

/-- The pair `(yarotskyApprox m x, tent^[m] x)` is realized by a ReLU network of depth `m + 1`
whose hidden layers all have width `5`. -/
theorem reluNetRealizes_yarotskyApprox_tent_iterate (m : ℕ) :
    ReLUNetRealizes
      (fun i : Fin (m + 2) => if i = 0 then 1 else if i = Fin.last (m + 1) then 2 else 5)
      fun x : Fin 1 → ℝ => ![yarotskyApprox m (x 0), tent^[m] (x 0)] := by
  induction m with
  | zero =>
    refine reluNetRealizes_depth_one_iff.2 ⟨by decide, by decide, !![1; 1], 0, fun x => ?_⟩
    funext i
    fin_cases i <;> simp [dotProduct]
  | succ m ih =>
    have h := (reluNetRealizes_sub_tent_div_tent (4 ^ (m + 1))).comp ih (by omega)
    have hfun : ((fun z : Fin 2 → ℝ => ![z 0 - tent (z 1) / 4 ^ (m + 1), tent (z 1)]) ∘
        fun x : Fin 1 → ℝ => ![yarotskyApprox m (x 0), tent^[m] (x 0)]) =
        fun x : Fin 1 → ℝ => ![yarotskyApprox (m + 1) (x 0), tent^[m + 1] (x 0)] := by
      funext x i
      fin_cases i <;> simp [yarotskyApprox_succ, Function.iterate_succ_apply']
    rw [hfun] at h
    refine h.congr_widths rfl fun i => ?_
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ : (∃ j : Fin (m + 1), i = Fin.castAdd 2 j) ∨
        ∃ j : Fin 2, i = Fin.natAdd (m + 1) j :=
      Fin.addCases (m := m + 1) (n := 2) (fun j => .inl ⟨j, rfl⟩) (fun j => .inr ⟨j, rfl⟩) i
    · rw [Fin.append_left]
      simp only [Fin.init, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc,
        Fin.val_zero, Fin.val_last]
      have := j.isLt
      split_ifs <;> omega
    · rw [Fin.append_right]
      fin_cases j <;> simp [Fin.ext_iff, Fin.tail]

/-- `yarotskyApprox m` is computed by a ReLU network of depth `m + 1` whose hidden layers have
width `5`: hidden layer `i` holds `σ(±a)` for `a = yarotskyApprox (i - 1) x` and the three units
of `tent` at `tent^[i - 1] x`. -/
theorem reluNetComputes_yarotskyApprox (m : ℕ) :
    ReLUNetComputes (fun i : Fin (m + 2) => if i = 0 ∨ i = Fin.last (m + 1) then 1 else 5)
      (fun x : Fin 1 → ℝ => yarotskyApprox m (x 0)) := by
  have h := (reluNetRealizes_yarotskyApprox_tent_iterate m).affine_comp (by omega)
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) 0
  have hfun : (fun x : Fin 1 → ℝ => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ
      ![yarotskyApprox m (x 0), tent^[m] (x 0)] + 0) = fun x _ => yarotskyApprox m (x 0) := by
    funext x i
    simp
  rw [hfun] at h
  refine reluNetComputes_iff_reluNetRealizes.2 (h.congr_widths rfl fun i => ?_)
  rcases eq_or_ne i (Fin.last (m + 1)) with rfl | hi
  · simp
  · rw [Function.update_of_ne hi]
    simp [hi]

end TauCeti
