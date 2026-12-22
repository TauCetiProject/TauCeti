/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.LinearAlgebra.Lagrange

/-!
# Integer values of functions with a small nonvanishing derivative

Let `f : ℝ → ℝ` have an `m`-th derivative that never vanishes and is at most `C / t` in absolute
value for large `t`. Then `f` takes integer values at no more than `m` of the integers in a
window `[x, x + x ^ β]`, `β = 1 / (2 m²)`, once `x` is large
(`TauCeti.eventually_card_le_of_iteratedDeriv_ne_zero`). If `f` took integer values at `m + 1`
integers of such a window, the interpolation error of `f` at one of them, with the others as
nodes, would be a nonzero rational number whose denominator divides a product of differences of
the nodes, hence at least `x ^ (-1 / 2)` in absolute value; but by Cauchy's interpolation error
formula it is at most `C x ^ (-1 / 2) / x ^ (1 / 2)`.

This is the analytic estimate of Hilbert and Dörge in the proof of Hilbert's irreducibility
theorem over `ℚ`, where `f` is the real or imaginary part of a Puiseux branch at infinity of a
plane curve. When instead the `m`-th derivative vanishes identically, `f` is a polynomial of
degree less than `m`: it agrees with its interpolant at any `m` nodes
(`TauCeti.eq_eval_interpolate_of_iteratedDeriv_eq_zero`).

## Main results

* `TauCeti.eventually_card_le_of_iteratedDeriv_ne_zero`: few integer values in short windows.
* `TauCeti.eq_eval_interpolate_of_iteratedDeriv_eq_zero`: a function whose `m`-th derivative
  vanishes on a half-line is its interpolant at any `m` nodes there.

## References

* P. Dèbes, *Arithmétique des revêtements de la droite*, §5.2.3, Théorème 5.2.9.
* J.-P. Serre, *Lectures on the Mordell–Weil theorem*, §9.6.
-/

public section

open Finset Polynomial Lagrange Set Filter
open scoped Nat

namespace TauCeti

/-- Clearing the denominators of the Lagrange interpolant at integer nodes with integer values:
multiplied by the product of all the differences `i - j` of distinct nodes, its value at an
integer is an integer. -/
private theorem exists_int_eq_prod_mul_eval_interpolate (s : Finset ℤ) (r : ℤ → ℤ) (z : ℤ) :
    ∃ k : ℤ, (∏ i ∈ s, ∏ j ∈ s.erase i, ((i : ℝ) - j)) *
      (interpolate s (fun i : ℤ ↦ (i : ℝ)) fun i ↦ (r i : ℝ)).eval (z : ℝ) = k := by
  refine ⟨∑ i ∈ s, r i * (∏ j ∈ s.erase i, (z - j)) * ∏ k ∈ s.erase i, ∏ j ∈ s.erase k, (k - j),
    ?_⟩
  rw [interpolate_apply, eval_finsetSum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : (∏ j ∈ s.erase i, ((i : ℝ) - j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (by exact_mod_cast (ne_of_mem_erase hj).symm)
  rw [eval_mul, eval_C, Lagrange.eval_basis, ← Finset.mul_prod_erase s _ hi,
    Finset.prod_div_distrib]
  field_simp

/-- The product of the differences of `m` distinct points of an interval of length `H ≥ 0` is at
most `H ^ (m (m - 1))` in absolute value. -/
private theorem abs_prod_prod_sub_le {s : Finset ℤ} {x H : ℝ}
    (hs : ∀ i ∈ s, x ≤ (i : ℝ) ∧ (i : ℝ) ≤ x + H) :
    |∏ i ∈ s, ∏ j ∈ s.erase i, ((i : ℝ) - j)| ≤ H ^ (#s * (#s - 1)) := by
  rw [Finset.abs_prod, pow_mul', ← prod_const (b := H ^ (#s - 1))]
  refine prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
  rw [Finset.abs_prod, ← card_erase_of_mem hi, ← prod_const (b := H)]
  refine prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j hj ↦ ?_
  have := hs i hi
  have := hs j (mem_of_mem_erase hj)
  rw [abs_le]
  constructor <;> linarith

/-- If `f` takes integer values at the integer nodes `s` and at the integer `z`, then the
interpolation error of `f` at `z`, multiplied by the product of the differences of the nodes, is
an integer; so it is at least `1` in absolute value unless the error vanishes. -/
private theorem one_le_abs_prod_mul_sub_eval_interpolate {s : Finset ℤ} {f : ℝ → ℝ} {z : ℤ}
    (hs : ∀ t ∈ s, ∃ k : ℤ, f t = k) (hz : ∃ k : ℤ, f z = k)
    (hne : f z - (interpolate s (fun i : ℤ ↦ (i : ℝ)) (f ∘ fun i : ℤ ↦ (i : ℝ))).eval (z : ℝ) ≠
      0) :
    1 ≤ |(∏ i ∈ s, ∏ j ∈ s.erase i, ((i : ℝ) - j)) *
      (f z - (interpolate s (fun i : ℤ ↦ (i : ℝ)) (f ∘ fun i : ℤ ↦ (i : ℝ))).eval (z : ℝ))| := by
  classical
  choose r hr using hs
  obtain ⟨rz, hrz⟩ := hz
  have hvals : interpolate s (fun i : ℤ ↦ (i : ℝ)) (f ∘ fun i : ℤ ↦ (i : ℝ)) =
      interpolate s (fun i : ℤ ↦ (i : ℝ)) fun i ↦ ((if h : i ∈ s then r i h else 0 : ℤ) : ℝ) :=
    interpolate_eq_of_values_eq_on _ _ fun i hi ↦ by simp [hi, hr i hi]
  obtain ⟨k, hk⟩ := exists_int_eq_prod_mul_eval_interpolate s
    (fun i ↦ if h : i ∈ s then r i h else 0) z
  have hQ0 : (∏ i ∈ s, ∏ j ∈ s.erase i, ((i : ℝ) - j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_mem_erase hj).symm)
  have hint : (∏ i ∈ s, ∏ j ∈ s.erase i, ((i : ℝ) - j)) *
      (f z - (interpolate s (fun i : ℤ ↦ (i : ℝ)) (f ∘ fun i : ℤ ↦ (i : ℝ))).eval (z : ℝ)) =
        ((∏ i ∈ s, ∏ j ∈ s.erase i, (i - j)) * rz - k : ℤ) := by
    rw [hvals, mul_sub, hk, hrz]
    push_cast
    ring
  rw [hint]
  exact_mod_cast Int.one_le_abs (by exact_mod_cast hint ▸ mul_ne_zero hQ0 hne)

/-- With `H = x ^ (1 / (2 m²))` and `x ≥ 1`, `H ^ (m (m - 1)) H ^ m ≤ √x`. -/
private theorem rpow_pow_mul_rpow_pow_le_sqrt {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    (x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ (m * (m - 1)) * (x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ m ≤ √x := by
  rw [← pow_add]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_sqrt.mpr hx
  · have hmm : m * (m - 1) + m = m ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
      simp only [zero_add, Nat.add_sub_cancel]
      ring_nf
    rw [hmm, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hx), Real.sqrt_eq_rpow]
    refine le_of_eq (congrArg (x ^ ·) ?_)
    push_cast
    field_simp

/-- **The final estimate.** With `H = x ^ (1 / (2 m²))`, `x > 1` and `0 ≤ C`, `C² < x`, a product
of numbers bounded by `H ^ (m (m - 1))`, `C / x` and `H ^ m` is at most `C / √x < 1`. -/
private theorem abs_mul_mul_lt_one {x C a b c : ℝ} {m : ℕ} (h1 : 1 < x) (hC : 0 ≤ C)
    (hxC : C ^ 2 < x) (ha : |a| ≤ (x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ (m * (m - 1)))
    (hb : |b| ≤ C / x) (hc : |c| ≤ (x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ m) : |a| * (|b| * |c|) < 1 := by
  have hx0 : 0 < x := zero_lt_one.trans h1
  have hlt : C / x * √x < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hx0]
    calc C * √x < √x * √x := by
          gcongr
          exact (Real.lt_sqrt hC).mpr hxC
      _ = x := Real.mul_self_sqrt hx0.le
  calc |a| * (|b| * |c|)
      ≤ (x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ (m * (m - 1)) * (C / x * (x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ m) := by
        gcongr
    _ = C / x * ((x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ (m * (m - 1)) * (x ^ (2 * (m : ℝ) ^ 2)⁻¹) ^ m) := by
        ring
    _ ≤ C / x * √x := by gcongr; exact rpow_pow_mul_rpow_pow_le_sqrt h1.le m
    _ < 1 := hlt

/-- **Hilbert's estimate for integer values.** Let `f` be `m` times continuously differentiable on
`(T, ∞)`, with an `m`-th derivative that does not vanish there and is at most `C / t` in absolute
value at every `t > T`. Then for every large `x`, at most `m` of the integers `t` in the window
`[x, x + x ^ β]`, `β = 1 / (2 m²)`, have an integer value `f t`. -/
theorem eventually_card_le_of_iteratedDeriv_ne_zero {f : ℝ → ℝ} {m : ℕ} {T C : ℝ}
    (hf : ContDiffOn ℝ m f (Ioi T)) (hne : ∀ t > T, iteratedDeriv m f t ≠ 0)
    (hle : ∀ t > T, |iteratedDeriv m f t| ≤ C / t) :
    ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℤ, (∀ t ∈ s, x ≤ t ∧ (t : ℝ) ≤ x + x ^ (2 * (m : ℝ) ^ 2)⁻¹ ∧
      ∃ k : ℤ, f t = k) → #s ≤ m := by
  filter_upwards [eventually_gt_atTop (max (max T 1) (C ^ 2))] with x hx s hs
  have hT : T < x := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx
  have h1 : 1 < x := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hx
  have hx0 : 0 < x := zero_lt_one.trans h1
  set H := x ^ (2 * (m : ℝ) ^ 2)⁻¹
  have hH0 : 0 < H := Real.rpow_pos_of_pos hx0 _
  by_contra! hcard
  -- Interpolate at `m` of the integers, and compare with the value at another one, `z`.
  obtain ⟨s₀, hs₀, hcard₀⟩ := exists_subset_card_eq hcard.le
  obtain ⟨z, hzs, hz₀⟩ : ∃ z ∈ s, z ∉ s₀ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs₀, fun h ↦ by rw [h] at hcard₀; omega⟩)
  have hmem (t : ℤ) (ht : t ∈ s) : (t : ℝ) ∈ Icc x (x + H) := ⟨(hs t ht).1, (hs t ht).2.1⟩
  have hIcc : Icc x (x + H) ⊆ Ioi T := fun y hy ↦ hT.trans_le hy.1
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_interpolate_eq (v := fun i : ℤ ↦ (i : ℝ))
    (by rw [hcard₀]; exact hf.mono hIcc) (fun i _ j _ h ↦ Int.cast_injective h)
    (fun i hi ↦ hmem i (hs₀ hi)) (hmem z hzs)
  rw [hcard₀, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    ((hf.contDiffAt (Ioi_mem_nhds (hIcc hξ))).of_le le_rfl) hξ] at herr
  -- The error, times the product of the differences of the nodes, is a nonzero integer...
  have hone := one_le_abs_prod_mul_sub_eval_interpolate (fun t ht ↦ (hs t (hs₀ ht)).2.2)
    (hs z hzs).2.2 (herr ▸ mul_ne_zero (div_ne_zero (hne ξ (hIcc hξ)) (by positivity))
      (eval_nodal_not_at_node fun i hi h ↦ hz₀ (Int.cast_injective h ▸ hi)))
  -- ... but it is at most `H ^ (m (m - 1)) · (C / x) · H ^ m ≤ C / √x < 1`.
  have hC : 0 ≤ C := by
    by_contra! hC
    linarith [abs_nonneg (iteratedDeriv m f ξ), hle ξ (hIcc hξ),
      div_neg_of_neg_of_pos hC (hx0.trans_le hξ.1)]
  have hderiv : |iteratedDeriv m f ξ / (m ! : ℝ)| ≤ C / x := by
    rw [abs_div, Nat.abs_cast]
    have hfac : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
    refine (div_le_self (abs_nonneg _) hfac).trans ((hle ξ (hIcc hξ)).trans ?_)
    exact div_le_div_of_nonneg_left hC hx0 hξ.1
  have hnodal : |(nodal s₀ fun i : ℤ ↦ (i : ℝ)).eval (z : ℝ)| ≤ H ^ m := by
    rw [← hcard₀]
    refine abs_eval_nodal_le fun i hi ↦ ?_
    have hi' := hmem i (hs₀ hi)
    have hz' := hmem z hzs
    rw [abs_le]
    constructor <;> linarith [hi'.1, hi'.2, hz'.1, hz'.2]
  have hQle := abs_prod_prod_sub_le fun i hi ↦ hmem i (hs₀ hi)
  rw [hcard₀] at hQle
  rw [herr, abs_mul, abs_mul] at hone
  linarith [abs_mul_mul_lt_one h1 hC ((le_max_right _ _).trans_lt hx) hQle hderiv hnodal]

/-- **A vanishing derivative forces a polynomial.** If the `m`-th derivative of a function `f`,
`m` times continuously differentiable on `(T, ∞)`, vanishes there, then on `(T, ∞)` the function
`f` agrees with its Lagrange interpolant at any `m` distinct nodes in `(T, ∞)`. -/
theorem eq_eval_interpolate_of_iteratedDeriv_eq_zero {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v : ι → ℝ} {f : ℝ → ℝ} {T : ℝ} (hf : ContDiffOn ℝ #s f (Ioi T))
    (h0 : ∀ t > T, iteratedDeriv #s f t = 0) (hv : InjOn v s) (hvT : ∀ i ∈ s, T < v i) {x : ℝ}
    (hx : T < x) : f x = (interpolate s v (f ∘ v)).eval x := by
  set S : Finset ℝ := insert x (s.image v)
  have hS : S.Nonempty := insert_nonempty _ _
  have hST : ∀ y ∈ S, T < y := by
    simp only [S, Finset.mem_insert, Finset.mem_image]
    rintro y (rfl | ⟨i, hi, rfl⟩)
    exacts [hx, hvT i hi]
  set a := S.min' hS
  set b := S.max' hS + 1
  have hab : a < b := (S.min'_le_max' hS).trans_lt (lt_add_one _)
  have hmem (y : ℝ) (hy : y ∈ S) : y ∈ Icc a b := ⟨S.min'_le y hy, (S.le_max' y hy).trans
    (le_add_of_nonneg_right zero_le_one)⟩
  have hsub : Icc a b ⊆ Ioi T := fun y hy ↦ (hST a (S.min'_mem hS)).trans_le hy.1
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_interpolate_eq (hf.mono hsub) hv
    (fun i hi ↦ hmem _ (mem_insert_of_mem (mem_image_of_mem v hi))) (hmem x (mem_insert_self _ _))
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hf.contDiffAt (Ioi_mem_nhds (hsub hξ))).of_le le_rfl) hξ, h0 ξ (hsub hξ), zero_div,
    zero_mul, sub_eq_zero] at herr
  exact herr

end TauCeti
