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
(`ContDiffOn.eventually_card_le_of_iteratedDeriv_ne_zero`). If `f` took integer values at `m + 1`
integers of such a window, the interpolation error of `f` at one of them, with the others as
nodes, would be a nonzero rational number whose denominator divides the product of the `m (m - 1)`
differences of the nodes, so multiplied by this product it would be at least `1` in absolute value.
But with `H = x ^ β` the product is at most `H ^ (m (m - 1))`, and by Cauchy's interpolation error
formula the error is at most `C H ^ m / x`; since `H ^ (m ^ 2) = √x`, clearing the denominators
leaves at most `C / √x`, which is less than `1` for large `x`.

This is the analytic estimate of Hilbert and Dörge in the proof of Hilbert's irreducibility
theorem over `ℚ`, where `f` is the real or imaginary part of a Puiseux branch at infinity of a
plane curve. When instead the `m`-th derivative vanishes identically, `f` is a polynomial of
degree less than `m`: see `ContDiffOn.eq_eval_interpolate_of_iteratedDeriv_eq_zero`.

## Main results

* `ContDiffOn.eventually_card_le_of_iteratedDeriv_ne_zero`: few integer values in short windows.

## References

* P. Dèbes, *Arithmétique des revêtements de la droite*, §5.2.3, Théorème 5.2.9.
* J.-P. Serre, *Lectures on the Mordell–Weil theorem*, §9.6.
-/

public section

open Finset Polynomial Lagrange Set Filter
open scoped Nat

namespace TauCeti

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
theorem _root_.ContDiffOn.eventually_card_le_of_iteratedDeriv_ne_zero {f : ℝ → ℝ} {m : ℕ} {T C : ℝ}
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
  have hdist (i : ℤ) (hi : i ∈ s) (j : ℤ) (hj : j ∈ s) : |(i : ℝ) - j| ≤ H := by
    simpa [Real.dist_eq] using Real.dist_le_of_mem_Icc (hmem i hi) (hmem j hj)
  have hIcc : Icc x (x + H) ⊆ Ioi T := fun y hy ↦ hT.trans_le hy.1
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_interpolate_eq (v := fun i : ℤ ↦ (i : ℝ))
    (by rw [hcard₀]; exact hf.mono hIcc) (fun i _ j _ h ↦ Int.cast_injective h)
    (fun i hi ↦ hmem i (hs₀ hi)) (hmem z hzs)
  rw [hcard₀, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    ((hf.contDiffAt (Ioi_mem_nhds (hIcc hξ))).of_le le_rfl) hξ] at herr
  -- The error, times the product of the differences of the nodes, is a nonzero integer...
  have hone := one_le_abs_prod_prod_erase_sub_mul_sub_eval_interpolate
    (v := fun i : ℤ ↦ i) (r := f ∘ fun i : ℤ ↦ (i : ℝ)) (injOn_id _)
    (fun t ht ↦ (hs t (hs₀ ht)).2.2) (hs z hzs).2.2
    (sub_ne_zero.mp (herr ▸ mul_ne_zero (div_ne_zero (hne ξ (hIcc hξ)) (by positivity))
      (eval_nodal_not_at_node fun i hi h ↦ hz₀ (by rwa [Int.cast_injective h]))))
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
    exact abs_eval_nodal_le fun i hi ↦ hdist z hzs i (hs₀ hi)
  have hQle := abs_prod_prod_erase_sub_le fun i hi j hj ↦ hdist i (hs₀ hi) j (hs₀ hj)
  rw [hcard₀] at hQle
  rw [herr, abs_mul, abs_mul] at hone
  linarith [abs_mul_mul_lt_one h1 hC ((le_max_right _ _).trans_lt hx) hQle hderiv hnodal]

end TauCeti
