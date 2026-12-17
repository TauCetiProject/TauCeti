/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Falling factorials of proportional sequences

A fixed shift of a natural count and each of the fixed offsets in its falling factorial have
vanishing effect after scaling by a denominator tending to infinity. This also applies when
the ratio tends to zero and the numerator itself may stay bounded.

Dividing the order-`k + 1` falling factorial of an eventually positive count by the count
removes its first factor, leaving the order-`k` falling factorial of the count minus one.
-/

public section

open Filter
open scoped Topology

/-- If `p i / d i → y` and `d i → ∞`, the order-`k` falling factorial of `p i - r`, divided
by `(d i)^k`, tends to `y^k` for each fixed shift `r` and order `k`. -/
theorem Filter.Tendsto.natCast_descFactorial_sub_div_pow {ι 𝕜 : Type*} {l : Filter ι}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    {p : ι → ℕ} {d : ι → 𝕜} {y : 𝕜} (hd : Tendsto d l atTop)
    (hy : Tendsto (fun i ↦ (p i : 𝕜) / d i) l (𝓝 y)) (r k : ℕ) :
    Tendsto (fun i ↦ ((p i - r).descFactorial k : 𝕜) / d i ^ k) l (𝓝 (y ^ k)) := by
  have hoffset (s : ℕ) : Tendsto (fun i ↦ ((p i - s : ℕ) : 𝕜) / d i) l (𝓝 y) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun i ↦ (p i : 𝕜) / d i - (s : 𝕜) / d i) ?_ hy ?_ ?_
    · simpa only [sub_zero] using hy.sub (hd.const_div_atTop (s : 𝕜))
    · filter_upwards [hd.eventually_ge_atTop 0] with i hi
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hi
      by_cases hs : s ≤ p i
      · rw [Nat.cast_sub hs]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, sub_nonpos]
        exact_mod_cast (by omega : p i ≤ s)
    · filter_upwards [hd.eventually_ge_atTop 0] with i hi
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hi
  have hprod := tendsto_finsetProd (Finset.range k) fun j _ ↦ hoffset (r + j)
  rw [Finset.prod_const, Finset.card_range] at hprod
  refine hprod.congr fun i ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  simp only [Nat.sub_sub]

/-- If `p i / d i → y`, `d i → ∞` and `p i` is eventually positive, the order-`k + 1` falling
factorial of `p i`, divided by `p i * (d i)^k`, tends to `y^k`. The first factor `p i` cancels,
so this holds even when `p i` stays bounded and `y = 0`. -/
theorem Filter.Tendsto.natCast_descFactorial_add_one_div_mul_pow {ι 𝕜 : Type*} {l : Filter ι}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    {p : ι → ℕ} {d : ι → 𝕜} {y : 𝕜} (hd : Tendsto d l atTop) (hp : ∀ᶠ i in l, p i ≠ 0)
    (hy : Tendsto (fun i ↦ (p i : 𝕜) / d i) l (𝓝 y)) (k : ℕ) :
    Tendsto (fun i ↦ ((p i).descFactorial (k + 1) : 𝕜) / (p i * d i ^ k)) l (𝓝 (y ^ k)) := by
  refine (hd.natCast_descFactorial_sub_div_pow hy 1 k).congr' ?_
  filter_upwards [hp] with i hi
  have h := Nat.succ_descFactorial_succ (p i - 1) k
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)] at h
  rw [h, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hi)]

/-- For each fixed `m`, the normalized falling factorial
`n⁻¹ n.descFactorial (m + 1) n⁻ᵐ` tends to `1` in `ℂ`. -/
theorem TauCeti.tendsto_natCast_inv_mul_descFactorial_succ_mul_inv_pow (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * (n.descFactorial (m + 1) : ℂ) * (n : ℂ)⁻¹ ^ m) atTop
      (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).natCast_descFactorial_add_one_div_mul_pow
    (p := fun n ↦ n) (y := 1) (eventually_ne_atTop 0) ?_ m
  · rw [one_pow] at h
    refine (Complex.continuous_ofReal.tendsto 1 |>.comp h).congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · exact tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn ↦ by
      simp [div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
