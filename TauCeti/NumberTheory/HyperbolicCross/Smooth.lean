/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HyperbolicCross.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.SpecificLimits.Log.CountingInversion
import TauCeti.NumberTheory.HyperbolicCross.Asymptotic

/-!
# The asymptotic size of the smooth hyperbolic cross

For `d ≥ 1` the number of `k ∈ ℤᵈ` with `∏ⱼ √(1 + kⱼ²) ≤ x` is asymptotic to
`2ᵈ / (d - 1)! · x (log x) ^ (d - 1)` as the real number `x` tends to infinity
(`TauCeti.tendsto_ncard_prod_sqrt_one_add_sq_le`). This is the same asymptotic size as that of the
hyperbolic cross `Γ_d(x) = {k ∈ ℤᵈ : ∏ⱼ max(1, |kⱼ|) ≤ x}`, although the two weights differ by a
factor up to `2 ^ (d / 2)`.

Since `max(1, |k|) ≤ √(1 + k²)`, the smooth cross is contained in `Γ_d(x)`. Conversely let `A ≥ 1`.
If `|kⱼ| ≥ A` for all `j`, then `∏ⱼ √(1 + kⱼ²) ≤ κ ∏ⱼ max(1, |kⱼ|)` with `κ = √(1 + A⁻²) ^ d`, so
the smooth cross contains all these `k ∈ Γ_d(x / κ)`. The other `k ∈ Γ_d(x / κ)` number at most
`d (2 A + 1) #Γ_{d - 1}(x / κ)`, which is of smaller order. Let `x`, and then `A`, tend to
infinity.
-/

public section

open Filter Finset Real Topology
open scoped Asymptotics

namespace TauCeti

/-! ### Comparison of the two weights -/

private theorem max_one_abs_le_sqrt (k : ℤ) : ((max 1 |k| : ℤ) : ℝ) ≤ √(1 + (k : ℝ) ^ 2) := by
  rw [Int.cast_max, Int.cast_one, Int.cast_abs]
  refine max_le (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (k : ℝ)])) ?_
  exact Real.abs_le_sqrt (by linarith)

private theorem sqrt_le_mul_max_one_abs {A : ℕ} (hA : 1 ≤ A) {k : ℤ} (hk : (A : ℤ) ≤ |k|) :
    √(1 + (k : ℝ) ^ 2) ≤ √(1 + ((A : ℝ) ^ 2)⁻¹) * ((max 1 |k| : ℤ) : ℝ) := by
  have hk' : (A : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have h1 : (1 : ℤ) ≤ |k| := le_trans (by exact_mod_cast hA) hk
  rw [max_eq_right h1, Int.cast_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h2 : (A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [← sq_abs (k : ℝ)]
    gcongr
  have h3 : 1 ≤ ((A : ℝ) ^ 2)⁻¹ * (k : ℝ) ^ 2 := by
    rw [inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr h2
  linarith

variable {d : ℕ}

private theorem mem_hyperbolicCross_floor {x : ℝ} (hx : 0 ≤ x) {k : Fin d → ℤ} :
    k ∈ hyperbolicCross d ⌊x⌋₊ ↔ ∏ j, ((max 1 |k j| : ℤ) : ℝ) ≤ x := by
  have h : (0 : ℤ) ≤ ∏ j, max 1 |k j| := prod_nonneg fun j _ ↦ zero_le_one.trans (le_max_left _ _)
  rw [mem_hyperbolicCross, ← Int.cast_prod, ← Int.toNat_le, Nat.le_floor_iff hx]
  exact_mod_cast Iff.of_eq (congrArg (· ≤ x) (congrArg ((↑) : ℤ → ℝ) (Int.toNat_of_nonneg h)))

/-- The smooth cross is contained in the hyperbolic cross. -/
private theorem setOf_prod_sqrt_le_subset (x : ℝ) :
    {k : Fin d → ℤ | ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x} ⊆ hyperbolicCross d ⌊x⌋₊ := fun k hk ↦ by
  have hk' : ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x := hk
  rw [mem_coe, mem_hyperbolicCross_floor ((prod_nonneg fun _ _ ↦ sqrt_nonneg _).trans hk')]
  refine le_trans (prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ max_one_abs_le_sqrt (k j)) hk'
  exact_mod_cast zero_le_one.trans (le_max_left (1 : ℤ) |k j|)

/-- For every real number `x` there are finitely many `k ∈ ℤᵈ` with `∏ⱼ √(1 + kⱼ²) ≤ x`. -/
theorem finite_setOf_prod_sqrt_one_add_sq_le (d : ℕ) (x : ℝ) :
    {k : Fin d → ℤ | ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x}.Finite :=
  (finite_toSet _).subset (setOf_prod_sqrt_le_subset x)

private theorem ncard_le_card_hyperbolicCross (x : ℝ) :
    {k : Fin d → ℤ | ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x}.ncard ≤ #(hyperbolicCross d ⌊x⌋₊) := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (setOf_prod_sqrt_le_subset x) (finite_toSet _)

/-- The elements of the hyperbolic cross with a coordinate of modulus less than `A` number at most
`d (2 A + 1) #Γ_{d - 1}(N)`. -/
private theorem card_filter_exists_abs_lt_le (r N A : ℕ) :
    #{k ∈ hyperbolicCross (r + 1) N | ∃ j, |k j| < (A : ℤ)} ≤
      (r + 1) * (2 * A + 1) * #(hyperbolicCross r N) := by
  classical
  have hsub : {k ∈ hyperbolicCross (r + 1) N | ∃ j, |k j| < (A : ℤ)} ⊆
      univ.biUnion fun j : Fin (r + 1) ↦
        (Icc (-(A : ℤ)) A ×ˢ hyperbolicCross r N).image fun p ↦ j.insertNth p.1 p.2 := by
    intro k hk
    obtain ⟨hk, j, hj⟩ := mem_filter.mp hk
    refine mem_biUnion.mpr ⟨j, mem_univ j, mem_image.mpr ⟨(k j, j.removeNth k), ?_, by simp⟩⟩
    refine mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hj.le), ?_⟩
    rw [mem_hyperbolicCross] at hk ⊢
    rw [Fin.prod_univ_succAbove _ j] at hk
    refine le_trans (le_mul_of_one_le_left ?_ (le_max_left _ _)) hk
    exact prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_left _ _)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun j _ ↦ card_image_le).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, card_product, Int.card_Icc, smul_eq_mul, mul_assoc]
  congr 2
  omega

/-- The hyperbolic cross of size `x / κ`, up to the elements with a small coordinate, is contained
in the smooth cross of size `x`. -/
private theorem card_hyperbolicCross_le_ncard_add (r : ℕ) {A : ℕ} (hA : 1 ≤ A) {x : ℝ}
    (hx : 0 ≤ x) :
    #(hyperbolicCross (r + 1) ⌊(√(1 + ((A : ℝ) ^ 2)⁻¹) ^ (r + 1))⁻¹ * x⌋₊) ≤
      {k : Fin (r + 1) → ℤ | ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x}.ncard +
        (r + 1) * (2 * A + 1) *
          #(hyperbolicCross r ⌊(√(1 + ((A : ℝ) ^ 2)⁻¹) ^ (r + 1))⁻¹ * x⌋₊) := by
  set κ : ℝ := √(1 + ((A : ℝ) ^ 2)⁻¹)
  rw [← card_filter_add_card_filter_not fun k : Fin (r + 1) → ℤ ↦ ∃ j, |k j| < (A : ℤ), add_comm]
  refine Nat.add_le_add ?_ (card_filter_exists_abs_lt_le r _ A)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun k hk ↦ ?_) (finite_setOf_prod_sqrt_one_add_sq_le _ x)
  obtain ⟨hk, hj⟩ := mem_filter.mp (mem_coe.mp hk)
  push Not at hj
  rw [mem_hyperbolicCross_floor (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity)] at hk
  calc ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ ∏ j, κ * ((max 1 |k j| : ℤ) : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ sqrt_nonneg _) fun j _ ↦ sqrt_le_mul_max_one_abs hA (hj j)
    _ = κ ^ (r + 1) * ∏ j, ((max 1 |k j| : ℤ) : ℝ) := by simp [prod_mul_distrib]
    _ ≤ x := hk

/-! ### Limits -/

/-- The asymptotic size of the hyperbolic cross at the real argument `a x`. -/
private theorem tendsto_card_hyperbolicCross_mul (r : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ (#(hyperbolicCross (r + 1) ⌊a * x⌋₊) : ℝ) / (x * log x ^ r)) atTop
      (𝓝 (2 ^ (r + 1) / r.factorial * a)) := by
  have hax : Tendsto (fun x : ℝ ↦ a * x) atTop atTop := tendsto_id.const_mul_atTop ha
  have hfl : Tendsto (fun x : ℝ ↦ ⌊a * x⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hax
  have hpos : ∀ᶠ y : ℝ in atTop, y * log y ^ r ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0] with y h1 h2
      using (mul_pos h1 (pow_pos h2 r)).ne'
  -- Replace `⌊a x⌋` by `a x`.
  have h1 : Tendsto (fun x : ℝ ↦ (⌊a * x⌋₊ * log ⌊a * x⌋₊ ^ r) / (a * x * log (a * x) ^ r)) atTop
      (𝓝 1) :=
    ((Asymptotics.isEquivalent_iff_tendsto_one hpos).mp
      (Asymptotics.isEquivalent_nat_floor.mul_log_pow tendsto_id r)).comp hax
  -- Replace `log (a x)` by `log x`.
  have h2 : Tendsto (fun x : ℝ ↦ log (a * x) / log x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := log a)).div_atTop tendsto_log_atTop |>.add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0] with x hx hlx
    rw [log_mul ha.ne' hx.ne', add_div, div_self hlx.ne']
  have h3 := (((tendsto_card_hyperbolicCross (d := r + 1) (by omega)).comp hfl).mul h1).mul
    ((h2.pow r).const_mul a)
  rw [one_pow, mul_one, mul_one, Nat.add_sub_cancel] at h3
  refine h3.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hfl).eventually hpos, hax.eventually hpos,
    eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0] with x h4 h5 hx hlx
  simp only [Function.comp_apply] at h4 ⊢
  rw [div_mul_div_cancel₀ h4, div_pow]
  have h6 : log (a * x) ^ r ≠ 0 := right_ne_zero_of_mul h5
  field

/-- The hyperbolic cross with one coordinate less is of smaller order. -/
private theorem tendsto_card_hyperbolicCross_mul_zero (r : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ (#(hyperbolicCross r ⌊a * x⌋₊) : ℝ) / (x * log x ^ r)) atTop (𝓝 0) := by
  cases r with
  | zero =>
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop 0] with x hx
      positivity
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [pow_zero, mul_one, ← one_div]
      gcongr
      exact_mod_cast card_le_one_of_subsingleton _
  | succ q =>
    have h := (tendsto_card_hyperbolicCross_mul q ha).mul (tendsto_inv_atTop_zero.comp
      tendsto_log_atTop)
    rw [mul_zero] at h
    refine h.congr fun x ↦ ?_
    simp only [Function.comp_apply]
    rw [← div_eq_mul_inv, div_div, pow_succ, mul_assoc]

/-- **The asymptotic size of the smooth hyperbolic cross**: for `d ≥ 1` and real `x → ∞`,
`#{k ∈ ℤᵈ : ∏ⱼ √(1 + kⱼ²) ≤ x} / (x (log x) ^ (d - 1)) → 2ᵈ / (d - 1)!`. -/
theorem tendsto_ncard_prod_sqrt_one_add_sq_le (hd : 1 ≤ d) :
    Tendsto (fun x : ℝ ↦ ({k : Fin d → ℤ | ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x}.ncard : ℝ) /
      (x * log x ^ (d - 1))) atTop (𝓝 (2 ^ d / (d - 1).factorial)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  set c : ℝ := 2 ^ (r + 1) / r.factorial
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < x * log x ^ r := by
    filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0] with x h1 h2
      using mul_pos h1 (pow_pos h2 r)
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- Choose `A` with `b < c / κ`.
    have hκ : Tendsto (fun A : ℕ ↦ c * (√(1 + ((A : ℝ) ^ 2)⁻¹) ^ (r + 1))⁻¹) atTop (𝓝 c) := by
      have h := (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)).const_add (1 : ℝ)
      have h' := ((h.sqrt.pow (r + 1)).inv₀ (by simp)).const_mul c
      simpa using h'
    obtain ⟨A, hbA, hA⟩ := ((hκ.eventually_const_lt hb).and (eventually_ge_atTop 1)).exists
    set a : ℝ := (√(1 + ((A : ℝ) ^ 2)⁻¹) ^ (r + 1))⁻¹ with ha
    have ha0 : 0 < a := by positivity
    have h := (tendsto_card_hyperbolicCross_mul r ha0).sub
      ((tendsto_card_hyperbolicCross_mul_zero r ha0).const_mul (((r + 1) * (2 * A + 1) : ℕ) : ℝ))
    rw [mul_zero, sub_zero] at h
    filter_upwards [h.eventually_const_lt hbA, hpos, eventually_ge_atTop 0] with x h1 h2 hx
    refine h1.trans_le ?_
    rw [mul_div_assoc', ← sub_div]
    gcongr
    rw [sub_le_iff_le_add]
    rw [ha]
    exact_mod_cast card_hyperbolicCross_le_ncard_add r hA hx
  · have h := tendsto_card_hyperbolicCross_mul r one_pos
    simp only [mul_one, one_mul] at h
    filter_upwards [h.eventually_lt_const hb, hpos] with x h1 h2
    refine lt_of_le_of_lt ?_ h1
    gcongr
    exact ncard_le_card_hyperbolicCross x

end TauCeti
