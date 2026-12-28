/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Erf.LargeArgument

/-!
# The inverse error function near `1`

As `x → 0+`, with (DLMF 7.17.5 and 7.17.6)

`u = −2/ln(π x² ln(1/x))` and `v = ln ln(1/x) − 2 + ln π`,

the inverse complementary error function `inverfc x = erfInv (1 − x)` has the expansion
(DLMF 7.17.3 and 7.17.4)

`inverfc x ∼ u^{−1/2} (1 + (v/8) u² − ((v² + 6v − 6)/32) u³ + ((4v³ + 27v² + 108v − 300)/384) u⁴)`.

Since `v → ∞`, the coefficients are unbounded and this is not a Poincaré expansion in powers
of `u`. The remainder after `N` terms is `O(u^{N−1/2} (1 + |v|)^N)`, where `u (1 + |v|) → 0`.

Put `y = inverfc x` and `L = ln(1/x)`. The expansion DLMF 7.12.1 of `erfc y` gives
`L = y² + ln y + ½ ln π − ℓ(y)`, where `ℓ` has an expansion in powers of `y^{−2}`. In terms of
`δ = y² u − 1` this is the equation `δ = u (½ ln(1 + u(v+2)/2) − ½ ln(1 + δ) + ℓ(y))`, whose right
side has the factor `u`, so that it determines the expansion of `δ`.

## Main results

* `Real.erfInv_one_sub_isBigO`: the expansion DLMF 7.17.3 with the coefficients of DLMF 7.17.4.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.17(iii)](https://dlmf.nist.gov/7.17.iii).
-/

public section

open Asymptotics Filter Finset TauCeti.Real Topology

open scoped Real

namespace Real

variable {α : Type*} {l : Filter α}

/-! ### Elementary expansions -/

/-- The Taylor expansion of `log (1 - ·)` at `0`, along a function that tends to `0`. -/
private theorem isBigO_sum_add_log_one_sub {r : α → ℝ} (hr : Tendsto r l (𝓝 0)) (n : ℕ) :
    (fun a => ∑ i ∈ range n, r a ^ (i + 1) / (i + 1) + log (1 - r a))
      =O[l] fun a => r a ^ (n + 1) := by
  refine IsBigO.of_bound 2 ?_
  have h : ∀ᶠ a in l, |r a| < 1 / 2 := by
    simpa using hr.abs.eventually_lt_const (show |(0 : ℝ)| < 1 / 2 by norm_num)
  filter_upwards [h] with a ha
  refine (abs_log_sub_add_sum_range_le (by linarith) n).trans ?_
  rw [norm_pow, norm_eq_abs, div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (abs_nonneg (r a)) (n + 1)]

/-- The Taylor expansion of `√(1 + ·)` at `0` to second order, along a function that tends
to `0`. -/
private theorem isBigO_sqrt_one_add_sub {δ : α → ℝ} (hδ : Tendsto δ l (𝓝 0)) :
    (fun a => √(1 + δ a) - (1 + δ a / 2 - δ a ^ 2 / 8)) =O[l] fun a => δ a ^ 3 := by
  have hs : Tendsto (fun a => √(1 + δ a) + (1 + δ a / 2 - δ a ^ 2 / 8)) l (𝓝 2) := by
    have h : Continuous fun x : ℝ => √(1 + x) + (1 + x / 2 - x ^ 2 / 8) := by fun_prop
    have h0 : √(1 + 0) + (1 + 0 / 2 - 0 ^ 2 / 8) = 2 := by norm_num
    have h1 := (h.tendsto 0).comp hδ
    rwa [h0] at h1
  have hb : (fun a => (1 / 8 - δ a / 64) * (√(1 + δ a) + (1 + δ a / 2 - δ a ^ 2 / 8))⁻¹)
      =O[l] fun _ => (1 : ℝ) :=
    (((hδ.div_const 64).const_sub (1 / 8)).mul (hs.inv₀ two_ne_zero)).isBigO_one ℝ
  refine ((isBigO_refl (fun a => δ a ^ 3) l).mul hb).congr' ?_ (.of_forall fun a => mul_one _)
  filter_upwards [hs.eventually_ne two_ne_zero, hδ.eventually_const_lt (show (-1 : ℝ) < 0 by simp)]
    with a h0 h1
  have hsq := sq_sqrt (show 0 ≤ 1 + δ a by linarith)
  rw [← mul_assoc, ← div_eq_mul_inv, div_eq_iff h0]
  linear_combination -hsq

/-! ### The logarithm of `erfc` -/

/-- The expansion of `ln (√π y e^{y²} erfc y)` to third order in `y^{−2}`. -/
private theorem isBigO_log_mul_erfc_sub :
    (fun y : ℝ => log (√π * y * rexp (y ^ 2) * erfc y) -
        (-(y ^ 2)⁻¹ / 2 + 5 / 8 * (y ^ 2)⁻¹ ^ 2 - 37 / 24 * (y ^ 2)⁻¹ ^ 3))
      =O[atTop] fun y => (y ^ 2)⁻¹ ^ 4 := by
  set q : ℝ → ℝ := fun y => (y ^ 2)⁻¹
  set F : ℝ → ℝ := fun y => √π * y * rexp (y ^ 2) * erfc y
  set r : ℝ → ℝ := fun y => q y / 2 - 3 / 4 * q y ^ 2 + 15 / 8 * q y ^ 3
  have hq : Tendsto q atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  -- the expansion of `erfc`: `1 - F = r + O(q⁴)`
  have hF : (fun y => 1 - F y - r y) =O[atTop] fun y => q y ^ 4 := by
    refine (isBigO_erfc_sub_sum 4).neg_left.congr (fun y => ?_) fun y => ?_
    · simp only [sum_range_succ, range_zero, sum_empty, ascPochhammer_zero, ascPochhammer_succ_eval,
        Polynomial.eval_one, F, r, q]
      push_cast
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    · simp only [q, pow_mul, inv_pow]
  have hr : Tendsto r atTop (𝓝 0) := by
    have h : Continuous fun x : ℝ => x / 2 - 3 / 4 * x ^ 2 + 15 / 8 * x ^ 3 := by fun_prop
    simpa [Function.comp_def] using (h.tendsto 0).comp hq
  have hF0 : Tendsto (fun y => 1 - F y) atTop (𝓝 0) := by
    simpa using (hF.trans_tendsto (by simpa using hq.pow 4)).add hr
  have hrq : r =O[atTop] q := by
    have hb : (fun y => 1 / 2 - 3 / 4 * q y + 15 / 8 * q y ^ 2) =O[atTop] fun _ => (1 : ℝ) := by
      have h : Continuous fun x : ℝ => 1 / 2 - 3 / 4 * x + 15 / 8 * x ^ 2 := by fun_prop
      exact ((h.tendsto 0).comp hq).isBigO_one ℝ
    exact ((isBigO_refl q _).mul hb).congr (fun y => by simp only [r]; ring) fun y => mul_one _
  have hFq : (fun y => 1 - F y) =O[atTop] q := by
    have h4 : (fun y => q y ^ 4) =O[atTop] q := by
      simpa [Function.comp_def] using
        (isBigO_pow_pow_nhds_zero_of_le (𝕜 := ℝ) (show 1 ≤ 4 by simp)).comp_tendsto hq
    simpa using (hF.trans h4).add hrq
  -- the logarithm, as a polynomial in `1 - F`
  have hlog := (isBigO_sum_add_log_one_sub hF0 3).trans (hFq.pow 4)
  -- replace `1 - F` by `r` in this polynomial
  have hsub : (fun y => (1 - F y - r y) * (1 + (1 - F y + r y) / 2 +
      ((1 - F y) ^ 2 + (1 - F y) * r y + r y ^ 2) / 3)) =O[atTop] fun y => q y ^ 4 := by
    refine (hF.mul (Tendsto.isBigO_one ℝ (((hF0.add hr).div_const 2).const_add 1 |>.add
      ((((hF0.pow 2).add (hF0.mul hr)).add (hr.pow 2)).div_const 3)))).congr_right
        fun _ => mul_one _
  -- and expand the polynomial in `r` in powers of `q`
  have hpoly : (fun y => q y ^ 4 * (39 / 32 - 45 / 32 * q y + 225 / 128 * q y ^ 2 +
      (-3 / 4 + 15 / 8 * q y) * ((1 / 2 - 3 / 4 * q y + 15 / 8 * q y ^ 2) ^ 2 +
        (1 / 2 - 3 / 4 * q y + 15 / 8 * q y ^ 2) / 2 + 1 / 4) / 3)) =O[atTop] fun y => q y ^ 4 := by
    have h : Continuous fun x : ℝ => 39 / 32 - 45 / 32 * x + 225 / 128 * x ^ 2 +
      (-3 / 4 + 15 / 8 * x) * ((1 / 2 - 3 / 4 * x + 15 / 8 * x ^ 2) ^ 2 +
        (1 / 2 - 3 / 4 * x + 15 / 8 * x ^ 2) / 2 + 1 / 4) / 3 := by fun_prop
    exact ((isBigO_refl _ _).mul (((h.tendsto 0).comp hq).isBigO_one ℝ)).congr_right
      fun y => mul_one _
  refine ((hlog.sub hsub).sub hpoly).congr_left fun y => ?_
  simp only [sum_range_succ, range_zero, sum_empty, r, sub_sub_cancel]
  push_cast
  ring

/-! ### Solving for the expansion -/

section Expansion

variable {ε u w δ m : α → ℝ}

/-- A function with the expansion `−q/2 + 5q²/8 − 37q³/24 + O(q⁴)` is `O(q)`. -/
private theorem isBigO_of_sub_cubic {q : α → ℝ} (hq : Tendsto q l (𝓝 0))
    (hm : (fun a => m a - (-q a / 2 + 5 / 8 * q a ^ 2 - 37 / 24 * q a ^ 3)) =O[l]
      fun a => q a ^ 4) : m =O[l] q := by
  have hpow {k : ℕ} (hk : 1 ≤ k) : (fun a => q a ^ k) =O[l] q := by
    simpa [Function.comp_def] using
      (isBigO_pow_pow_nhds_zero_of_le (𝕜 := ℝ) hk).comp_tendsto hq
  refine ((hm.trans (hpow (by simp))).add ((((isBigO_refl q l).const_mul_left (-1 / 2)).add
    ((hpow one_le_two).const_mul_left (5 / 8))).sub
      ((hpow (by simp : 1 ≤ 3)).const_mul_left (37 / 24)))).congr_left fun a => ?_
  ring

/-- The product of an `O(ε^m)` and an `O(ε^n)` is `O(ε^k)` for `k ≤ m + n`, when `ε → 0`. -/
private theorem isBigO_mul_pow {f g : α → ℝ} {m n k : ℕ} (hε : Tendsto ε l (𝓝 0))
    (hf : f =O[l] fun a => ε a ^ m) (hg : g =O[l] fun a => ε a ^ n) (hk : k ≤ m + n) :
    (fun a => f a * g a) =O[l] fun a => ε a ^ k :=
  ((hf.mul hg).congr_right fun _ => (pow_add _ _ _).symm).trans
    ((isBigO_pow_pow_nhds_zero_of_le hk).comp_tendsto hε)

private theorem isBigO_cubic (hu : u =O[l] ε) (hw : w =O[l] ε) :
    (fun a => -(u a * w a ^ 2) / 16 - 3 / 8 * u a ^ 2 * w a + 3 / 8 * u a ^ 3) =O[l]
      fun a => ε a ^ 3 := by
  have h1 := (hu.mul (hw.pow 2)).const_mul_left (-1 / 16)
  have h2 := ((hu.pow 2).mul hw).const_mul_left (3 / 8)
  have h3 := (hu.pow 3).const_mul_left (3 / 8)
  refine (((h1.congr_right fun a => ?_).sub (h2.congr_right fun a => ?_)).add h3).congr_left
    fun a => ?_ <;> ring

private theorem isBigO_quartic (hu : u =O[l] ε) (hw : w =O[l] ε) :
    (fun a => u a * w a ^ 3 / 48 + 5 / 32 * u a ^ 2 * w a ^ 2 + 9 / 16 * u a ^ 3 * w a -
      25 / 16 * u a ^ 4) =O[l] fun a => ε a ^ 4 := by
  have h1 := (hu.mul (hw.pow 3)).const_mul_left (1 / 48)
  have h2 := ((hu.pow 2).mul (hw.pow 2)).const_mul_left (5 / 32)
  have h3 := ((hu.pow 3).mul hw).const_mul_left (9 / 16)
  have h4 := (hu.pow 4).const_mul_left (25 / 16)
  refine ((((h1.congr_right fun a => ?_).add (h2.congr_right fun a => ?_)).add
    (h3.congr_right fun a => ?_)).sub h4).congr_left fun a => ?_ <;> ring

/-- The equation `δ = u (½ ln(1 + w/2 + u) − ½ ln(1 + δ) + m)` forces `δ = O(ε²)` when `u`, `w` and
`m` are `O(ε)`. -/
private theorem isBigO_sq_of_eq (hε : Tendsto ε l (𝓝 0)) (hu : u =O[l] ε) (hw : w =O[l] ε)
    (hm : m =O[l] ε) (hδ : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ a in l, δ a = u a * (1 / 2 * log (1 + (w a / 2 + u a)) - 1 / 2 * log (1 + δ a) + m a)) :
    δ =O[l] fun a => ε a ^ 2 := by
  have hlog {f : α → ℝ} (hf : Tendsto f l (𝓝 0)) : (fun a => log (1 + f a)) =O[l] f := by
    simpa [sub_neg_eq_add] using
      (isBigO_sum_add_log_one_sub (r := fun a => -f a) (by simpa using hf.neg) 0)
  have hp : (fun a => w a / 2 + u a) =O[l] ε := by
    simpa only [div_eq_inv_mul] using (hw.const_mul_left 2⁻¹).add hu
  have hp' := (hlog (hp.trans_tendsto hε)).trans hp
  have h1 : (fun _ => (1 : ℝ)) =O[l] fun a => ε a ^ 0 := by
    simpa using isBigO_refl (fun _ : α => (1 : ℝ)) l
  have step {k : ℕ} (hk : k ≤ 1) (hδk : δ =O[l] fun a => ε a ^ k) :
      δ =O[l] fun a => ε a ^ (k + 1) := by
    have hε1 : ε =O[l] fun a => ε a ^ k := by
      simpa [Function.comp_def] using
        (isBigO_pow_pow_nhds_zero_of_le (𝕜 := ℝ) hk).comp_tendsto hε
    refine EventuallyEq.trans_isBigO h (isBigO_mul_pow (m := 1) hε (by simpa using hu)
      ((((hp'.trans hε1).const_mul_left (1 / 2)).sub
        (((hlog hδ).trans hδk).const_mul_left (1 / 2))).add (hm.trans hε1)) (by omega))
  exact step le_rfl (step zero_le_one ((hδ.isBigO_one ℝ).trans h1))

/-- The error made on replacing `−q/2 + 5q²/8 − 37q³/24`, for `q (1 + δ) = u` and `δ = O(ε²)`, by
`−(u − u δ)/2 + 5u²/8 − 37u³/24`, is of the fourth order. -/
private theorem isBigO_quotient_error {q : α → ℝ} (hε : Tendsto ε l (𝓝 0))
    (hu : u =O[l] fun a => ε a ^ 1) (hq : q =O[l] fun a => ε a ^ 1)
    (hδ : δ =O[l] fun a => ε a ^ 2) :
    (fun a => -(1 / 2) * (δ a * (δ a * q a)) - 5 / 8 * (δ a * (q a * (q a + u a))) +
      37 / 24 * (δ a * (q a * (q a * q a + q a * u a + u a * u a)))) =O[l] fun a => ε a ^ 4 := by
  have h1 : (fun a => δ a * (δ a * q a)) =O[l] fun a => ε a ^ 4 :=
    isBigO_mul_pow hε hδ (isBigO_mul_pow (k := 2) hε hδ hq (by simp)) (by simp)
  have h2 : (fun a => δ a * (q a * (q a + u a))) =O[l] fun a => ε a ^ 4 :=
    isBigO_mul_pow hε hδ (isBigO_mul_pow (k := 2) hε hq (hq.add hu) le_rfl) le_rfl
  have h3 : (fun a => δ a * (q a * (q a * q a + q a * u a + u a * u a))) =O[l]
      fun a => ε a ^ 4 :=
    isBigO_mul_pow hε hδ (isBigO_mul_pow (k := 2) hε hq (((isBigO_mul_pow (k := 2) hε hq hq
      le_rfl).add (isBigO_mul_pow hε hq hu le_rfl)).add (isBigO_mul_pow hε hu hu le_rfl))
        (by simp)) le_rfl
  exact ((h1.const_mul_left _).sub (h2.const_mul_left _)).add (h3.const_mul_left _)

/-- The expansion of the solution `δ` of the equation
`δ = u (½ ln(1 + w/2 + u) − ½ ln(1 + δ) + m)`, where `m` has the expansion
`−q/2 + 5q²/8 − 37q³/24` in `q = u/(1 + δ)`, through the fourth order in `u` and `w`. -/
private theorem isBigO_sub_of_eq (hε : Tendsto ε l (𝓝 0)) (hu : u =O[l] ε) (hw : w =O[l] ε)
    (hδ : Tendsto δ l (𝓝 0)) (hδ2 : δ =O[l] fun a => ε a ^ 2)
    (hm : (fun a => m a - (-(u a / (1 + δ a)) / 2 + 5 / 8 * (u a / (1 + δ a)) ^ 2 -
      37 / 24 * (u a / (1 + δ a)) ^ 3)) =O[l] fun a => (u a / (1 + δ a)) ^ 4)
    (h : ∀ᶠ a in l, δ a = u a * (1 / 2 * log (1 + (w a / 2 + u a)) - 1 / 2 * log (1 + δ a) + m a)) :
    (fun a => δ a - (u a * w a / 4 + (-(u a * w a ^ 2) / 16 - 3 / 8 * u a ^ 2 * w a +
        3 / 8 * u a ^ 3) + (u a * w a ^ 3 / 48 + 5 / 32 * u a ^ 2 * w a ^ 2 +
        9 / 16 * u a ^ 3 * w a - 25 / 16 * u a ^ 4))) =O[l] fun a => ε a ^ 5 := by
  have hu1 : u =O[l] fun a => ε a ^ 1 := by simpa using hu
  have hone : Tendsto (fun a => 1 + δ a) l (𝓝 1) := by simpa using hδ.const_add 1
  set q : α → ℝ := fun a => u a / (1 + δ a)
  have hq : q =O[l] ε := (hu.mul ((hone.inv₀ one_ne_zero).isBigO_one ℝ)).congr
    (fun a => (div_eq_mul_inv _ _).symm) fun a => mul_one _
  have hq1 : q =O[l] fun a => ε a ^ 1 := by simpa using hq
  have hqu : ∀ᶠ a in l, u a = q a * (1 + δ a) := by
    filter_upwards [hone.eventually_ne one_ne_zero] with a ha
    exact (div_mul_cancel₀ _ ha).symm
  -- the Taylor remainders of the two logarithms
  have hp : (fun a => w a / 2 + u a) =O[l] ε := by
    simpa only [div_eq_inv_mul] using (hw.const_mul_left 2⁻¹).add hu
  have hT1 := (isBigO_sum_add_log_one_sub (r := fun a => -(w a / 2 + u a))
    (by simpa using (hp.trans_tendsto hε).neg) 3).trans (hp.neg_left.pow 4)
  have hT2 := (isBigO_sum_add_log_one_sub (r := fun a => -δ a) (by simpa using hδ.neg) 1).trans
    ((hδ2.neg_left.pow 2).congr_right fun a => (pow_mul (ε a) 2 2).symm)
  -- all remainders together
  have hR := isBigO_mul_pow (k := 5) hε hu1 ((((hT1.const_mul_left (1 / 2)).sub
    (hT2.const_mul_left (1 / 2))).add (hm.trans (hq.pow 4))).add
      (isBigO_quotient_error hε hu1 hq1 hδ2)) (by simp)
  -- the terms of third and fourth order
  have hD3 : (fun a => -(u a * w a ^ 2) / 16 - 3 / 8 * u a ^ 2 * w a + 3 / 8 * u a ^ 3) =O[l]
      fun a => ε a ^ 3 := isBigO_cubic hu hw
  have hD4 : (fun a => u a * w a ^ 3 / 48 + 5 / 32 * u a ^ 2 * w a ^ 2 +
      9 / 16 * u a ^ 3 * w a - 25 / 16 * u a ^ 4) =O[l] fun a => ε a ^ 4 := isBigO_quartic hu hw
  have hu2 : (fun a => u a ^ 2) =O[l] fun a => ε a ^ 2 := hu.pow 2
  have hu12 : (fun a => 1 / 2 * u a - 1 / 2 * u a ^ 2) =O[l] fun a => ε a ^ 1 :=
    (hu1.const_mul_left _).sub ((hu2.trans
      ((isBigO_pow_pow_nhds_zero_of_le (by simp)).comp_tendsto hε)).const_mul_left _)
  -- divide by the coefficient of `δ`
  have hu0 := hu.trans_tendsto hε
  have hc : Tendsto (fun a => 1 + (1 / 2 * u a - 1 / 2 * u a ^ 2)) l (𝓝 1) := by
    simpa only [ne_eq, two_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, add_zero] using
      ((hu0.const_mul (1 / 2)).sub ((hu0.pow 2).const_mul (1 / 2))).const_add 1
  have key := ((hR.sub (isBigO_mul_pow (k := 5) hε hD4 hu12 (by simp))).add
    ((isBigO_mul_pow (k := 5) hε hD3 hu2 (by simp)).const_mul_left (1 / 2))).mul
      ((hc.inv₀ one_ne_zero).isBigO_one ℝ)
  refine key.congr' ?_ (.of_forall fun a => mul_one _)
  filter_upwards [h, hqu, hc.eventually_ne one_ne_zero] with a ha hqa hca
  rw [← div_eq_mul_inv, div_eq_iff hca]
  simp only [sum_range_succ, range_zero, sum_empty, sub_neg_eq_add]
  push_cast
  linear_combination -ha + (-(u a / 2) * (1 - δ a) + 5 / 8 * u a * (q a + u a) -
    37 / 24 * u a * (q a ^ 2 + q a * u a + u a ^ 2)) * hqa

/-- The expansion of `√(1 + δ)` through the fourth order in `u` and `w`, for the solution `δ` of the
equation of `isBigO_sub_of_eq`. With `w = u v` its terms are the coefficients of DLMF 7.17.4. -/
private theorem isBigO_sqrt_sub_of_eq (hε : Tendsto ε l (𝓝 0)) (hu : u =O[l] ε) (hw : w =O[l] ε)
    (hδ : Tendsto δ l (𝓝 0))
    (hm : (fun a => m a - (-(u a / (1 + δ a)) / 2 + 5 / 8 * (u a / (1 + δ a)) ^ 2 -
      37 / 24 * (u a / (1 + δ a)) ^ 3)) =O[l] fun a => (u a / (1 + δ a)) ^ 4)
    (h : ∀ᶠ a in l, δ a = u a * (1 / 2 * log (1 + (w a / 2 + u a)) - 1 / 2 * log (1 + δ a) + m a)) :
    (fun a => √(1 + δ a) - (1 + u a * w a / 8 +
      -(u a * w a ^ 2 + 6 * u a ^ 2 * w a - 6 * u a ^ 3) / 32 +
      (4 * u a * w a ^ 3 + 27 * u a ^ 2 * w a ^ 2 + 108 * u a ^ 3 * w a - 300 * u a ^ 4) / 384))
      =O[l] fun a => ε a ^ 5 := by
  have hδ2 : δ =O[l] fun a => ε a ^ 2 := by
    have hone : Tendsto (fun a => 1 + δ a) l (𝓝 1) := by simpa using hδ.const_add 1
    have hq : (fun a => u a / (1 + δ a)) =O[l] ε :=
      (hu.mul ((hone.inv₀ one_ne_zero).isBigO_one ℝ)).congr
        (fun a => (div_eq_mul_inv _ _).symm) fun a => mul_one _
    exact isBigO_sq_of_eq hε hu hw
      ((isBigO_of_sub_cubic (hq.trans_tendsto hε) hm).trans hq) hδ h
  have hsub := isBigO_sub_of_eq hε hu hw hδ hδ2 hm h
  have hD2 : (fun a => u a * w a / 4) =O[l] fun a => ε a ^ 2 :=
    ((hu.mul hw).const_mul_left (1 / 4)).congr (fun a => by ring) fun a => by ring
  have hD3 := isBigO_cubic hu hw
  have hD4 := isBigO_quartic hu hw
  have hpow {j k : ℕ} (hjk : j ≤ k) : (fun a => ε a ^ k) =O[l] fun a => ε a ^ j :=
    (isBigO_pow_pow_nhds_zero_of_le hjk).comp_tendsto hε
  have hD34 := hD3.add (hD4.trans (hpow (by simp)))
  have hD := hD2.add (hD34.trans (hpow (by simp)))
  -- replace `√(1 + δ)` by its Taylor polynomial, `δ` by its expansion, and drop higher terms
  have h1 := (isBigO_sqrt_one_add_sub hδ).trans
    (((hδ2.pow 3).congr_right fun a => (pow_mul (ε a) 2 3).symm).trans (hpow (by simp : 5 ≤ 6)))
  have h2 := hsub.sub ((isBigO_mul_pow (k := 5) hε hsub
    ((hδ2.add hD).trans (hpow (Nat.zero_le 2))) le_rfl).const_mul_left (1 / 4))
  have h3 := isBigO_mul_pow (k := 5) hε hD34 (hD2.add hD) le_rfl
  refine ((h1.add (h2.const_mul_left (1 / 2))).sub (h3.const_mul_left (1 / 8))).congr_left
    fun a => ?_
  ring

/-- The expansion of `√(1 + δ)` with `w = u v`, truncated after `N ≤ 5` terms and written with the
coefficients of DLMF 7.17.4. -/
private theorem isBigO_sqrt_sub_sum_of_eq {v : α → ℝ} (c : ℕ → ℝ → ℝ) (hc0 : ∀ v, c 0 v = 1)
    (hc1 : ∀ v, c 1 v = 0) (hc2 : ∀ v, c 2 v = v / 8)
    (hc3 : ∀ v, c 3 v = -(v ^ 2 + 6 * v - 6) / 32)
    (hc4 : ∀ v, c 4 v = (4 * v ^ 3 + 27 * v ^ 2 + 108 * v - 300) / 384) {N : ℕ} (hN : N ≤ 5)
    (hε : Tendsto ε l (𝓝 0)) (hu : u =O[l] ε) (hw : (fun a => u a * v a) =O[l] ε)
    (hδ : Tendsto δ l (𝓝 0))
    (hm : (fun a => m a - (-(u a / (1 + δ a)) / 2 + 5 / 8 * (u a / (1 + δ a)) ^ 2 -
      37 / 24 * (u a / (1 + δ a)) ^ 3)) =O[l] fun a => (u a / (1 + δ a)) ^ 4)
    (h : ∀ᶠ a in l, δ a = u a * (1 / 2 * log (1 + (u a * v a / 2 + u a)) -
      1 / 2 * log (1 + δ a) + m a)) :
    (fun a => √(1 + δ a) - ∑ j ∈ range N, c j (v a) * u a ^ j) =O[l] fun a => ε a ^ N := by
  -- the term of index `j` is `O(ε^j)`, so the terms with `N ≤ j < 5` go to the remainder
  have hterm (j : ℕ) (hj : j < 5) : (fun a => c j (v a) * u a ^ j) =O[l] fun a => ε a ^ j := by
    have h2 := hu.mul hw
    have h3 := (isBigO_cubic hu hw).const_mul_left (1 / 2)
    have h4 := ((isBigO_quartic hu hw).const_mul_left (1 / 2)).sub
      (((h2.pow 2).congr_right fun a => (by ring : _ = ε a ^ 4)).const_mul_left (1 / 128))
    interval_cases j
    · simpa [hc0] using isBigO_refl (fun _ : α => (1 : ℝ)) l
    · simpa [hc1] using isBigO_zero ε l
    · exact (h2.const_mul_left (1 / 8)).congr (fun a => by rw [hc2]; ring) fun a => by ring
    · exact h3.congr_left fun a => by rw [hc3]; ring
    · exact h4.congr_left fun a => by rw [hc4]; ring
  have htail : (fun a => ∑ j ∈ Ico N 5, c j (v a) * u a ^ j) =O[l] fun a => ε a ^ N :=
    IsBigO.fun_sum fun j hj => (hterm j (mem_Ico.1 hj).2).trans
      ((isBigO_pow_pow_nhds_zero_of_le (mem_Ico.1 hj).1).comp_tendsto hε)
  refine (((isBigO_sqrt_sub_of_eq hε hu hw hδ hm h).trans
    ((isBigO_pow_pow_nhds_zero_of_le hN).comp_tendsto hε)).add htail).congr_left fun a => ?_
  rw [sum_Ico_eq_sub _ hN]
  simp only [sum_range_succ, range_zero, sum_empty, hc0, hc1, hc2, hc3, hc4]
  ring

end Expansion

/-! ### The variables of the expansion

With `L = −ln erfc y`, which is `ln(1/x)` for `y = inverfc x`, the variable `u` of DLMF 7.17.5 is
`(L − ½ ln π − ½ ln L)⁻¹`, and `v = ln L − 2 + ln π`. -/

private theorem tendsto_neg_log_erfc_atTop :
    Tendsto (fun y => -log (erfc y)) atTop atTop :=
  tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_erfc_atTop, .of_forall erfc_pos⟩))

/-- `(L − ½ ln π − ½ ln L)/L → 1` as `L → ∞`. -/
private theorem tendsto_sub_log_div_atTop :
    Tendsto (fun L => (L - log π / 2 - log L / 2) / L) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L => log L / L) atTop (𝓝 0) := isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (log π / 2)
  have h := (h2.const_sub 1).sub (h1.div_const 2)
  rw [mul_zero, sub_zero, zero_div, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  field_simp

private theorem tendsto_sub_log_atTop :
    Tendsto (fun L => L - log π / 2 - log L / 2) atTop atTop := by
  refine (tendsto_sub_log_div_atTop.pos_mul_atTop one_pos tendsto_id).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  exact div_mul_cancel₀ _ hL

/-- `u (1 + |v|) → 0` as `L → ∞`. -/
private theorem tendsto_inv_mul_one_add_abs :
    Tendsto (fun L => (L - log π / 2 - log L / 2)⁻¹ * (1 + |log L - 2 + log π|)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L => log L / L) atTop (𝓝 0) := isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hv : Tendsto (fun L => L⁻¹ + |log L / L + (-2 + log π) * L⁻¹|) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, abs_zero] using
      hinv.add (h1.add (hinv.const_mul (-2 + log π))).abs
  have h := (tendsto_sub_log_div_atTop.inv₀ one_ne_zero).mul hv
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [show log L / L + (-2 + log π) * L⁻¹ = (log L - 2 + log π) / L by ring, abs_div,
    abs_of_pos hL, inv_div]
  field_simp

private theorem log_mul_erfc {y : ℝ} (hy : 0 < y) :
    log (√π * y * rexp (y ^ 2) * erfc y) = log π / 2 + log y + y ^ 2 - -log (erfc y) := by
  have hπ := sqrt_pos.2 pi_pos
  rw [log_mul (by positivity) (erfc_pos y).ne', log_mul (by positivity) (exp_ne_zero _),
    log_mul hπ.ne' hy.ne', log_exp, log_sqrt pi_pos.le]
  ring

/-- `y² u → 1` as `y → ∞`. -/
private theorem tendsto_sq_mul_inv_sub_one :
    Tendsto (fun y => y ^ 2 *
      (-log (erfc y) - log π / 2 - log (-log (erfc y)) / 2)⁻¹ - 1) atTop (𝓝 0) := by
  have hq : Tendsto (fun y : ℝ => (y ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hm := (isBigO_of_sub_cubic hq isBigO_log_mul_erfc_sub).trans_tendsto hq
  have hlog : Tendsto (fun y => log y / y) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  -- `L / y² → 1`
  have hL : Tendsto (fun y => -log (erfc y) / y ^ 2) atTop (𝓝 1) := by
    have h := (((hm.const_sub (log π / 2)).mul hq).add
      (hlog.mul tendsto_inv_atTop_zero)).const_add 1
    rw [mul_zero, mul_zero, add_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [log_mul_erfc hy]
    field_simp
    ring
  have h := (((tendsto_sub_log_div_atTop.comp tendsto_neg_log_erfc_atTop).mul hL).inv₀
    (by norm_num)).sub_const 1
  rw [mul_one, inv_one, sub_self] at h
  refine h.congr' ?_
  filter_upwards [tendsto_neg_log_erfc_atTop.eventually_gt_atTop 0] with y hLy
  rw [Function.comp_apply, div_mul_div_cancel₀ hLy.ne', inv_div, div_eq_mul_inv]

/-- The equation for `δ = y² u − 1`. -/
private theorem sq_mul_inv_sub_one_eq {y L u : ℝ} (hy : 0 < y) (hL : 0 < L)
    (hu : 0 < L - log π / 2 - log L / 2) (hu' : u = (L - log π / 2 - log L / 2)⁻¹) :
    y ^ 2 * u - 1 = u * (1 / 2 * log (1 + (u * (log L - 2 + log π) / 2 + u)) -
      1 / 2 * log (1 + (y ^ 2 * u - 1)) + (log π / 2 + log y + y ^ 2 - L)) := by
  have hu0 : 0 < u := hu' ▸ inv_pos.2 hu
  have h1 : u * (L - log π / 2 - log L / 2) = 1 := by rw [hu', inv_mul_cancel₀ hu.ne']
  rw [show 1 + (u * (log L - 2 + log π) / 2 + u) = L * u by linear_combination -h1,
    add_sub_cancel, log_mul hL.ne' hu0.ne', log_mul (by positivity) hu0.ne', log_pow]
  push_cast
  linear_combination h1

/-- The expansion in the variable `y = inverfc x`. -/
private theorem isBigO_sub_sum_atTop (c : ℕ → ℝ → ℝ) (hc0 : ∀ v, c 0 v = 1) (hc1 : ∀ v, c 1 v = 0)
    (hc2 : ∀ v, c 2 v = v / 8) (hc3 : ∀ v, c 3 v = -(v ^ 2 + 6 * v - 6) / 32)
    (hc4 : ∀ v, c 4 v = (4 * v ^ 3 + 27 * v ^ 2 + 108 * v - 300) / 384) {N : ℕ} (hN : N ≤ 5)
    {L u v : ℝ → ℝ} (hL : L = fun y => -log (erfc y))
    (hu : u = fun y => (L y - log π / 2 - log (L y) / 2)⁻¹)
    (hv : v = fun y => log (L y) - 2 + log π) :
    (fun y => y - ∑ j ∈ range N, c j (v y) * u y ^ ((j : ℝ) - 1 / 2))
      =O[atTop] fun y => u y ^ ((N : ℝ) - 1 / 2) * (1 + |v y|) ^ N := by
  set ε : ℝ → ℝ := fun y => u y * (1 + |v y|) with hεdef
  have hLtop : Tendsto L atTop atTop := hL ▸ tendsto_neg_log_erfc_atTop
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [hεdef, hu, hv, Function.comp_def] using tendsto_inv_mul_one_add_abs.comp hLtop
  have hupos : ∀ᶠ y in atTop, 0 < L y - log π / 2 - log (L y) / 2 :=
    (tendsto_sub_log_atTop.comp hLtop).eventually_gt_atTop 0
  have hu0 : ∀ᶠ y in atTop, 0 < u y := hupos.mono fun y hy => by simpa only [hu] using inv_pos.2 hy
  have huε : u =O[atTop] ε := by
    refine IsBigO.of_bound 1 (hu0.mono fun y hy => ?_)
    rw [one_mul, norm_of_nonneg hy.le, norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right hy.le (by linarith [abs_nonneg (v y)])
  have hwε : (fun y => u y * v y) =O[atTop] ε := by
    refine IsBigO.of_bound 1 (hu0.mono fun y hy => ?_)
    rw [one_mul, norm_mul, norm_eq_abs (v y), norm_of_nonneg hy.le, norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hy.le
  have hδ : Tendsto (fun y => y ^ 2 * u y - 1) atTop (𝓝 0) := by
    simpa only [hu, hL] using tendsto_sq_mul_inv_sub_one
  have hN' := isBigO_sqrt_sub_sum_of_eq (m := fun y => log (√π * y * rexp (y ^ 2) * erfc y))
    c hc0 hc1 hc2 hc3 hc4 hN hε huε hwε hδ ?_ ?_
  rotate_left
  · refine isBigO_log_mul_erfc_sub.congr' ?_ ?_ <;>
    · filter_upwards [hu0] with y hy
      rw [add_sub_cancel, div_mul_cancel_right₀ hy.ne']
  · filter_upwards [eventually_gt_atTop 0, hLtop.eventually_gt_atTop 0, hupos] with y hy hLy huy
    have h := sq_mul_inv_sub_one_eq hy hLy huy (congrFun hu y)
    rw [log_mul_erfc hy]
    simpa only [hv, hL] using h
  -- multiply by `u^{-1/2}`
  refine ((isBigO_refl (fun y => u y ^ (-(1 / 2) : ℝ)) atTop).mul hN').congr' ?_ ?_
  · filter_upwards [hu0, eventually_gt_atTop 0] with y hy hy0
    have h1 : u y ^ (-(1 / 2) : ℝ) * √(u y) = 1 := by
      rw [sqrt_eq_rpow, ← rpow_add hy, neg_add_cancel, rpow_zero]
    rw [add_sub_cancel, sqrt_mul (sq_nonneg y), sqrt_sq hy0.le, mul_sub, mul_sum]
    congr 1
    · linear_combination y * h1
    · refine sum_congr rfl fun j _ => ?_
      rw [sub_eq_neg_add, rpow_add hy, rpow_natCast]
      ring
  · filter_upwards [hu0] with y hy
    rw [hεdef, mul_pow, ← mul_assoc, sub_eq_neg_add, rpow_add hy, rpow_natCast]

/-! ### The expansion -/

/-- **The inverse error function near `1`** (DLMF 7.17.3–7.17.6): as `x → 0+`, with
`u = −2/ln(π x² ln(1/x))` and `v = ln ln(1/x) − 2 + ln π`, the function `inverfc x = erfInv (1 − x)`
has the expansion `∑ c_j(v) u^{j−1/2}` with the coefficients `c₀ = 1`, `c₁ = 0`, `c₂ = v/8`,
`c₃ = −(v² + 6v − 6)/32` and `c₄ = (4v³ + 27v² + 108v − 300)/384`. The remainder after `N ≤ 5` terms
is `O(u^{N−1/2} (1 + |v|)^N)`. -/
theorem erfInv_one_sub_isBigO (u v : ℝ → ℝ)
    (hu : u = fun x => -2 / log (π * x ^ 2 * log (1 / x)))
    (hv : v = fun x => log (log (1 / x)) - 2 + log π)
    (c : ℕ → ℝ → ℝ) (hc0 : ∀ w, c 0 w = 1) (hc1 : ∀ w, c 1 w = 0) (hc2 : ∀ w, c 2 w = w / 8)
    (hc3 : ∀ w, c 3 w = -(w ^ 2 + 6 * w - 6) / 32)
    (hc4 : ∀ w, c 4 w = (4 * w ^ 3 + 27 * w ^ 2 + 108 * w - 300) / 384) {N : ℕ} (hN : N ≤ 5) :
    (fun x => erfInv (1 - x) - ∑ j ∈ range N, c j (v x) * u x ^ ((j : ℝ) - 1 / 2))
      =O[𝓝[>] 0] fun x => u x ^ ((N : ℝ) - 1 / 2) * (1 + |v x|) ^ N := by
  have hlim : Tendsto (fun x : ℝ => erfInv (1 - x)) (𝓝[>] 0) atTop := by
    refine tendsto_erfInv_nhdsLT_one.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_sub 1)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have h := (isBigO_sub_sum_atTop c hc0 hc1 hc2 hc3 hc4 hN rfl rfl rfl).comp_tendsto hlim
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, -log (erfc (erfInv (1 - x))) = log (1 / x) ∧
      (log (1 / x) - log π / 2 - log (log (1 / x)) / 2)⁻¹ = u x := by
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with x hx
    have hlog : 0 < log (1 / x) := log_pos (by rw [one_lt_div hx.1]; exact hx.2)
    refine ⟨?_, ?_⟩
    · rw [erfc_def, erf_erfInv ⟨by linarith [hx.2], by linarith [hx.1]⟩, sub_sub_cancel, one_div,
        log_inv]
    · have hx2 : π * x ^ 2 ≠ 0 := by have := hx.1; positivity
      simp only [hu]
      rw [log_mul hx2 hlog.ne', log_mul pi_ne_zero (pow_ne_zero 2 hx.1.ne'), log_pow,
        show log x = -log (1 / x) by rw [one_div, log_inv, neg_neg], ← inv_div (_ + _) (-2 : ℝ)]
      congr 1
      push_cast
      ring
  refine h.congr' ?_ ?_ <;>
  · filter_upwards [hx] with x hx
    simp only [Function.comp_apply, hx.1, hx.2, hv]

end Real
