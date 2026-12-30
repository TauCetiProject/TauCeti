/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.Analysis.Complex.ExpSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The two-variable Jacobi theta function: lattice translations, Fourier coefficients, limit at `i∞`

Mathlib's two-variable theta function `θ(z, τ) = jacobiTheta₂ z τ` is `1`-periodic and
quasi-periodic with period `τ` in `z`. This file gives the translations by a lattice point
`m + nτ` and the effect of `τ ↦ τ + 1`. For a nonzero integer `k`, the function
`x ↦ θ(kx + w, τ)` is `1`-periodic, and its Fourier series is its theta series
`∑_n e^{2πinw + πin²τ} e^{2πiknx}`. For `0 < τ.im` these coefficients decay faster than every
geometric sequence in `n`, so the theta series in `z` can be differentiated termwise any number of
times (`TauCeti.SuperGeometricDecay`). Finally, as `im τ → ∞`, `θ(z, τ) → 1` and
`θ(z + τ/2, τ) → 1 + e^{-2πiz}`, locally uniformly in `z`, by dominated convergence of the theta
series, so finite combinations of theta values tend to the sum of their coefficients.

## Main results

* `TauCeti.jacobiTheta₂_add_intCast`, `TauCeti.jacobiTheta₂_add_intCast_mul`: for integers `m`,
  `n`, `θ(z + m, τ) = θ(z, τ)` and `θ(z + nτ, τ) = e^{-πin(nτ + 2z)} θ(z, τ)`.
* `TauCeti.jacobiTheta₂_add_one_right`: `θ(z, τ + 1) = θ(z + 1/2, τ)`.
* `TauCeti.superGeometricDecay_jacobiTheta₂_term`: for `0 < τ.im` the terms
  `e^{2πinw + πin²τ}` decay super-geometrically in `n`.
* `TauCeti.integral_cexp_mul_jacobiTheta₂_mul_add`: the Fourier coefficients of `x ↦ θ(kx + w, τ)`
  for a nonzero integer `k`, by termwise integration of the theta series.
* `TauCeti.tendsto_jacobiTheta₂_comap_im_atTop`: `θ(z, τ) → 1` as `im τ → ∞` and `z → z₀`.
* `TauCeti.tendsto_jacobiTheta₂_add_div_two_comap_im_atTop`: `θ(z + τ/2, τ) → 1 + e^{-2πiz₀}` as
  `im τ → ∞` and `z → z₀`.
* `TauCeti.tendsto_sum_mul_jacobiTheta₂`: hence a finite combination `∑ c_i θ(z_i, τ)` tends to
  `∑ c_i` as `im τ → ∞`.

## Attribution

The limits as `z` varies with `τ` are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/JacobiElliptic/SpecialValues/ModulusLimits.lean`.
-/

public section

open Complex MeasureTheory
open scoped Real Interval

namespace TauCeti

/-! ### Lattice translations and `τ ↦ τ + 1` -/

/-- The two-variable theta function is `1`-periodic in `z`, so it is invariant under translation
by an integer `m`. -/
theorem jacobiTheta₂_add_intCast (z τ : ℂ) (m : ℤ) : jacobiTheta₂ (z + m) τ = jacobiTheta₂ z τ := by
  have hper : Function.Periodic (jacobiTheta₂ · τ) 1 := fun w ↦ jacobiTheta₂_add_left w τ
  simpa using hper.int_mul m z

/-- Quasi-periodicity under translation by `nτ` for an integer `n`:
`θ(z + nτ, τ) = e^{-πin(nτ + 2z)} θ(z, τ)`. -/
theorem jacobiTheta₂_add_intCast_mul (z τ : ℂ) (n : ℤ) :
    jacobiTheta₂ (z + n * τ) τ = cexp (-π * I * n * (n * τ + 2 * z)) * jacobiTheta₂ z τ := by
  unfold jacobiTheta₂
  conv_rhs => rw [← tsum_mul_left, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [jacobiTheta₂_term, ← exp_add, Equiv.coe_addRight, Int.cast_add]
  ring_nf

/-- The effect of `τ ↦ τ + 1`: `θ(z, τ + 1) = θ(z + 1/2, τ)`, since `e^{πin²} = e^{πin}` for every
integer `n`. -/
theorem jacobiTheta₂_add_one_right (z τ : ℂ) :
    jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  unfold jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  rw [jacobiTheta₂_term, jacobiTheta₂_term, exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  have hk' : (n : ℂ) * (n - 1) = k + k := by exact_mod_cast hk
  linear_combination π * I * hk'

/-! ### Decay of the terms -/

/-- For `0 < τ.im`, the terms `e^{2πinw + πin²τ}` of the theta series decay faster than every
geometric sequence in `n`. -/
theorem superGeometricDecay_jacobiTheta₂_term (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    SuperGeometricDecay (jacobiTheta₂_term · w τ) := by
  refine SuperGeometricDecay.of_summable_norm_mul_zpow fun ρ hρ ↦ ?_
  -- Multiplying the `n`-th term by `ρ ^ n` shifts `w` by `-i log ρ / (2π)`.
  refine (summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff
    (w - (Real.log ρ / (2 * π) : ℝ) * I) τ).2 hτ)).congr fun n ↦ ?_
  have hρn : ρ ^ n = Real.exp (n * Real.log ρ) := by rw [Real.exp_intCast_mul, Real.exp_log hρ]
  rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term, hρn, ← Real.exp_add]
  congr 1
  simp only [sub_im, mul_I_im, ofReal_re]
  field_simp
  ring

/-! ### Fourier coefficients -/

/-- **Fourier coefficients of a rescaled theta function.** For a nonzero integer `k`, the function
`x ↦ θ(kx + w, τ)` is `1`-periodic with Fourier series `∑_n e^{2πinw + πin²τ} e^{2πiknx}`, so its
Fourier coefficient at frequency `-j` is the term of index `-j / k` when `k ∣ j`, and `0`
otherwise. -/
theorem integral_cexp_mul_jacobiTheta₂_mul_add {k : ℤ} (hk : k ≠ 0) (j : ℤ) (w : ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ∫ x in (0 : ℝ)..1, cexp (2 * π * I * j * x) * jacobiTheta₂ (k * x + w) τ =
      if k ∣ j then jacobiTheta₂_term (-(j / k)) w τ else 0 := by
  -- Integrate the theta series termwise: each term is a multiple of `e^{2πi(j + kn)x}`.
  let f : ℤ → ContinuousMap ℝ ℂ := fun n ↦
    ⟨fun x ↦ jacobiTheta₂_term n w τ * cexp (2 * π * I * (j + k * n) * x), by fun_prop⟩
  have hterm (x : ℝ) :
      cexp (2 * π * I * j * x) * jacobiTheta₂ (k * x + w) τ = ∑' n, f n x := by
    rw [jacobiTheta₂, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [f, ContinuousMap.coe_mk, jacobiTheta₂_term, ← exp_add]
    ring_nf
  have hnorm (n : ℤ) :
      ‖(f n).restrict (⟨[[(0 : ℝ), 1]], isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ ≤
        ‖jacobiTheta₂_term n w τ‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ ?_
    simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk, norm_mul]
    rw [show 2 * π * I * (j + k * n) * (x : ℂ) = ((2 * π * (j + k * n) * x : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
    (summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff w τ).2 hτ))
  have hint (n : ℤ) : ∫ x in (0 : ℝ)..1, f n x =
      if j + k * n = 0 then jacobiTheta₂_term n w τ else 0 := by
    simp only [f, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_const_mul]
    split_ifs with hn
    · have : (j : ℂ) + k * n = 0 := by exact_mod_cast hn
      simp [this]
    · have hn' : (j : ℂ) + k * n ≠ 0 := by exact_mod_cast hn
      rw [integral_exp_mul_complex (by simp [hn', Real.pi_ne_zero, I_ne_zero]),
        show 2 * π * I * (j + k * n) * ((1 : ℝ) : ℂ) = ((j + k * n : ℤ) : ℂ) * (2 * π * I) by
          push_cast; ring, exp_int_mul_two_pi_mul_I]
      simp
  rw [intervalIntegral.integral_congr fun x _ ↦ hterm x,
    ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum, tsum_congr hint]
  split_ifs with hkj
  · obtain ⟨q, rfl⟩ := hkj
    rw [Int.mul_ediv_cancel_left q hk,
      tsum_eq_single (-q) fun n hn ↦ ite_eq_right_iff.2 fun h ↦ (hn ?_).elim]
    · simp
    · have : k * (q + n) = 0 := by rw [mul_add]; exact h
      rcases mul_eq_zero.1 this with h | h
      · exact (hk h).elim
      · omega
  · exact (tsum_congr fun n ↦ ite_eq_right_iff.2 fun h ↦
      (hkj ⟨-n, by linear_combination h⟩).elim).trans tsum_zero

/-! ### The limit at `i∞` -/

/-- For `|a| ≤ 1/2` the coefficient `n² + 2an` of `πiτ` in the terms of `θ(z + aτ, τ)` is at least
`n² - |n|`, and so it is nonnegative. -/
private theorem sq_sub_abs_le_sq_add_two_mul {a : ℝ} (ha : |a| ≤ 1 / 2) (n : ℤ) :
    (n : ℝ) ^ 2 - |(n : ℝ)| ≤ (n : ℝ) ^ 2 + 2 * a * n ∧ 0 ≤ (n : ℝ) ^ 2 + 2 * a * n := by
  have h : |a * n| ≤ 1 / 2 * |(n : ℝ)| := by rw [abs_mul]; gcongr
  have h' : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by exact_mod_cast sq_abs n ▸ Int.le_self_sq |n|
  constructor <;> linarith [neg_abs_le (a * n)]

/-- The norm of the terms of `θ(z + aτ, τ)`. -/
private theorem norm_jacobiTheta₂_term_add_mul (a : ℝ) (n : ℤ) (z τ : ℂ) :
    ‖jacobiTheta₂_term n (z + a * τ) τ‖ =
      rexp (-π * (n ^ 2 + 2 * a * n) * τ.im + -(2 * π * n * z.im)) := by
  rw [norm_jacobiTheta₂_term, add_im, im_ofReal_mul]
  ring_nf

/-- The terms of `θ(z + aτ, τ)` with `|a| ≤ 1/2` are bounded uniformly for `|im z| ≤ S` and
`1 ≤ im τ`. -/
private theorem norm_jacobiTheta₂_term_add_mul_le {a : ℝ} (ha : |a| ≤ 1 / 2) {z τ : ℂ} {S : ℝ}
    (hz : |z.im| ≤ S) (hτ : 1 ≤ τ.im) (n : ℤ) :
    ‖jacobiTheta₂_term n (z + a * τ) τ‖ ≤ rexp (-π * (1 * n ^ 2 - 2 * (S + 1 / 2) * |n|)) := by
  obtain ⟨h1, h0⟩ := sq_sub_abs_le_sq_add_two_mul ha n
  rw [norm_jacobiTheta₂_term_add_mul, Real.exp_le_exp]
  have h2 : |n * z.im| ≤ |(n : ℝ)| * S := by rw [abs_mul]; gcongr
  have h3 := le_mul_of_one_le_right h0 hτ
  have h4 : 0 ≤ ((n : ℝ) ^ 2 + 2 * a * n) * τ.im + 2 * (n * z.im) -
      (1 * n ^ 2 - 2 * (S + 1 / 2) * |(n : ℝ)|) := by
    linarith [neg_abs_le (n * z.im)]
  push_cast
  linarith [mul_nonneg Real.pi_pos.le h4]

open Filter Topology in
/-- For `z → z₀`, `im τ → ∞` and `|a| ≤ 1/2`, the `n`-th term `e^{2πinz + πi(n² + 2an)τ}` of
`θ(z + aτ, τ)` tends to `e^{2πinz₀}` if `n² + 2an = 0`, and to `0` otherwise. -/
private theorem tendsto_jacobiTheta₂_term_add_mul {α : Type*} {l : Filter α} {z τ : α → ℂ}
    {z₀ : ℂ} (hz : Tendsto z l (𝓝 z₀)) (hτ : Tendsto τ l (comap im atTop)) {a : ℝ}
    (ha : |a| ≤ 1 / 2) (n : ℤ) :
    Tendsto (fun x ↦ jacobiTheta₂_term n (z x + a * τ x) (τ x)) l
      (𝓝 (if (n : ℝ) ^ 2 + 2 * a * n = 0 then cexp (2 * π * I * n * z₀) else 0)) := by
  split_ifs with hn
  · have hn' : (n : ℂ) ^ 2 + 2 * a * n = 0 := by exact_mod_cast hn
    refine ((continuous_exp.tendsto _).comp (hz.const_mul (2 * π * I * n))).congr fun x ↦ ?_
    rw [Function.comp_apply, jacobiTheta₂_term]
    congr 1
    linear_combination -(π * I * τ x) * hn'
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_jacobiTheta₂_term_add_mul]
    have hpos := (sq_sub_abs_le_sq_add_two_mul ha n).2.lt_of_ne' hn
    exact Real.tendsto_exp_atBot.comp (((tendsto_comap_iff.1 hτ).const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hpos)).atBot_add
        (((continuous_im.tendsto z₀).comp hz).const_mul (2 * π * n)).neg)

open Filter Topology in
/-- For `z → z₀`, `im τ → ∞` and `|a| ≤ 1/2`, the limit of `θ(z + aτ, τ)` is the sum of the limits
of its terms. -/
private theorem tendsto_jacobiTheta₂_add_mul {α : Type*} {l : Filter α} {z τ : α → ℂ} {z₀ : ℂ}
    (hz : Tendsto z l (𝓝 z₀)) (hτ : Tendsto τ l (comap im atTop)) {a : ℝ} (ha : |a| ≤ 1 / 2) :
    Tendsto (fun x ↦ jacobiTheta₂ (z x + a * τ x) (τ x)) l
      (𝓝 (∑' n : ℤ, if (n : ℝ) ^ 2 + 2 * a * n = 0 then cexp (2 * π * I * n * z₀) else 0)) := by
  have hz' := ((continuous_im.tendsto z₀).comp hz).abs.eventually_le_const (lt_add_one _)
  have hbound : ∀ᶠ x in l, ∀ n : ℤ, ‖jacobiTheta₂_term n (z x + a * τ x) (τ x)‖ ≤
      |(n : ℝ)| ^ 0 * rexp (-π * (1 * n ^ 2 - 2 * (|z₀.im| + 1 + 1 / 2) * |n|)) := by
    filter_upwards [(tendsto_comap_iff.1 hτ).eventually_ge_atTop 1, hz'] with x hτx hzx n
    rw [pow_zero, one_mul]
    exact norm_jacobiTheta₂_term_add_mul_le ha hzx hτx n
  exact (tendsto_tsum_of_dominated_convergence
    (summable_pow_mul_jacobiTheta₂_term_bound _ one_pos 0)
      (tendsto_jacobiTheta₂_term_add_mul hz hτ ha) hbound).congr fun x ↦ by rw [jacobiTheta₂]

open Filter Topology in
/-- The two-variable theta function `θ(z, τ)` tends to `1`, its constant term, as `im τ → ∞`,
locally uniformly in `z`: the limit holds along every filter along which `z` converges. -/
theorem tendsto_jacobiTheta₂_comap_im_atTop {α : Type*} {l : Filter α} {z τ : α → ℂ} {z₀ : ℂ}
    (hz : Tendsto z l (𝓝 z₀)) (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiTheta₂ (z x) (τ x)) l (𝓝 1) := by
  have h := tendsto_jacobiTheta₂_add_mul hz hτ (a := 0) (by simp)
  have hn (n : ℤ) : (n : ℝ) ^ 2 + 2 * 0 * n = 0 ↔ n = 0 := by simp
  simpa [hn] using h

open Filter Topology in
/-- At the half period, `θ(z + τ/2, τ)` tends to `1 + e^{-2πiz₀}`, the sum of its terms of index
`0` and `-1`, as `im τ → ∞` and `z → z₀`. -/
theorem tendsto_jacobiTheta₂_add_div_two_comap_im_atTop {α : Type*} {l : Filter α} {z τ : α → ℂ}
    {z₀ : ℂ} (hz : Tendsto z l (𝓝 z₀)) (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiTheta₂ (z x + τ x / 2) (τ x)) l
      (𝓝 (1 + cexp (-(2 * π * I * z₀)))) := by
  have h := tendsto_jacobiTheta₂_add_mul hz hτ (a := 1 / 2) (by norm_num [abs_le])
  have hn (n : ℤ) : (n : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) * n = 0 ↔ n ∈ ({0, -1} : Finset ℤ) := by
    rw [show (n : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) * n = n * (n + 1) by ring, mul_eq_zero,
      Finset.mem_insert, Finset.mem_singleton, eq_neg_iff_add_eq_zero]
    norm_cast
  simp_rw [hn] at h
  rw [tsum_eq_sum (s := {0, -1}) fun n hn ↦ ite_eq_right hn] at h
  convert h using 2 with x
  · push_cast
    ring_nf
  · simp

open Filter Topology in
/-- A finite combination `∑_{i ∈ s} c_i θ(z_i, τ)` of two-variable theta values tends to the sum
`∑_{i ∈ s} c_i` of its coefficients as `im τ → ∞`. -/
theorem tendsto_sum_mul_jacobiTheta₂ {ι α : Type*} {l : Filter α} {τ : α → ℂ}
    (hτ : Tendsto τ l (comap im atTop)) (s : Finset ι) (c z : ι → ℂ) :
    Tendsto (fun x ↦ ∑ i ∈ s, c i * jacobiTheta₂ (z i) (τ x)) l (𝓝 (∑ i ∈ s, c i)) := by
  simpa using tendsto_finsetSum s fun i _ ↦
    (tendsto_jacobiTheta₂_comap_im_atTop (tendsto_const_nhds (x := z i)) hτ).const_mul (c i)

end TauCeti
