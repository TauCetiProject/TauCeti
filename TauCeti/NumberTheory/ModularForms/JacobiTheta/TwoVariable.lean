/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.Analysis.Complex.ExpSeries.Basic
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
times (`TauCeti.SuperGeometricDecay`). Finally, `θ(z, τ) → 1` as `im τ → ∞` for every `z`, by
dominated convergence of the theta series, so finite combinations of theta values tend to the sum
of their coefficients.

## Main results

* `TauCeti.jacobiTheta₂_add_intCast`, `TauCeti.jacobiTheta₂_add_intCast_mul`: for integers `m`,
  `n`, `θ(z + m, τ) = θ(z, τ)` and `θ(z + nτ, τ) = e^{-πin(nτ + 2z)} θ(z, τ)`.
* `TauCeti.jacobiTheta₂_add_one_right`: `θ(z, τ + 1) = θ(z + 1/2, τ)`.
* `TauCeti.superGeometricDecay_jacobiTheta₂_term`: for `0 < τ.im` the terms
  `e^{2πinw + πin²τ}` decay super-geometrically in `n`.
* `TauCeti.integral_cexp_mul_jacobiTheta₂_mul_add`: the Fourier coefficients of `x ↦ θ(kx + w, τ)`
  for a nonzero integer `k`, by termwise integration of the theta series.
* `TauCeti.tendsto_jacobiTheta₂_comap_im_atTop`: for every `z`, `θ(z, τ) → 1` as `im τ → ∞`.
* `TauCeti.tendsto_sum_mul_jacobiTheta₂`: hence a finite combination `∑ c_i θ(z_i, τ)` tends to
  `∑ c_i` as `im τ → ∞`.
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

open Filter Topology in
/-- For every `z`, the two-variable theta function `θ(z, τ)` tends to `1` as `im τ → ∞`, its
constant term. -/
theorem tendsto_jacobiTheta₂_comap_im_atTop (z : ℂ) :
    Tendsto (jacobiTheta₂ z) (comap im atTop) (𝓝 1) := by
  have hterm (n : ℤ) : Tendsto (fun τ ↦ jacobiTheta₂_term n z τ) (comap im atTop)
      (𝓝 (if n = 0 then 1 else 0)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [jacobiTheta₂_term] using tendsto_const_nhds
    simp only [hn, ↓reduceIte]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_jacobiTheta₂_term, sub_eq_add_neg]
    have hn' : -π * (n : ℝ) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (by positivity)
    exact Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ _ (tendsto_comap.const_mul_atTop_of_neg hn'))
  have hbound : ∀ᶠ τ in comap im atTop, ∀ n : ℤ,
      ‖jacobiTheta₂_term n z τ‖ ≤ |(n : ℝ)| ^ 0 * rexp (-π * (1 * n ^ 2 - 2 * |z.im| * |n|)) := by
    filter_upwards [tendsto_comap.eventually_ge_atTop 1] with τ hτ n
    rw [pow_zero, one_mul]
    exact norm_jacobiTheta₂_term_le one_pos le_rfl hτ n
  have h := tendsto_tsum_of_dominated_convergence
    (summable_pow_mul_jacobiTheta₂_term_bound |z.im| one_pos 0) hterm hbound
  rw [tsum_ite_eq] at h
  exact h.congr fun τ ↦ by rw [jacobiTheta₂]

open Filter Topology in
/-- A finite combination `∑_{i ∈ s} c_i θ(z_i, τ)` of two-variable theta values tends to the sum
`∑_{i ∈ s} c_i` of its coefficients as `im τ → ∞`. -/
theorem tendsto_sum_mul_jacobiTheta₂ {ι α : Type*} {l : Filter α} {τ : α → ℂ}
    (hτ : Tendsto τ l (comap im atTop)) (s : Finset ι) (c z : ι → ℂ) :
    Tendsto (fun x ↦ ∑ i ∈ s, c i * jacobiTheta₂ (z i) (τ x)) l (𝓝 (∑ i ∈ s, c i)) := by
  simpa using tendsto_finsetSum s fun i _ ↦
    ((tendsto_jacobiTheta₂_comap_im_atTop (z i)).comp hτ).const_mul (c i)

end TauCeti
