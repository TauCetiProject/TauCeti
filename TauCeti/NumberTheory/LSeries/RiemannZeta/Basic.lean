/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.PSeries
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.Positivity
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# The Riemann zeta function at real arguments

For a real `s > 1`, Mathlib's `riemannZeta s` is the sum of the complex Dirichlet series
`∑ 1 / n ^ s`. This file records the corresponding statements for the real series: the real
`p`-series `∑ (n + 1) ^ (-s)` sums to the real part of `riemannZeta s`, giving
`‖ζ(s)‖ ≤ Re ζ(Re s)` on `Re s > 1` and (via `TauCeti.tsum_nat_rpow_neg_le_two`)
`‖ζ(s)‖ ≤ 2` and `Re ζ(s) ≤ 2` on `Re s ≥ 2`. By conjugation symmetry (`riemannZeta_conj`),
`riemannZeta` is real-valued along the entire real axis
(`((riemannZeta s).re : ℂ) = riemannZeta s`). Together with Mathlib's
`riemannZeta_re_pos_of_one_lt` and `riemannZeta_im_eq_zero_of_one_lt`, this identifies the real
normalizing constant of a `p`-series, as needed for the Zipf law on the positive integers.

The file also proves that `riemannZeta` is measurable, so that families of laws normalized by its
real values are measurable in their parameter.

On the critical strip the series diverges, and the sign of `ζ(σ)` for real `0 < σ < 1` comes from
the alternating series `η(s) = ∑ (-1) ^ (n + 1) n⁻ˢ = (1 - 2 ^ (1 - s)) ζ(s)`. Its partial sums
are `0` or `1`, so partial summation continues it to `Re s > 0` as
`s ∫_1^∞ A(t) t^(-s-1) dt` with `0 ≤ A(t) ≤ 1` and `A = 1` on `[1, 2)`. For real `0 < σ < 1`
this integral is positive while `1 - 2 ^ (1 - σ)` is negative, so `ζ(σ) < 0`. This is the sign
of the zeta factor in the products of L-functions with nonnegative coefficients used in
Siegel's theorem on real zeros.

## Main results

* `TauCeti.ofReal_riemannZeta_re` and `TauCeti.ofReal_riemannZeta_ofReal_re`:
  `((riemannZeta s).re : ℂ) = riemannZeta s` whenever `s.im = 0` (in particular for real `s`);
* `TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re`: `∑ (n + 1) ^ (-s) = Re ζ(s)` for `s > 1`;
* `TauCeti.hasSum_nat_rpow_neg_riemannZeta_re`: the same series indexed from `n = 0` with the
  vanishing term `0 ^ (-s)`;
* `TauCeti.hasSum_pnat_rpow_neg_inv_sub_one_add_riemannZeta₀_re`: the same series over the
  positive integers, with the pole at `s = 1` split off as `(s - 1)⁻¹ + Re ζ₀(s)`;
* `TauCeti.norm_riemannZeta_le`, `TauCeti.norm_riemannZeta_le_two`, and
  `TauCeti.riemannZeta_re_le_two`: `‖ζ(s)‖ ≤ Re ζ(Re s)` for `Re s > 1`, and `‖ζ(s)‖ ≤ 2` and
  `Re ζ(s) ≤ 2` for `Re s ≥ 2`;
* `TauCeti.norm_LSeries_le_riemannZeta_re`: `‖L(f, s)‖ ≤ Re ζ(Re s)` for `Re s > 1` when every
  coefficient has norm at most `1`;
* `TauCeti.norm_riemannZeta_sub_one_le`, `TauCeti.two_sub_pi_sq_div_six_le_riemannZeta_re` and
  `TauCeti.riemannZeta_re_pos_of_two_le_re`: `‖ζ(s) - 1‖ ≤ Re ζ(Re s) - 1` for `Re s > 1`, so
  `Re ζ(s) ≥ 2 - π² / 6 > 0` for `Re s ≥ 2`;
* `TauCeti.one_lt_riemannZeta_re` and `TauCeti.strictAntiOn_riemannZeta_re`: `1 < Re ζ(σ)` for
  real `σ > 1`, and `σ ↦ Re ζ(σ)` is strictly decreasing on `(1, ∞)`.
* `TauCeti.tendsto_sub_one_mul_riemannZeta_nhdsGT`: `(x - 1) ζ(x) → 1` as real `x → 1⁺`.
* `TauCeti.measurable_riemannZeta`: the Riemann zeta function is measurable.
* `TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta`: the alternating series
  `∑ (-1) ^ (n + 1) n⁻ˢ` is `(1 - 2 ^ (1 - s)) ζ(s)` for `Re s > 1`.
* `TauCeti.hasSum_two_mul_add_one_cpow_neg_riemannZeta`: the odd terms `∑ (2 k + 1) ^ (-s)` of the
  zeta series sum to `(1 - 2 ^ (-s)) ζ(s)` for `Re s > 1`.
* `TauCeti.one_sub_two_cpow_mul_riemannZeta_eq_mul_integral`: the partial-summation integral of
  the alternating series represents `(1 - 2 ^ (1 - s)) ζ(s)` on `Re s > 0`, `s ≠ 1`.
* `TauCeti.tendsto_one_sub_two_cpow_mul_riemannZeta`: `(1 - 2 ^ (1 - s)) ζ(s) → log 2`
  as `s → 1`.
* `TauCeti.riemannZeta_lt_zero`: `ζ(σ)` is a negative real number for real `0 < σ < 1`.

## References

* H. Davenport, *Multiplicative Number Theory*, the chapter on Siegel's theorem.
* B. Braams, `lean-DLMF`, `DLMF/Theta/Integrals.lean`
  <https://github.com/bjbraams/lean-DLMF>, for the limit of the alternating zeta factor at `s = 1`.
-/

public section

open Complex Filter Finset
open scoped Topology ComplexOrder

namespace TauCeti

/-- For every complex `s` on the real axis (`s.im = 0`), `riemannZeta s` equals the coercion of its
real part. -/
theorem ofReal_riemannZeta_re {s : ℂ} (hs : s.im = 0) :
    ((riemannZeta s).re : ℂ) = riemannZeta s :=
  conj_eq_iff_re.mp (by rw [← riemannZeta_conj, conj_eq_iff_im.mpr hs])

/-- At every real point `s`, `riemannZeta s` equals the coercion of its real part. -/
theorem ofReal_riemannZeta_ofReal_re (s : ℝ) : ((riemannZeta s).re : ℂ) = riemannZeta s :=
  ofReal_riemannZeta_re (ofReal_im s)

/-- For real `s > 1`, the real series `∑ (n + 1) ^ (-s)` sums to the real part of `riemannZeta s`.
-/
theorem hasSum_nat_add_one_rpow_neg_riemannZeta_re {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) (riemannZeta s).re := by
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-s) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s < -1))
  have hζ : riemannZeta s = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), ofReal_tsum]
    congr 1 with n
    rw [ofReal_cpow (by positivity), one_div, ← cpow_neg]
    norm_cast
  rw [hζ, ofReal_re]
  exact hsum.hasSum

/-- For real `s > 1`, the real series `∑ n ^ (-s)` over all natural numbers sums to the real part of
`riemannZeta s`; its `n = 0` term is `0 ^ (-s) = 0`. -/
theorem hasSum_nat_rpow_neg_riemannZeta_re {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => (n : ℝ) ^ (-s)) (riemannZeta s).re := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Real.zero_rpow (by linarith : -s ≠ 0)] using
    hasSum_nat_add_one_rpow_neg_riemannZeta_re hs

/-- As `s` approaches one, the real series `∑ n ^ (-2s)` tends to `π² / 6`. -/
theorem tendsto_tsum_nat_rpow_neg_two_mul :
    Tendsto (fun s : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ (-(2 * s))) (𝓝 1) (𝓝 (Real.pi ^ 2 / 6)) := by
  have harg : Tendsto (fun s : ℝ ↦ ((2 * s : ℝ) : ℂ)) (𝓝 1) (𝓝 2) := by
    have hc : Continuous fun s : ℝ ↦ ((2 * s : ℝ) : ℂ) := by fun_prop
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto
  have hz := ((differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).continuousAt.tendsto.comp
    harg).re
  rw [riemannZeta_two] at hz
  refine (show Tendsto (fun s : ℝ ↦ (riemannZeta (2 * s : ℝ)).re) (𝓝 1)
    (𝓝 (Real.pi ^ 2 / 6)) by simpa [← Complex.ofReal_pow] using hz).congr' ?_
  filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
  exact (hasSum_nat_rpow_neg_riemannZeta_re
    (by linarith : 1 < 2 * s)).tsum_eq.symm

/-- For real `s > 1`, the real series `∑_{m ≥ 1} m ^ (-s)` over the positive integers sums to
`(s - 1)⁻¹ + Re ζ₀(s)`, the pole of `riemannZeta` at `1` split off with `riemannZeta₀`. -/
theorem hasSum_pnat_rpow_neg_inv_sub_one_add_riemannZeta₀_re {s : ℝ} (hs : 1 < s) :
    HasSum (fun m : ℕ+ ↦ (m : ℝ) ^ (-s)) ((s - 1)⁻¹ + (riemannZeta₀ s).re) := by
  have h := hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  rw [riemannZeta_eq_inv_sub_add (by exact_mod_cast hs.ne'), add_re, ← ofReal_one, ← ofReal_sub,
    ← ofReal_inv, ofReal_re] at h
  exact Equiv.pnatEquivNat.symm.hasSum_iff.mp (by simpa [Function.comp_def] using h)

private theorem norm_one_div_nat_add_one_cpow (s : ℂ) (n : ℕ) :
    ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
  rw [one_div, norm_inv, hcast, norm_cpow_eq_rpow_re_of_pos (by positivity),
    ← Real.rpow_neg (by positivity)]

/-- On `Re s > 1`, `‖ζ(s)‖` is bounded by `Re ζ(Re s)`. -/
theorem norm_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ (riemannZeta s.re).re := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact tsum_of_norm_bounded (hasSum_nat_add_one_rpow_neg_riemannZeta_re hs)
    fun n ↦ (norm_one_div_nat_add_one_cpow s n).le

/-- On `Re s > 1`, an `L`-series with coefficients of norm at most `1` is dominated termwise by
that of `ζ`: `‖L(f, s)‖ ≤ Re ζ(Re s)`. -/
theorem norm_LSeries_le_riemannZeta_re {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : ‖LSeries f s‖ ≤ (riemannZeta s.re).re := by
  refine tsum_of_norm_bounded (hasSum_nat_rpow_neg_riemannZeta_re hs) fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0, Real.zero_rpow (by linarith : -s.re ≠ 0)]
  · calc
      ‖f n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re :=
        div_le_div_of_nonneg_right (hf n) (Real.rpow_nonneg n.cast_nonneg _)
      _ = (n : ℝ) ^ (-s.re) := by rw [one_div, Real.rpow_neg n.cast_nonneg]

/-- On `Re s > 1`, `‖ζ(s) - 1‖` is bounded by `Re ζ(Re s) - 1`: both are controlled by the series
`∑ n⁻ˢ` with its term `n = 1` removed. -/
theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - 1‖ ≤ (riemannZeta s.re).re - 1 := by
  have hsum := hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hc : HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact (Summable.of_norm (by simpa only [norm_one_div_nat_add_one_cpow] using
      hsum.summable)).hasSum
  have hc1 := (hasSum_nat_add_iff' 1).mpr hc
  have hr1 := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [range_one, sum_singleton, CharP.cast_eq_zero, zero_add, one_cpow, div_one,
    Real.one_rpow] at hc1 hr1
  rw [← hc1.tsum_eq]
  exact tsum_of_norm_bounded hr1 fun n ↦ (norm_one_div_nat_add_one_cpow s (n + 1)).le

/-- For real `σ > 1`, `1 < Re ζ(σ)`: the term `n = 1` of `∑ n ^ (-σ)` is `1` and the term `n = 2`
is positive. -/
theorem one_lt_riemannZeta_re {σ : ℝ} (hσ : 1 < σ) : 1 < (riemannZeta σ).re := by
  have h := sum_le_hasSum ({0, 1} : Finset ℕ) (fun n _ ↦ by positivity)
    (hasSum_nat_add_one_rpow_neg_riemannZeta_re hσ)
  rw [Finset.sum_pair zero_ne_one] at h
  have h2 : (0 : ℝ) < ((1 : ℕ) + 1 : ℝ) ^ (-σ) := by positivity
  simp only [Nat.cast_zero, zero_add, Real.one_rpow] at h
  linarith

/-- `σ ↦ Re ζ(σ)` is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_riemannZeta_re :
    StrictAntiOn (fun σ : ℝ ↦ (riemannZeta σ).re) (Set.Ioi 1) := by
  intro x (hx : 1 < x) y (hy : 1 < y) hxy
  have h := LSeries.strictAntiOn_re_of_exists_pos (a := 1) (fun _ _ ↦ by simp)
    ⟨2, le_rfl, by simp⟩ (LSeriesSummable_one_iff.mpr (by simpa using hx))
    (LSeriesSummable_one_iff.mpr (by simpa using hy)) hxy
  simpa only [LSeries_one_eq_riemannZeta (by simpa using hx : 1 < (x : ℂ).re),
    LSeries_one_eq_riemannZeta (by simpa using hy : 1 < (y : ℂ).re)] using h

/-- On `Re s ≥ 2`, `‖ζ(s)‖ ≤ 2`. -/
theorem norm_riemannZeta_le_two {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  have hs1 : 1 < s.re := one_lt_two.trans_le hs
  refine (norm_riemannZeta_le hs1).trans ?_
  rw [← (hasSum_nat_rpow_neg_riemannZeta_re hs1).tsum_eq]
  exact tsum_nat_rpow_neg_le_two hs

/-- On `Re s ≥ 2`, `Re ζ(s) ≤ 2`. -/
theorem riemannZeta_re_le_two {s : ℂ} (hs : 2 ≤ s.re) : (riemannZeta s).re ≤ 2 :=
  (re_le_norm (riemannZeta s)).trans (norm_riemannZeta_le_two hs)

/-- On `Re s ≥ 2`, `Re ζ(s) ≥ 2 - π² / 6`, which is positive: `ζ(s)` lies within `ζ(2) - 1` of
`1`. -/
theorem two_sub_pi_sq_div_six_le_riemannZeta_re {s : ℂ} (hs : 2 ≤ s.re) :
    2 - Real.pi ^ 2 / 6 ≤ (riemannZeta s).re := by
  have hs1 : 1 < s.re := one_lt_two.trans_le hs
  have hζ2 : (riemannZeta s.re).re ≤ Real.pi ^ 2 / 6 := by
    have h2 : (riemannZeta ((2 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
      rw [ofReal_ofNat, riemannZeta_two]; norm_cast
    rcases hs.eq_or_lt with h | h
    · rw [← h, h2]
    · exact h2 ▸ (strictAntiOn_riemannZeta_re (Set.mem_Ioi.mpr one_lt_two) hs1 h).le
  have hre := (abs_le.mp (abs_re_le_norm (riemannZeta s - 1))).1
  rw [sub_re, one_re] at hre
  linarith [norm_riemannZeta_sub_one_le hs1]

/-- On `Re s ≥ 2`, `Re ζ(s) > 0`. -/
theorem riemannZeta_re_pos_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) : 0 < (riemannZeta s).re :=
  lt_of_lt_of_le (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
    (two_sub_pi_sq_div_six_le_riemannZeta_re hs)

/-- **The residue of `ζ` at `1` along the reals.** `(x - 1) ζ(x) → 1` as the real variable `x`
tends to `1` from the right. -/
theorem tendsto_sub_one_mul_riemannZeta_nhdsGT :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * riemannZeta x) (𝓝[>] 1) (𝓝 1) :=
  riemannZeta_residue_one.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun x hx ↦ by simpa using (Set.mem_Ioi.mp hx).ne')

/-- The Riemann zeta function is measurable: it is continuous away from its pole at `1`. -/
@[fun_prop]
theorem measurable_riemannZeta : Measurable riemannZeta :=
  measurable_of_continuousOn_compl_singleton 1 differentiableOn_riemannZeta.continuousOn

/-- **The alternating zeta series.** On `Re s > 1`, the Dirichlet series
`η(s) = ∑ (-1) ^ (n + 1) n⁻ˢ` equals `(1 - 2 ^ (1 - s)) ζ(s)`. Writing
`(-1) ^ (n + 1) = 2 χ₀(n) - 1` with `χ₀` the principal character modulo `2` gives
`η(s) = 2 (1 - 2⁻ˢ) ζ(s) - ζ(s)`. -/
theorem LSeries_neg_one_pow_add_one_eq_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (-1 : ℂ) ^ (n + 1)) s = (1 - 2 ^ (1 - s)) * riemannZeta s := by
  set χ : DirichletCharacter ℂ 2 := 1
  have hχ : (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) = (2 : ℂ) • (fun n : ℕ ↦ χ n) - 1 := by
    funext n
    rcases Nat.even_or_odd n with h | h
    · have : ¬ IsUnit (n : ZMod 2) := by
        rw [ZMod.natCast_eq_zero_iff_even.mpr h]; exact not_isUnit_zero
      simp [MulChar.map_nonunit χ this, h.add_one.neg_one_pow]
    · rw [Pi.sub_apply, Pi.smul_apply, ZMod.natCast_eq_one_iff_odd.mpr h]
      simp [pow_succ, h.neg_one_pow]; norm_num
  have hL : LSeries ((2 : ℂ) • (fun n : ℕ ↦ χ n) - 1) s = 2 * χ.LFunction s - riemannZeta s := by
    rw [LSeries_sub ((χ.LSeriesSummable_of_one_lt_re hs).smul 2) (LSeriesSummable_one_iff.mpr hs),
      LSeries_smul, LSeries_one_eq_riemannZeta hs, χ.LFunction_eq_LSeries hs]
  have hχζ : χ.LFunction s = (1 - 2 ^ (-s)) * riemannZeta s := by
    simpa [χ, Nat.prime_two.primeFactors] using
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2) (fun h ↦ by simp [h] at hs)
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  rw [hχ, hL, hχζ, h2]
  ring

/-- `(1 - 2 ^ (1 - s)) ζ(s) → log 2` as `s → 1`. -/
theorem tendsto_one_sub_two_cpow_mul_riemannZeta :
    Tendsto (fun s : ℂ ↦ (1 - 2 ^ (1 - s)) * riemannZeta s) (𝓝[≠] 1)
      (𝓝 (Real.log 2 : ℂ)) := by
  have hφ : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (1 - s))
      ((2 : ℂ) ^ ((1 : ℂ) - 1) * Complex.log 2 * (-1)) 1 :=
    ((hasDerivAt_id (1 : ℂ)).const_sub 1).const_cpow (Or.inl two_ne_zero)
  have hA : Tendsto (fun s : ℂ ↦ (1 - 2 ^ (1 - s)) / (s - 1)) (𝓝[≠] 1)
      (𝓝 (Real.log 2 : ℂ)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hφ).neg
    have hlog : Complex.log 2 = (Real.log 2 : ℂ) :=
      ((ofReal_log zero_le_two).trans (by norm_num)).symm
    rw [sub_self, cpow_zero, one_mul, mul_neg_one, neg_neg, hlog] at h
    refine h.congr fun s ↦ ?_
    rw [slope_def_field, sub_self, cpow_zero]
    ring
  have h := hA.mul riemannZeta_residue_one
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp

/-- **The odd terms of the zeta series.** On `Re s > 1`, `∑ (2 k + 1) ^ (-s) = (1 - 2 ^ (-s)) ζ(s)`:
the even terms `(2 (k + 1)) ^ (-s)` of `ζ(s) = ∑ (m + 1) ^ (-s)` contribute `2 ^ (-s) ζ(s)`. -/
theorem hasSum_two_mul_add_one_cpow_neg_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦ (2 * (k : ℂ) + 1) ^ (-s)) ((1 - 2 ^ (-s)) * riemannZeta s) := by
  -- `ζ(s) = ∑ (m + 1) ^ (-s)`, split into the terms with `m` even and `m` odd.
  have hζ : HasSum (fun m : ℕ ↦ ((m : ℂ) + 1) ^ (-s)) (riemannZeta s) := by
    have hsum : Summable fun m : ℕ ↦ ((m : ℂ) + 1) ^ (-s) := by
      simpa [cpow_neg] using
        (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simpa [cpow_neg] using hsum.hasSum
  have hodd : HasSum (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
      ((2 : ℂ) ^ (-s) * riemannZeta s) := by
    refine (hζ.mul_left _).congr_fun fun k ↦ ?_
    have : (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * ((k + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, ofReal_mul_cpow (by norm_num)]
    norm_num
  have heven : HasSum (fun k : ℕ ↦ (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
      (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s)) :=
    (hζ.summable.comp_injective (mul_right_injective₀ two_ne_zero)).hasSum
  have hE : ∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s) = (1 - 2 ^ (-s)) * riemannZeta s := by
    linear_combination (heven.even_add_odd hodd).unique hζ
  rw [← hE]
  simpa using heven

/-- The sum of the reciprocal squares of the positive odd integers is `π²/8`. -/
theorem hasSum_one_div_two_mul_add_one_sq :
    HasSum (fun j : ℕ => (1 : ℝ) / (2 * j + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  apply Complex.hasSum_ofReal.mp
  convert TauCeti.hasSum_two_mul_add_one_cpow_neg_riemannZeta
    (s := (2 : ℕ)) (by norm_num) using 1
  · funext j
    simp only [cpow_neg, cpow_natCast]
    push_cast
    simp [one_div]
  · rw [cpow_neg, cpow_natCast]
    norm_num [riemannZeta_two]
    ring

/-- **Continuation of the alternating zeta series.** On `Re s > 0`, `s ≠ 1`, the function
`(1 - 2 ^ (1 - s)) ζ(s)` is the partial-summation integral `s ∫_1^∞ A(t) t^(-s-1) dt` of the
coefficients `(-1) ^ (k + 1)`, whose partial sums `A(t) = ∑_{1 ≤ k ≤ t} (-1) ^ (k + 1)` are `0` or
`1`. At `s = 1` the left side is `0` while the integral is positive. -/
theorem one_sub_two_cpow_mul_riemannZeta_eq_mul_integral {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    (1 - 2 ^ (1 - s)) * riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (-1 : ℂ) ^ (k + 1)) *
        (t : ℂ) ^ (-(s + 1)) := by
  set G : ℂ → ℂ := fun z ↦ z * ∫ t in Set.Ioi (1 : ℝ),
    (∑ k ∈ Icc 1 ⌊t⌋₊, (-1 : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-(z + 1))
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (-1 : ℂ) ^ (k + 1)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
      simpa using LSeries.norm_sum_Icc_neg_one_pow_add_one_le (R := ℂ) n⟩
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hG : AnalyticOnNhd ℂ (fun z ↦ (z - 1) * G z) {z : ℂ | 0 < z.re} :=
    ((differentiableOn_id.sub_const 1).mul
      (TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO _ hO)).analyticOnNhd hopen
  have hZ : AnalyticOnNhd ℂ (fun z ↦ (1 - 2 ^ (1 - z)) * riemannZeta₁ z) {z : ℂ | 0 < z.re} :=
    (DifferentiableOn.mul (by fun_prop) differentiable_riemannZeta₁.differentiableOn).analyticOnNhd
      hopen
  have heq : (fun z ↦ (z - 1) * G z) =ᶠ[𝓝 2] fun z ↦ (1 - 2 ^ (1 - z)) * riemannZeta₁ z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz₁ : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
    simp only [G]
    rw [← LSeries_eq_mul_integral _ le_rfl (zero_lt_one.trans hz)
      (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp) hz) hO,
      LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hz,
      riemannZeta_eq_inv_sub_mul (sub_ne_zero.mp hz₁)]
    field_simp
  have h := hG.eqOn_of_preconnected_of_eventuallyEq hZ (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  simp only [G] at h
  rw [riemannZeta_eq_inv_sub_mul hs₁]
  field_simp [sub_ne_zero.mpr hs₁]
  linear_combination -h

/-- The Riemann zeta function is a negative real number at every real point `0 < σ < 1`. -/
theorem riemannZeta_lt_zero {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) : riemannZeta σ < 0 := by
  set F : ℝ → ℂ := fun t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, (-1 : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-((σ : ℂ) + 1))
  set g : ℝ → ℝ := fun t ↦ if Even ⌊t⌋₊ then 0 else t ^ (-(σ + 1))
  have hFg : Set.EqOn F (fun t ↦ (g t : ℂ)) (Set.Ioi 1) := fun t ht ↦ by
    simp only [F, g, sum_Icc_neg_one_pow_add_one]
    split_ifs
    · simp
    · rw [one_mul, ofReal_cpow (zero_le_one.trans ht.le), ofReal_neg, ofReal_add, ofReal_one]
  have hFint : MeasureTheory.IntegrableOn F (Set.Ioi 1) :=
    TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO _ (r := 0)
      (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
        simpa using LSeries.norm_sum_Icc_neg_one_pow_add_one_le (R := ℂ) n⟩) (by simpa using h₀)
  have hgint : MeasureTheory.IntegrableOn g (Set.Ioi 1) := by
    simpa using (hFint.congr_fun hFg measurableSet_Ioi).re
  have hg₀ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t := by
    simp only [g]; split_ifs <;> positivity
  have hg : 0 < ∫ t in Set.Ioi (1 : ℝ), g t := by
    have hpos : 0 < ∫ t in (1 : ℝ)..2, g t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht ↦ ?_) one_lt_two
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two).mpr
          (hgint.mono_set Set.Ioc_subset_Ioi_self)
      · have : ⌊t⌋₊ = 1 := Nat.floor_eq_iff (by linarith [ht.1]) |>.mpr ⟨by simpa using ht.1.le,
          by norm_num; exact ht.2⟩
        simp only [g, this, Nat.not_even_one, ite_false]
        exact Real.rpow_pos_of_pos (by linarith [ht.1]) _
    rw [intervalIntegral.integral_of_le one_le_two] at hpos
    exact hpos.trans_le (MeasureTheory.setIntegral_mono_set hgint
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hg₀ t (by
        simp only [Set.mem_Ioi] at ht; linarith)) Set.Ioc_subset_Ioi_self.eventuallySubset)
  have hrep := one_sub_two_cpow_mul_riemannZeta_eq_mul_integral (s := σ) (by simpa using h₀)
    (by exact_mod_cast h₁.ne)
  have h2 : (2 : ℂ) ^ (1 - (σ : ℂ)) = ((2 : ℝ) ^ (1 - σ) : ℝ) := by
    rw [ofReal_cpow zero_le_two, ofReal_ofNat, ofReal_sub, ofReal_one]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hFg, integral_complex_ofReal,
    h2] at hrep
  have hc : 1 - (2 : ℝ) ^ (1 - σ) < 0 := sub_neg.mpr (Real.one_lt_rpow one_lt_two (by linarith))
  have hz : riemannZeta σ = ((σ * ∫ t in Set.Ioi (1 : ℝ), g t) / (1 - 2 ^ (1 - σ)) : ℝ) := by
    have hc' : (1 : ℂ) - ((2 : ℝ) ^ (1 - σ) : ℝ) ≠ 0 := by exact_mod_cast hc.ne
    push_cast
    rw [eq_div_iff hc', ← hrep]
    ring
  rw [hz]
  exact_mod_cast div_neg_of_pos_of_neg (mul_pos h₀ hg) hc

end TauCeti
