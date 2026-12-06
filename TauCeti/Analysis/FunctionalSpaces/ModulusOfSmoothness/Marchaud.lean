/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Module
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Marchaud's inequality

Marchaud's inequality bounds a modulus of smoothness of low order by an integral of a modulus of
higher order: for orders `1 ≤ k ≤ r`, an exponent `p` and `ρ = min 1 p`,

`ω_k(f, t)_p ^ ρ ≤ C t ^ (k ρ) ∫_t^∞ (u ^ (-k) ω_r(f, u)_p) ^ ρ du / u`

whenever `‖f‖_p < ∞`, for a translation-invariant measure on a normed additive group and functions
with values in a real normed space. The constant is explicit,
`C = 2 · 2 ^ (k ρ) (2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`; it depends on `k`, `r` and `ρ` only. It is
the converse, up to the integral, of the bound `ω_r(f, t)_p ^ ρ ≤ 2 ^ (r - k) ω_k(f, t)_p ^ ρ`, and
the main tool for comparing Besov quasi-norms built from moduli of different orders.

The proof rests on the identity `Δ_h = 2⁻¹ Δ_{2h} - 2⁻¹ Δ_h²`, which gives the doubling bound
`ω_k(f, t)_p ^ ρ ≤ 2 ^ (-k ρ) ω_k(f, 2 t)_p ^ ρ + 2 ^ k ω_{k+1}(f, t)_p ^ ρ`. Iterated over the
dyadic radii `2 ^ m t`, `m < N`, and closed off by `ω_k(f, s)_p ^ ρ ≤ 2 ^ k ‖f‖_p ^ ρ`, it bounds
`ω_k` by `ω_{k+1}`; an induction on `r - k` gives, for `k < r`, the discrete form

`ω_k(f, t)_p ^ ρ ≤ C (2 ^ (-N k ρ) ‖f‖_p ^ ρ + ∑_{m < N} 2 ^ (-m k ρ) ω_r(f, 2^m t)_p ^ ρ)`

for every `N`. Letting `N → ∞` removes the norm term, and comparing the dyadic sum with the
integral (each `ω_r(f, ·)_p` is monotone) gives the integral form. Keeping `N` finite with
`2 ^ N t ≤ 1` gives instead the form with an integral over `[t, 1]` and an added term
`C t ^ (k ρ) ‖f‖_p ^ ρ`, which is the natural one on the torus, where steps have norm at most
`1 / 2`. For `1 ≤ p` all bounds hold with `ρ = 1`; for `p < 1` they are stated for `ρ`-th powers,
the form in which the `ρ`-triangle inequality of `Lᵖ` lets them be summed.

## Main declarations

* `TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul` and
  `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_two_mul`: the doubling bound, for one
  difference and for the modulus.
* `Monotone.sum_rpow_le_lintegral_Ioc`: a dyadic sum `∑_{m < N} 2 ^ (-m k ρ) ω(2^m t) ^ ρ` of a
  monotone function is controlled by `t ^ (k ρ) ∫_t^{2^N t} (u ^ (-k) ω(u)) ^ ρ du / u`.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_sum`: the discrete form with `N` steps,
  for `k < r`.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_tsum`: the discrete form with all steps,
  for `‖f‖_p < ∞` and `k ≥ 1`.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_lintegral_Ioi`: **Marchaud's inequality**.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_lintegral_Ioc`: Marchaud's inequality
  with the integral over `[t, 1]` and the norm term, for every `f` and `k < r`.

## References

* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Chapter 2, §8, Theorem 8.1.
* Yu. Kolomoitsev, S. Tikhonov, *Properties of moduli of smoothness in `L_p(ℝ^d)`*,
  J. Approx. Theory 257 (2020), Property 7 and Remark 2.
-/

public section

noncomputable section

open Filter Topology Finset
open scoped ENNReal NNReal fwdDiff

namespace TauCeti

variable {G F : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : MeasureTheory.Measure G} [μ.IsAddRightInvariant]
  {p : ℝ≥0∞}

open MeasureTheory

/-- **Doubling the step of a difference**: for a translation-invariant measure and
`ρ = min 1 p`,
`‖Δ_h^j g‖_p ^ ρ ≤ 2 ^ (-j ρ) ‖Δ_{2h}^j g‖_p ^ ρ + 2 ^ j ‖Δ_h^{j+1} g‖_p ^ ρ`. -/
theorem eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul (g : G → F) (h : G) (j : ℕ) :
    eLpNorm (Δ_[h]^[j] g) p μ ^ (min 1 p).toReal ≤
      ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ j *
          eLpNorm (Δ_[2 • h]^[j] g) p μ ^ (min 1 p).toReal +
        2 ^ j * eLpNorm (Δ_[h]^[j + 1] g) p μ ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  set ρ := (min 1 p).toReal
  have ha : (2⁻¹ : ℝ≥0∞) ^ ρ ≤ 1 := ENNReal.rpow_le_one (by norm_num) ENNReal.toReal_nonneg
  have hhalf : ‖(2⁻¹ : ℝ)‖ₑ ^ ρ = (2⁻¹ : ℝ≥0∞) ^ ρ ∧ ‖(-2⁻¹ : ℝ)‖ₑ ^ ρ = (2⁻¹ : ℝ≥0∞) ^ ρ := by
    simp [eNorm_eq_nnNorm, ENNReal.coe_inv]
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    -- `Δ_h g = 2⁻¹ • Δ_{2h} g - 2⁻¹ • Δ_h (Δ_h g)`
    have hsplit : Δ_[h] g = (2⁻¹ : ℝ) • Δ_[2 • h] g + (-2⁻¹ : ℝ) • Δ_[h] (Δ_[h] g) := by
      ext x
      simp only [fwdDiff, two_nsmul, Pi.add_apply, Pi.smul_apply, ← add_assoc]
      module
    have hsecond : eLpNorm (Δ_[2 • h]^[j] (Δ_[h] (Δ_[h] g))) p μ ^ ρ ≤
        2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p μ ^ ρ := by
      simpa [Function.iterate_succ_apply] using
        eLpNorm_fwdDiff_iter_nsmul_rpow_min_le (μ := μ) hp (Δ_[h] (Δ_[h] g)) h 2 j
    have hfirst : eLpNorm (Δ_[2 • h]^[j] (Δ_[h] g)) p μ ^ ρ ≤
        (2⁻¹ : ℝ≥0∞) ^ ρ * eLpNorm (Δ_[2 • h]^[j + 1] g) p μ ^ ρ +
          (2⁻¹ : ℝ≥0∞) ^ ρ * (2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p μ ^ ρ) := by
      rw [hsplit, fwdDiff_iter_add, fwdDiff_iter_const_smul, fwdDiff_iter_const_smul]
      refine (eLpNorm_add_rpow_min_le _ _).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul,
        ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
        ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, hhalf.1, hhalf.2,
        Function.iterate_succ_apply]
      gcongr
    calc eLpNorm (Δ_[h]^[j + 1] g) p μ ^ ρ
        ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ j * eLpNorm (Δ_[2 • h]^[j] (Δ_[h] g)) p μ ^ ρ +
            2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p μ ^ ρ := by
          simpa only [Function.iterate_succ_apply] using ih (Δ_[h] g)
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ j * ((2⁻¹ : ℝ≥0∞) ^ ρ * eLpNorm (Δ_[2 • h]^[j + 1] g) p μ ^ ρ +
            (2⁻¹ : ℝ≥0∞) ^ ρ * (2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p μ ^ ρ)) +
            2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p μ ^ ρ := by
          gcongr
      _ = ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * eLpNorm (Δ_[2 • h]^[j + 1] g) p μ ^ ρ +
            (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * 2 ^ j + 2 ^ j) *
              eLpNorm (Δ_[h]^[j + 1 + 1] g) p μ ^ ρ := by
          ring
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * eLpNorm (Δ_[2 • h]^[j + 1] g) p μ ^ ρ +
            2 ^ (j + 1) * eLpNorm (Δ_[h]^[j + 1 + 1] g) p μ ^ ρ := by
          gcongr
          calc ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * 2 ^ j + 2 ^ j ≤ 1 * 2 ^ j + 2 ^ j := by
                gcongr
                exact pow_le_one₀ bot_le ha
            _ = 2 ^ (j + 1) := by ring

/-- The dyadic weights `2 ^ (-m k ρ)` as powers of `2 ^ (-m)`. -/
private theorem inv_two_rpow_pow_mul (ρ : ℝ) (m k : ℕ) :
    ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) = ((2 ^ m)⁻¹ ^ k) ^ ρ := by
  rw [ENNReal.inv_pow (a := 2) (n := m), ← pow_mul, ← ENNReal.rpow_mul_natCast,
    ← ENNReal.rpow_natCast_mul, mul_comm]

/-- For `0 < t < 1` there is a number `N` of dyadic steps with `2 ^ N t ≤ 1` whose weight
`2 ^ (-N k ρ)` is at most `(2 t) ^ (k ρ)`. -/
private theorem exists_two_pow_mul_le_one_and_pow_le {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ N : ℕ, 2 ^ N * t ≤ 1 ∧
      ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) ≤ (2 ^ k) ^ ρ * (ENNReal.ofReal t ^ k) ^ ρ := by
  -- choose `N` with `2 ^ N t ≤ 1 < 2 ^ (N + 1) t`
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near (one_le_inv₀ ht |>.2 ht1.le) one_lt_two
  refine ⟨N, by simpa [inv_mul_cancel₀ ht.ne'] using mul_le_mul_of_nonneg_right hN ht.le, ?_⟩
  have hNt' : 1 < 2 ^ (N + 1) * t := by
    simpa [inv_mul_cancel₀ ht.ne'] using mul_lt_mul_of_pos_right hN' ht
  rw [inv_two_rpow_pow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_pow]
  gcongr
  rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ by positivity) (fun h ↦ by simp at h)]
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ (N + 1) * t) := ENNReal.one_le_ofReal.2 hNt'.le
    _ = 2 ^ N * (2 * ENNReal.ofReal t) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, pow_succ]
      ring

/-- On a dyadic interval `(b, 2 b]`, `b > 0`, a monotone `ω ≥ 0` and `ρ ≥ 0` give
`(b ^ (-k) ω(b)) ^ ρ ≤ 2 · 2 ^ (k ρ) ∫_b^{2b} (u ^ (-k) ω(u)) ^ ρ du / u`. -/
private theorem rpow_le_lintegral_Ioc_two_mul {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (k : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {b : ℝ} (hb : 0 < b) :
    ((ENNReal.ofReal b)⁻¹ ^ k * ω b) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * ∫⁻ u in Set.Ioc b (2 * b),
        ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
  set B := ENNReal.ofReal b
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  have hBt : B ≠ ∞ := ENNReal.ofReal_ne_top
  have h2B : ENNReal.ofReal (2 * b) = 2 * B := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  -- the integrand is at least its value at the right end of the interval, with `ω` at the left
  have hlow : ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B ≤ ∫⁻ u in Set.Ioc b (2 * b),
      ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
    calc ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B
        = ∫⁻ _ in Set.Ioc b (2 * b), ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) := by
          rw [setLIntegral_const, Real.volume_Ioc, show 2 * b - b = b by ring]
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          have hu' : ENNReal.ofReal u ≤ 2 * B := h2B ▸ ENNReal.ofReal_le_ofReal hu.2
          gcongr
          · exact hω hu.1.le
  have hhalf : 2 * (2 * B)⁻¹ * B = 1 := by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.inv_mul_cancel hB0 hBt]
  have htwo : 2 ^ k * (2 * B)⁻¹ ^ k = B⁻¹ ^ k := by
    rw [← mul_pow, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  calc (B⁻¹ ^ k * ω b) ^ ρ
      = 2 * (2 * B)⁻¹ * B * ((2 ^ k) ^ ρ * ((2 * B)⁻¹ ^ k * ω b) ^ ρ) := by
        rw [hhalf, one_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_assoc, htwo]
    _ = 2 * (2 ^ k) ^ ρ * (((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ _ := by gcongr

/-- **Dyadic sums and integrals**: for a monotone `ω : ℝ → ℝ≥0∞`, `ρ ≥ 0` and `t > 0`,
`∑_{m < N} 2 ^ (-m k ρ) ω(2^m t) ^ ρ ≤ C t ^ (k ρ) ∫_t^{2^N t} (u ^ (-k) ω(u)) ^ ρ du / u` with
`C = 2 · 2 ^ (k ρ)`. -/
theorem _root_.Monotone.sum_rpow_le_lintegral_Ioc {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (k : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * (ENNReal.ofReal t ^ k) ^ ρ *
        ∫⁻ u in Set.Ioc t (2 ^ N * t), ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
  set T := ENNReal.ofReal t
  set I : ℕ → Set ℝ := fun m ↦ Set.Ioc (2 ^ m * t) (2 ^ (m + 1) * t)
  have hmono : Monotone fun m : ℕ ↦ (2 : ℝ) ^ m * t := fun _ _ h ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) ht.le
  have hdisj : Set.PairwiseDisjoint (↑(range N)) I := fun i _ j _ hij ↦ by
    simpa [I, Function.onFun, Order.succ_eq_add_one] using hmono.pairwise_disjoint_on_Ioc_succ hij
  have hsub : (⋃ m ∈ range N, I m) ⊆ Set.Ioc t (2 ^ N * t) := by
    refine Set.iUnion₂_subset fun m hm ↦ Set.Ioc_subset_Ioc ?_ ?_
    · simpa using hmono (Nat.zero_le m)
    · exact hmono (mem_range.1 hm)
  -- each term is bounded by the integral over its own dyadic interval
  have hterm (m : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in I m,
        ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
    have hb : (0 : ℝ) < 2 ^ m * t := by positivity
    have hofReal : ENNReal.ofReal (2 ^ m * t) = 2 ^ m * T := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have hweight : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) =
        (T ^ k) ^ ρ * ((ENNReal.ofReal (2 ^ m * t))⁻¹ ^ k) ^ ρ := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_pow, hofReal,
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr hT0), mul_left_comm,
        ENNReal.mul_inv_cancel hT0 ENNReal.ofReal_ne_top, mul_one, inv_two_rpow_pow_mul]
    have hI : I m = Set.Ioc (2 ^ m * t) (2 * (2 ^ m * t)) := by
      simp only [I, pow_succ]
      ring_nf
    calc ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ
        = (T ^ k) ^ ρ * ((ENNReal.ofReal (2 ^ m * t))⁻¹ ^ k * ω (2 ^ m * t)) ^ ρ := by
          rw [hweight, ENNReal.mul_rpow_of_nonneg _ _ hρ, mul_assoc]
      _ ≤ (T ^ k) ^ ρ * (2 * (2 ^ k) ^ ρ * ∫⁻ u in I m,
            ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u) := by
          rw [hI]
          gcongr
          exact rpow_le_lintegral_Ioc_two_mul hω k hρ hb
      _ = _ := by ring
  calc ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ
      ≤ ∑ m ∈ range N, 2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in I m,
          ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := sum_le_sum fun m _ ↦ hterm m
    _ = 2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in ⋃ m ∈ range N, I m,
          ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
        rw [← mul_sum, lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
    _ ≤ _ := by gcongr

end TauCeti

namespace MeasureTheory.Measure

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞}

variable (f : G → F)

/-- **Doubling the radius of the modulus**: for a translation-invariant measure and
`ρ = min 1 p`, `ω_k(f, t)_p ^ ρ ≤ 2 ^ (-k ρ) ω_k(f, 2 t)_p ^ ρ + 2 ^ k ω_{k+1}(f, t)_p ^ ρ`. -/
theorem modulusOfSmoothness_rpow_min_le_two_mul (k : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
      ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ k *
          μ.modulusOfSmoothness p k f (2 * t) ^ (min 1 p).toReal +
        2 ^ k * μ.modulusOfSmoothness p (k + 1) f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  refine (TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul f h k).trans ?_
  have h2 : ‖2 • h‖ ≤ 2 * t := by
    calc ‖2 • h‖ ≤ 2 * ‖h‖ := by simpa using norm_nsmul_le (n := 2) (a := h)
      _ ≤ 2 * t := by gcongr
  gcongr
  · exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness h2
  · exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh

/-- The doubling bound iterated `N` times and closed off by `ω_k(f, s)_p ^ ρ ≤ 2 ^ k ‖f‖_p ^ ρ`:
`ω_k(f, t)_p ^ ρ ≤ 2 ^ k (2 ^ (-N k ρ) ‖f‖_p ^ ρ + ∑_{j < N} 2 ^ (-j k ρ) ω_{k+1}(f, 2^j t)_p ^ ρ)`.
-/
private theorem modulusOfSmoothness_rpow_min_le_succ (k N : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
      2 ^ k * (((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (N * k) * eLpNorm f p μ ^ (min 1 p).toReal +
        ∑ j ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (j * k) *
          μ.modulusOfSmoothness p (k + 1) f (2 ^ j * t) ^ (min 1 p).toReal) := by
  set ρ := (min 1 p).toReal
  set a : ℝ≥0∞ := 2⁻¹ ^ ρ
  -- iterate the doubling bound
  have hiter : ∀ N : ℕ, μ.modulusOfSmoothness p k f t ^ ρ ≤
      a ^ (N * k) * μ.modulusOfSmoothness p k f (2 ^ N * t) ^ ρ +
        2 ^ k * ∑ j ∈ range N, a ^ (j * k) * μ.modulusOfSmoothness p (k + 1) f (2 ^ j * t) ^ ρ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      refine ih.trans ?_
      have hstep := modulusOfSmoothness_rpow_min_le_two_mul f k (2 ^ N * t) (μ := μ) (p := p)
      rw [← mul_assoc, ← pow_succ'] at hstep
      calc a ^ (N * k) * μ.modulusOfSmoothness p k f (2 ^ N * t) ^ ρ +
            2 ^ k * ∑ j ∈ range N, a ^ (j * k) * μ.modulusOfSmoothness p (k + 1) f (2 ^ j * t) ^ ρ
          ≤ a ^ (N * k) * (a ^ k * μ.modulusOfSmoothness p k f (2 ^ (N + 1) * t) ^ ρ +
              2 ^ k * μ.modulusOfSmoothness p (k + 1) f (2 ^ N * t) ^ ρ) +
            2 ^ k * ∑ j ∈ range N, a ^ (j * k) *
              μ.modulusOfSmoothness p (k + 1) f (2 ^ j * t) ^ ρ := by
            gcongr
        _ = _ := by
            rw [sum_range_succ]
            ring
  refine (hiter N).trans ?_
  rw [mul_add]
  refine add_le_add_left ?_ _
  calc a ^ (N * k) * μ.modulusOfSmoothness p k f (2 ^ N * t) ^ ρ
      ≤ a ^ (N * k) * (2 ^ k * eLpNorm f p μ ^ ρ) := by
        gcongr
        exact modulusOfSmoothness_rpow_min_le_two_pow_mul f k _
    _ = 2 ^ k * (a ^ (N * k) * eLpNorm f p μ ^ ρ) := by ring

/-- A reflected finite geometric sum is at most the full geometric series. -/
private theorem sum_range_succ_pow_sub_le (a : ℝ≥0∞) (m : ℕ) :
    ∑ j ∈ range (m + 1), a ^ (m - j) ≤ (1 - a)⁻¹ := by
  rw [← ENNReal.tsum_geometric]
  have hreflect := sum_range_reflect (fun j ↦ a ^ j) (m + 1)
  simp only [add_tsub_cancel_right] at hreflect
  rw [hreflect]
  exact sum_le_tsum _

/-- The weights of the norm terms in the induction behind Marchaud's inequality:
`∑_{j < N} a ^ (j k) a ^ ((N - j) (k + 1)) ≤ (1 - a)⁻¹ a ^ (N k)`. -/
private theorem sum_pow_mul_pow_sub_le (a : ℝ≥0∞) (k N : ℕ) :
    ∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1)) ≤ (1 - a)⁻¹ * a ^ (N * k) := by
  calc ∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1))
      = (∑ j ∈ range N, a ^ (N - j)) * a ^ (N * k) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hj).le
        rw [Nat.add_sub_cancel_left, ← pow_add, ← pow_add]
        ring
    _ ≤ (1 - a)⁻¹ * a ^ (N * k) := by
        gcongr
        exact (sum_le_sum_of_subset (range_subset_range.2 N.le_succ)).trans
          (sum_range_succ_pow_sub_le a N)

/-- The weights of the modulus terms in the induction behind Marchaud's inequality: regrouping a
double sum by `m = i + j`,
`∑_{j < N} a ^ (j k) ∑_{i < N - j} a ^ (i (k + 1)) w(i + j) ≤ (1 - a)⁻¹ ∑_{m < N} a ^ (m k) w(m)`.
-/
private theorem sum_pow_mul_sum_pow_mul_le (a : ℝ≥0∞) (k N : ℕ) (w : ℕ → ℝ≥0∞) :
    ∑ j ∈ range N, a ^ (j * k) * ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j) ≤
      (1 - a)⁻¹ * ∑ m ∈ range N, a ^ (m * k) * w m := by
  simp_rw [mul_sum]
  rw [← sum_range_diag_flip N fun j i ↦ a ^ (j * k) * (a ^ (i * (k + 1)) * w (i + j))]
  refine sum_le_sum fun m _ ↦ ?_
  calc ∑ j ∈ range (m + 1), a ^ (j * k) * (a ^ ((m - j) * (k + 1)) * w (m - j + j))
      = (∑ j ∈ range (m + 1), a ^ (m - j)) * (a ^ (m * k) * w m) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
        rw [Nat.add_sub_cancel_left, add_comm l j]
        ring
    _ ≤ (1 - a)⁻¹ * (a ^ (m * k) * w m) := by
        gcongr
        exact sum_range_succ_pow_sub_le a m

/-- The constant in the induction behind Marchaud's inequality:
`2 ^ k (1 + C g) ≤ 2 ^ r g C` for `k < r` and `C, g ≥ 1`. -/
private theorem two_pow_mul_one_add_mul_le {k r : ℕ} (hkr : k < r) {C g : ℝ≥0∞} (hC : 1 ≤ C)
    (hg : 1 ≤ g) : 2 ^ k * (1 + C * g) ≤ 2 ^ r * g * C := by
  calc 2 ^ k * (1 + C * g) ≤ 2 ^ k * (C * g + C * g) := by gcongr; exact one_le_mul hC hg
    _ = 2 ^ (k + 1) * g * C := by ring
    _ ≤ 2 ^ r * g * C := by gcongr; exacts [one_le_two, hkr]

/-- The induction behind Marchaud's inequality, on the gap `d + 1 = r - k` between the orders. -/
private theorem modulusOfSmoothness_rpow_min_le_sum_aux (r : ℕ) :
    ∀ d k : ℕ, k + d + 1 = r → ∀ (N : ℕ) (t : ℝ),
      μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
        (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (d + 1) *
          (((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (N * k) * eLpNorm f p μ ^ (min 1 p).toReal +
            ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (m * k) *
              μ.modulusOfSmoothness p r f (2 ^ m * t) ^ (min 1 p).toReal) := by
  set ρ := (min 1 p).toReal
  set a : ℝ≥0∞ := 2⁻¹ ^ ρ
  set g : ℝ≥0∞ := (1 - a)⁻¹
  have hg : 1 ≤ g := ENNReal.one_le_inv.2 tsub_le_self
  have hrg : 1 ≤ 2 ^ r * g := one_le_mul (one_le_pow₀ one_le_two) hg
  intro d
  induction d with
  | zero =>
    rintro k rfl N t
    refine (modulusOfSmoothness_rpow_min_le_succ f k N t).trans ?_
    gcongr ?_ * _
    calc (2 : ℝ≥0∞) ^ k ≤ 2 ^ (k + 0 + 1) := pow_le_pow_right₀ one_le_two (by omega)
      _ ≤ (2 ^ (k + 0 + 1) * g) ^ (0 + 1) := by
        rw [pow_one]
        exact le_mul_of_one_le_right bot_le hg
  | succ d ih =>
    rintro k hk N t
    set C' := (2 ^ r * g) ^ (d + 1)
    set F := eLpNorm f p μ ^ ρ
    set W : ℕ → ℝ≥0∞ := fun m ↦ μ.modulusOfSmoothness p r f (2 ^ m * t) ^ ρ
    set S := ∑ m ∈ range N, a ^ (m * k) * W m
    -- bound `ω_k` by `ω_{k+1}`, then each `ω_{k+1}` by `ω_r` through the induction hypothesis
    calc μ.modulusOfSmoothness p k f t ^ ρ
        ≤ 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) *
            μ.modulusOfSmoothness p (k + 1) f (2 ^ j * t) ^ ρ) :=
          modulusOfSmoothness_rpow_min_le_succ f k N t
      _ ≤ 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) *
            (C' * (a ^ ((N - j) * (k + 1)) * F +
              ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * W (i + j)))) := by
          gcongr with j
          simpa only [W, pow_add, mul_assoc] using ih (k + 1) (by omega) (N - j) (2 ^ j * t)
      _ = 2 ^ k * (a ^ (N * k) * F + C' * ((∑ j ∈ range N, a ^ (j * k) *
            a ^ ((N - j) * (k + 1))) * F + ∑ j ∈ range N, a ^ (j * k) *
              ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * W (i + j))) := by
          simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
          congr 2
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) := by
          gcongr
          exacts [sum_pow_mul_pow_sub_le a k N, sum_pow_mul_sum_pow_mul_le a k N W]
      _ ≤ 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) := by
          rw [show 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) =
            2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) + 2 ^ k * S by ring]
          exact le_self_add
      _ ≤ (2 ^ r * g) ^ (d + 1 + 1) * (a ^ (N * k) * F + S) := by
          rw [pow_succ' _ (d + 1)]
          gcongr ?_ * _
          exact two_pow_mul_one_add_mul_le (by omega) (one_le_pow₀ hrg) hg

/-- **Marchaud's inequality**, discrete form with a finite number of dyadic steps: for orders
`k < r`, a translation-invariant measure and `ρ = min 1 p`,
`ω_k(f, t)_p ^ ρ ≤ C (2 ^ (-N k ρ) ‖f‖_p ^ ρ + ∑_{m < N} 2 ^ (-m k ρ) ω_r(f, 2^m t)_p ^ ρ)` with
`C = (2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`, for every `N`. -/
theorem modulusOfSmoothness_rpow_min_le_sum {k r : ℕ} (hkr : k < r) (N : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
      (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
        (((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (N * k) * eLpNorm f p μ ^ (min 1 p).toReal +
          ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (m * k) *
            μ.modulusOfSmoothness p r f (2 ^ m * t) ^ (min 1 p).toReal) := by
  have h := modulusOfSmoothness_rpow_min_le_sum_aux (μ := μ) (p := p) f r (r - k - 1) k
    (by omega) N t
  rwa [show r - k - 1 + 1 = r - k by omega] at h

/-- **Marchaud's inequality**, discrete form: for orders `1 ≤ k ≤ r`, a translation-invariant
measure, `ρ = min 1 p` and `‖f‖_p < ∞`,
`ω_k(f, t)_p ^ ρ ≤ C ∑_{m ≥ 0} 2 ^ (-m k ρ) ω_r(f, 2^m t)_p ^ ρ` with
`C = (2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`. -/
theorem modulusOfSmoothness_rpow_min_le_tsum (hf : eLpNorm f p μ ≠ ∞) {k r : ℕ} (hk : k ≠ 0)
    (hkr : k ≤ r) (t : ℝ) :
    μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
      (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
        ∑' m : ℕ, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (m * k) *
          μ.modulusOfSmoothness p r f (2 ^ m * t) ^ (min 1 p).toReal := by
  rcases hkr.lt_or_eq with hkr | rfl
  swap
  · -- for `k = r` the bound is the first term of the series
    simpa using le_tsum (fun m : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (m * k) *
      μ.modulusOfSmoothness p k f (2 ^ m * t) ^ (min 1 p).toReal) 0
  rcases eq_or_ne p 0 with rfl | hp
  · have hrk : r - k ≠ 0 := by omega
    simp [hrk, ENNReal.top_pow]
  set ρ := (min 1 p).toReal
  set a : ℝ≥0∞ := 2⁻¹ ^ ρ
  set C := (2 ^ r * (1 - a)⁻¹) ^ (r - k)
  set T := ∑' m : ℕ, a ^ (m * k) * μ.modulusOfSmoothness p r f (2 ^ m * t) ^ ρ
  have ha : a < 1 := ENNReal.rpow_lt_one (by norm_num) (ENNReal.toReal_min_one_pos hp)
  have hC : C ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 (tsub_pos_of_lt ha).ne'))
  have hF : eLpNorm f p μ ^ ρ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hf
  -- let the number of dyadic steps tend to infinity
  have hpow : Tendsto (fun N : ℕ ↦ a ^ (N * k)) atTop (𝓝 0) := by
    simp_rw [pow_mul']
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (pow_lt_one₀ bot_le ha hk)
  have hlim : Tendsto (fun N : ℕ ↦ C * (a ^ (N * k) * eLpNorm f p μ ^ ρ + T)) atTop
      (𝓝 (C * T)) := by
    simpa using ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.mul_const hpow (Or.inr hF)).add_const T)
      (Or.inr hC)
  refine ge_of_tendsto' hlim fun N ↦ (modulusOfSmoothness_rpow_min_le_sum f hkr N t).trans ?_
  gcongr
  exact sum_le_tsum _

/-- **Marchaud's inequality**: for orders `1 ≤ k ≤ r`, a translation-invariant measure,
`ρ = min 1 p` and `‖f‖_p < ∞`,
`ω_k(f, t)_p ^ ρ ≤ C t ^ (k ρ) ∫_t^∞ (u ^ (-k) ω_r(f, u)_p) ^ ρ du / u` with
`C = 2 · 2 ^ (k ρ) (2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`. The model case is a finite-dimensional
real inner product space with Lebesgue measure. -/
theorem modulusOfSmoothness_rpow_min_le_lintegral_Ioi (hf : eLpNorm f p μ ≠ ∞) {k r : ℕ}
    (hk : k ≠ 0) (hkr : k ≤ r) (t : ℝ) :
    μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
      2 * (2 ^ k) ^ (min 1 p).toReal *
        (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
          (ENNReal.ofReal t ^ k) ^ (min 1 p).toReal *
            ∫⁻ u in Set.Ioi t, ((ENNReal.ofReal u)⁻¹ ^ k *
              μ.modulusOfSmoothness p r f u) ^ (min 1 p).toReal / ENNReal.ofReal u := by
  rcases le_or_gt t 0 with ht | ht
  · rw [modulusOfSmoothness_of_nonpos hk ht]
    rcases eq_or_ne p 0 with rfl | hp
    · -- for `p = 0` both exponents vanish
      have hint : 1 ≤ ∫⁻ u in Set.Ioi t, (ENNReal.ofReal u)⁻¹ := by
        calc (1 : ℝ≥0∞) = ∫⁻ _ in Set.Ioc (0 : ℝ) 1, 1 := by simp
          _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1, (ENNReal.ofReal u)⁻¹ :=
            setLIntegral_mono' measurableSet_Ioc fun u hu ↦
              ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hu.2)
          _ ≤ _ := lintegral_mono_set fun u hu ↦ ht.trans_lt hu.1
      have hC : 1 ≤ (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 (0 : ℝ≥0∞)).toReal)⁻¹) ^ (r - k) :=
        one_le_pow₀ (by simp)
      simp only [_root_.min_zero, ENNReal.toReal_zero, ENNReal.rpow_zero, mul_one, one_div] at hC ⊢
      calc (1 : ℝ≥0∞) = 1 * 1 * 1 := by simp
        _ ≤ 2 * (2 ^ r * (1 - 1)⁻¹) ^ (r - k) * ∫⁻ u in Set.Ioi t, (ENNReal.ofReal u)⁻¹ := by
          gcongr
          exact one_le_two
    · rw [ENNReal.zero_rpow_of_pos (ENNReal.toReal_min_one_pos hp)]
      exact bot_le
  set ρ := (min 1 p).toReal
  set C := (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k)
  calc μ.modulusOfSmoothness p k f t ^ ρ
      ≤ C * ∑' m : ℕ, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) *
          μ.modulusOfSmoothness p r f (2 ^ m * t) ^ ρ :=
        modulusOfSmoothness_rpow_min_le_tsum f hf hk hkr t
    _ ≤ C * (2 * (2 ^ k) ^ ρ * (ENNReal.ofReal t ^ k) ^ ρ *
          ∫⁻ u in Set.Ioi t, ((ENNReal.ofReal u)⁻¹ ^ k *
            μ.modulusOfSmoothness p r f u) ^ ρ / ENNReal.ofReal u) := by
        gcongr
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N ↦ ((modulusOfSmoothness_mono (μ := μ) (p := p) (r := r) (f := f)
          ).sum_rpow_le_lintegral_Ioc k ENNReal.toReal_nonneg ht N).trans ?_
        gcongr
        exact Set.Ioc_subset_Ioi_self
    _ = _ := by ring

/-- **Marchaud's inequality with the norm term**: for orders `k < r`, a translation-invariant
measure and `ρ = min 1 p`,
`ω_k(f, t)_p ^ ρ ≤ C t ^ (k ρ) (‖f‖_p ^ ρ + ∫_t^1 (u ^ (-k) ω_r(f, u)_p) ^ ρ du / u)` with
`C = 2 · 2 ^ (k ρ) (2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`. The model case is the torus, where steps
have norm at most `1 / 2` and the modulus is constant for `t ≥ 1 / 2`. -/
theorem modulusOfSmoothness_rpow_min_le_lintegral_Ioc {k r : ℕ} (hkr : k < r) (t : ℝ) :
    μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
      2 * (2 ^ k) ^ (min 1 p).toReal *
        (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
          (ENNReal.ofReal t ^ k) ^ (min 1 p).toReal *
            (eLpNorm f p μ ^ (min 1 p).toReal + ∫⁻ u in Set.Ioc t 1, ((ENNReal.ofReal u)⁻¹ ^ k *
              μ.modulusOfSmoothness p r f u) ^ (min 1 p).toReal / ENNReal.ofReal u) := by
  set ρ := (min 1 p).toReal
  set C := (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k)
  set X := (ENNReal.ofReal t ^ k) ^ ρ
  set F := eLpNorm f p μ ^ ρ
  set J := ∫⁻ u in Set.Ioc t 1, ((ENNReal.ofReal u)⁻¹ ^ k *
    μ.modulusOfSmoothness p r f u) ^ ρ / ENNReal.ofReal u
  have hρ : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hone {x : ℝ≥0∞} (hx : 1 ≤ x) : 1 ≤ x ^ ρ := by
    simpa using ENNReal.rpow_le_rpow hx hρ
  have h2k : 1 ≤ (2 ^ k : ℝ≥0∞) ^ ρ := hone (one_le_pow₀ one_le_two)
  by_cases hX : 1 ≤ X
  · -- no dyadic step is needed
    calc μ.modulusOfSmoothness p k f t ^ ρ ≤ C * F := by
          simpa using modulusOfSmoothness_rpow_min_le_sum f hkr 0 t (μ := μ) (p := p)
      _ = 1 * C * 1 * F := by ring
      _ ≤ 2 * (2 ^ k) ^ ρ * C * X * (F + J) := by
          gcongr
          · exact one_le_mul one_le_two h2k
          · exact le_self_add
  -- otherwise `ρ > 0`, `k ≠ 0` and `t < 1`
  rw [not_le] at hX
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [X, h] at hX
  have hk : k ≠ 0 := fun h ↦ by simp [X, h] at hX
  have ht1 : t < 1 := by
    by_contra! h
    exact hX.not_ge (hone (one_le_pow₀ (ENNReal.one_le_ofReal.2 h)))
  rcases le_or_gt t 0 with ht | ht
  · rw [modulusOfSmoothness_of_nonpos hk ht, ENNReal.zero_rpow_of_pos (hρ.lt_of_ne' hρ0)]
    exact bot_le
  obtain ⟨N, hNt, hweight⟩ := TauCeti.exists_two_pow_mul_le_one_and_pow_le ht ht1 k hρ
  have hsum := (modulusOfSmoothness_mono (μ := μ) (p := p) (r := r) (f := f)
    ).sum_rpow_le_lintegral_Ioc k hρ ht N
  calc μ.modulusOfSmoothness p k f t ^ ρ
      ≤ C * (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) * F + ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) *
          μ.modulusOfSmoothness p r f (2 ^ m * t) ^ ρ) :=
        modulusOfSmoothness_rpow_min_le_sum f hkr N t
    _ ≤ C * ((2 ^ k) ^ ρ * X * F + 2 * (2 ^ k) ^ ρ * X * J) := by
        gcongr
        refine hsum.trans ?_
        gcongr
        exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hNt)
    _ ≤ C * (2 * (2 ^ k) ^ ρ * X * F + 2 * (2 ^ k) ^ ρ * X * J) := by
        gcongr
        exact le_mul_of_one_le_left bot_le one_le_two
    _ = _ := by ring

end MeasureTheory.Measure

