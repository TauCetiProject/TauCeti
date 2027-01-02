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
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Module
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SumIntegralComparisons.Dyadic
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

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
integral (each `ω_r(f, ·)_p` is monotone, so `Monotone.sum_rpow_le_lintegral_Ioc` applies) gives
the integral form. Keeping `N` finite with
`2 ^ N t ≤ 1` gives instead the form with an integral over `[t, 1]` and an added term
`C t ^ (k ρ) ‖f‖_p ^ ρ`, which is the natural one on the torus, where steps have norm at most
`1 / 2`. For `1 ≤ p` all bounds hold with `ρ = 1`; for `p < 1` they are stated for `ρ`-th powers,
the form in which the `ρ`-triangle inequality of `Lᵖ` lets them be summed.

## Main declarations

* `TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul_add` and
  `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_two_mul_add`: the doubling bound, for one
  difference and for the modulus.
* `TauCeti.le_mul_add_sum_of_le_mul_add_sum_succ`: the induction on `r - k` behind the discrete
  form, for any family of quantities indexed by an order and a radius, which bounds each order by
  the next one; it serves the modulus on an interval as well.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_sum`: the discrete form with `N` steps,
  for `k < r`.
* `MeasureTheory.Measure.two_pow_mul_modulusOfSmoothness_rpow_min_le_sum`: the same at the dyadic
  radius `2 ^ (-n)` with `n` steps, weighted by `2 ^ (n k)`, which bounds the terms of dyadic
  Besov-type quasi-norms of order `k` by those of order `r`.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_tsum`: the discrete form with all steps,
  for `‖f‖_p < ∞` and `k ≥ 1`.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_lintegral_Ioi`: **Marchaud's inequality**.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_lintegral_Ioc`: Marchaud's inequality
  with the integral over `[t, 1]` and the norm term, for every `f` and `k < r`.
* `MeasureTheory.Measure.ofReal_pow_mul_modulusOfSmoothness_le_of_forall_exists_nsmul_eq`: for
  `1 ≤ p` and `k < r`, the weighted modulus `t^(r - k) ω_k(f, t)_p` is bounded by
  `ω_r(f, t)_p + t^r ‖f‖_p` up to a constant, on a normed group in which every `h` is `n` times an
  element of norm at most `‖h‖ / n`; `MeasureTheory.Measure.ofReal_pow_mul_modulusOfSmoothness_le`
  is the case of a real normed space.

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
theorem eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul_add (g : G → F) (h : G) (j : ℕ) :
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
          (ENNReal.sum_range_pow_sub_le_inv_one_sub a N)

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
        exact ENNReal.sum_range_pow_sub_le_inv_one_sub a m

/-- The two weight bounds combined: with `g = (1 - a)⁻¹`,
`∑_{j < N} a ^ (j k) C (a ^ ((N - j) (k + 1)) F + ∑_{i < N - j} a ^ (i (k + 1)) w(i + j)) ≤
C (g a ^ (N k) F + g ∑_{m < N} a ^ (m k) w(m))`. -/
private theorem sum_pow_mul_mul_add_sum_le (a C F : ℝ≥0∞) (k N : ℕ) (w : ℕ → ℝ≥0∞) :
    ∑ j ∈ range N, a ^ (j * k) * (C * (a ^ ((N - j) * (k + 1)) * F +
        ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j))) ≤
      C * ((1 - a)⁻¹ * a ^ (N * k) * F + (1 - a)⁻¹ * ∑ m ∈ range N, a ^ (m * k) * w m) := by
  calc ∑ j ∈ range N, a ^ (j * k) * (C * (a ^ ((N - j) * (k + 1)) * F +
        ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j)))
      = C * ((∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1))) * F +
          ∑ j ∈ range N, a ^ (j * k) * ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j)) := by
        simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
        gcongr
        exacts [sum_pow_mul_pow_sub_le a k N, sum_pow_mul_sum_pow_mul_le a k N w]

/-- The constant in the induction behind Marchaud's inequality:
`B 2 ^ k (1 + C g) ≤ B 2 ^ r g C` for `k < r` and `C, g ≥ 1`. -/
private theorem mul_two_pow_mul_one_add_mul_le {k r : ℕ} (hkr : k < r) (B : ℝ≥0∞) {C g : ℝ≥0∞}
    (hC : 1 ≤ C) (hg : 1 ≤ g) : B * 2 ^ k * (1 + C * g) ≤ B * 2 ^ r * g * C := by
  calc B * 2 ^ k * (1 + C * g) ≤ B * 2 ^ k * (C * g + C * g) := by
        gcongr; exact one_le_mul hC hg
    _ = B * 2 ^ (k + 1) * g * C := by ring
    _ ≤ B * 2 ^ r * g * C := by gcongr; exacts [one_le_two, hkr]

/-- **The induction behind Marchaud's inequality**, for an abstract family `ω k t` of nonnegative
quantities indexed by an order `k` and a radius `t`, such as the `ρ`-th powers of the moduli of
smoothness of a fixed function. Suppose that for every order `k < r` each `ω k t` is bounded by
the quantities of order `k + 1` at the dyadic radii `2 ^ j t`, `j < N`, and a remainder `F`:
`ω k t ≤ B 2 ^ k (a ^ (N k) F + ∑_{j < N} a ^ (j k) ω (k + 1) (2 ^ j t))`, whenever
`2 ^ N t ≤ T`. Then for every `k < r`, with `g = (1 - a)⁻¹`,

`ω k t ≤ (B 2 ^ r g) ^ (r - k) (a ^ (N k) F + ∑_{m < N} a ^ (m k) ω r (2 ^ m t))`

whenever `2 ^ N t ≤ T`. The bound `T` on the largest radius lets the hypothesis hold only on a
bounded range of radii, as for the modulus of smoothness on an interval. -/
theorem le_mul_add_sum_of_le_mul_add_sum_succ {ω : ℕ → ℝ → ℝ≥0∞} {a B F : ℝ≥0∞} {r : ℕ}
    {T : ℝ} (hB : 1 ≤ B)
    (hsucc : ∀ k < r, ∀ (N : ℕ) (t : ℝ), 2 ^ N * t ≤ T →
      ω k t ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) * ω (k + 1) (2 ^ j * t)))
    {k : ℕ} (hkr : k < r) (N : ℕ) {t : ℝ} (hNt : 2 ^ N * t ≤ T) :
    ω k t ≤ (B * 2 ^ r * (1 - a)⁻¹) ^ (r - k) *
      (a ^ (N * k) * F + ∑ m ∈ range N, a ^ (m * k) * ω r (2 ^ m * t)) := by
  set g : ℝ≥0∞ := (1 - a)⁻¹
  have hg : 1 ≤ g := ENNReal.one_le_inv.2 tsub_le_self
  have hrg : 1 ≤ B * 2 ^ r * g := one_le_mul (one_le_mul hB (one_le_pow₀ one_le_two)) hg
  -- induction on the gap `d + 1 = r - k` between the orders
  suffices h : ∀ d k : ℕ, k + d + 1 = r → ∀ (N : ℕ) (t : ℝ), 2 ^ N * t ≤ T →
      ω k t ≤ (B * 2 ^ r * g) ^ (d + 1) *
        (a ^ (N * k) * F + ∑ m ∈ range N, a ^ (m * k) * ω r (2 ^ m * t)) by
    have h' := h (r - k - 1) k (by omega) N t hNt
    rwa [show r - k - 1 + 1 = r - k by omega] at h'
  intro d
  induction d with
  | zero =>
    rintro k rfl N t hNt
    refine (hsucc k (by omega) N t hNt).trans ?_
    gcongr ?_ * _
    calc B * 2 ^ k ≤ B * 2 ^ (k + 0 + 1) := by gcongr; exacts [one_le_two, by omega]
      _ ≤ (B * 2 ^ (k + 0 + 1) * g) ^ (0 + 1) := by
        rw [pow_one]
        exact le_mul_of_one_le_right bot_le hg
  | succ d ih =>
    rintro k hk N t hNt
    set C' := (B * 2 ^ r * g) ^ (d + 1)
    set W : ℕ → ℝ≥0∞ := fun m ↦ ω r (2 ^ m * t)
    set S := ∑ m ∈ range N, a ^ (m * k) * W m
    -- bound `ω k` by `ω (k + 1)`, then each `ω (k + 1)` by `ω r` through the induction hypothesis
    calc ω k t
        ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) * ω (k + 1) (2 ^ j * t)) :=
          hsucc k (by omega) N t hNt
      _ ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) *
            (C' * (a ^ ((N - j) * (k + 1)) * F +
              ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * W (i + j)))) := by
          gcongr with j hj
          have hj' : 2 ^ (N - j) * (2 ^ j * t) ≤ T := by
            rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_range.1 hj).le]
          simpa only [W, pow_add, mul_assoc] using ih (k + 1) (by omega) (N - j) (2 ^ j * t) hj'
      _ ≤ B * 2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) := by
          gcongr
          exact sum_pow_mul_mul_add_sum_le a C' F k N W
      _ ≤ B * 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) := by
          rw [show B * 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) =
            B * 2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) +
              B * 2 ^ k * S by ring]
          exact le_self_add
      _ ≤ (B * 2 ^ r * g) ^ (d + 1 + 1) * (a ^ (N * k) * F + S) := by
          rw [pow_succ' _ (d + 1)]
          gcongr ?_ * _
          exact mul_two_pow_mul_one_add_mul_le (by omega) B (one_le_pow₀ hrg) hg

end TauCeti

namespace MeasureTheory.Measure

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞}

variable (f : G → F)

/-- **Doubling the radius of the modulus**: for a translation-invariant measure and
`ρ = min 1 p`, `ω_k(f, t)_p ^ ρ ≤ 2 ^ (-k ρ) ω_k(f, 2 t)_p ^ ρ + 2 ^ k ω_{k+1}(f, t)_p ^ ρ`. -/
theorem modulusOfSmoothness_rpow_min_le_two_mul_add (k : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal ≤
      ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ k *
          μ.modulusOfSmoothness p k f (2 * t) ^ (min 1 p).toReal +
        2 ^ k * μ.modulusOfSmoothness p (k + 1) f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  refine (TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul_add f h k).trans ?_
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
      have hstep := modulusOfSmoothness_rpow_min_le_two_mul_add f k (2 ^ N * t) (μ := μ) (p := p)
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
  simpa only [one_mul] using TauCeti.le_mul_add_sum_of_le_mul_add_sum_succ
    (ω := fun k t ↦ μ.modulusOfSmoothness p k f t ^ (min 1 p).toReal) (T := 2 ^ N * t) le_rfl
    (fun k _ N t _ ↦ by simpa only [one_mul] using modulusOfSmoothness_rpow_min_le_succ f k N t)
    hkr N le_rfl

/-- **Marchaud's inequality at a dyadic radius**, discrete form with weights: for orders `k < r`,
a translation-invariant measure, `ρ = min 1 p` and every `n`,
`(2 ^ (n k) ω_k(f, 2 ^ (-n))_p) ^ ρ ≤ C (‖f‖_p ^ ρ + ∑_{1 ≤ j ≤ n} a_j ^ ρ)`, where
`a_j = 2 ^ (j k) ω_r(f, 2 ^ (-j))_p`, with `C = (2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`. This is
`MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_sum` with `N = n` steps from the radius
`2 ^ (-n)`. -/
theorem two_pow_mul_modulusOfSmoothness_rpow_min_le_sum {k r : ℕ} (hkr : k < r) (n : ℕ) :
    ((2 : ℝ≥0∞) ^ (n * k) * μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹)) ^ (min 1 p).toReal ≤
      (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
        (eLpNorm f p μ ^ (min 1 p).toReal + ∑ j ∈ range n, ((2 : ℝ≥0∞) ^ ((j + 1) * k) *
          μ.modulusOfSmoothness p r f ((2 ^ (j + 1))⁻¹)) ^ (min 1 p).toReal) := by
  set ρ := (min 1 p).toReal
  have hρ : 0 ≤ ρ := ENNReal.toReal_nonneg
  set W : ℝ≥0∞ := 2 ^ ρ
  set C := (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k)
  set b : ℕ → ℝ≥0∞ := fun j ↦ (2 : ℝ≥0∞) ^ (j * k) * μ.modulusOfSmoothness p r f ((2 ^ j)⁻¹)
  have hW₀ : W ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have hW : W ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hρ ENNReal.ofNat_ne_top
  -- the dyadic weights are powers of `W`
  have hpow (m : ℕ) : ((2 : ℝ≥0∞) ^ m) ^ ρ = W ^ m := ENNReal.pow_rpow_comm 2 m ρ
  have hinv (m : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ m = (W ^ m)⁻¹ := by
    rw [ENNReal.inv_rpow, ENNReal.inv_pow]
  -- the weight `W ^ (n k)` cancels `W ^ (-m k)` down to `W ^ ((n - m) k)`
  have hweight {m : ℕ} (hm : m ≤ n) : W ^ (n * k) * (W ^ (m * k))⁻¹ = W ^ ((n - m) * k) := by
    rw [← pow_mul_pow_sub W (Nat.mul_le_mul_right k hm), ← Nat.sub_mul, mul_right_comm,
      ENNReal.mul_inv_cancel (pow_ne_zero _ hW₀) (ENNReal.pow_ne_top hW), one_mul]
  -- the radius `2 ^ m 2 ^ (-n)` is `2 ^ (-(n - m))`
  have hradius {m : ℕ} (hm : m ≤ n) : (2 : ℝ) ^ m * (2 ^ n)⁻¹ = (2 ^ (n - m))⁻¹ := by
    rw [mul_comm, ← inv_pow_sub₀ two_ne_zero hm, inv_pow]
  -- so the `m`-th summand of Marchaud's inequality, times `W ^ (n k)`, is `b (n - m) ^ ρ`
  have hterm {m : ℕ} (hm : m ≤ n) : W ^ (n * k) * (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) *
      μ.modulusOfSmoothness p r f (2 ^ m * (2 ^ n)⁻¹) ^ ρ) = b (n - m) ^ ρ := by
    rw [hinv, ← mul_assoc, hweight hm, hradius hm, ENNReal.mul_rpow_of_nonneg _ _ hρ, hpow]
  -- the norm term loses its weight
  have hhead : W ^ (n * k) * (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (n * k) * eLpNorm f p μ ^ ρ) =
      eLpNorm f p μ ^ ρ := by
    rw [hinv, ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hW₀) (ENNReal.pow_ne_top hW),
      one_mul]
  -- the reflection `m ↦ n - 1 - m` of `range n` turns `n - m` into `j + 1`
  have hreflect : ∑ m ∈ range n, b (n - m) ^ ρ = ∑ j ∈ range n, b (j + 1) ^ ρ := by
    rw [← sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hindex : n - (n - 1 - j) = j + 1 := by
      have := mem_range.1 hj
      omega
    rw [hindex]
  have hmarchaud := modulusOfSmoothness_rpow_min_le_sum (μ := μ) (p := p) f hkr n ((2 ^ n)⁻¹)
  calc ((2 : ℝ≥0∞) ^ (n * k) * μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹)) ^ ρ
      = W ^ (n * k) * μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹) ^ ρ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hρ, hpow]
    _ ≤ W ^ (n * k) * (C * (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (n * k) * eLpNorm f p μ ^ ρ +
          ∑ m ∈ range n, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) *
            μ.modulusOfSmoothness p r f (2 ^ m * (2 ^ n)⁻¹) ^ ρ)) := by
        gcongr
    _ = C * (eLpNorm f p μ ^ ρ + ∑ j ∈ range n, b (j + 1) ^ ρ) := by
        rw [mul_left_comm, mul_add, mul_sum, hhead,
          Finset.sum_congr rfl fun m hm ↦ hterm (mem_range.1 hm).le, hreflect]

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
  obtain ⟨N, hNt, hweight⟩ := TauCeti.exists_two_pow_mul_le_one_and_pow_le ht ht1.le k hρ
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

private theorem sum_two_inv_pow_sub_le_one (N : ℕ) :
    ∑ m ∈ range N, (2⁻¹ : ℝ≥0∞) ^ (N - m) ≤ 1 := by
  rw [← sum_range_reflect]
  calc ∑ j ∈ range N, (2⁻¹ : ℝ≥0∞) ^ (N - (N - 1 - j))
      = ∑ j ∈ range N, (2⁻¹ : ℝ≥0∞) ^ (j + 1) := Finset.sum_congr rfl fun j hj ↦ by
        rw [show N - (N - 1 - j) = j + 1 by have := mem_range.1 hj; omega]
    _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) := sum_le_tsum _
    _ = 1 := by
        rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

omit [NormedSpace ℝ F] in
/-- The dilation bound turns the terms of the discrete Marchaud sum into those of a geometric sum
dominated by its last term. -/
private theorem pow_mul_modulusOfSmoothness_two_pow_mul_le (hp : 1 ≤ p)
    {N m : ℕ} (hm : m < N) (k d : ℕ) {t : ℝ} (hNt : 2 ^ N * ENNReal.ofReal t ≤ 1)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ h : G, ∃ h' : G, n • h' = h ∧ ‖h'‖ ≤ ‖h‖ / n) :
    ENNReal.ofReal t ^ (d + 1) * ((2⁻¹ : ℝ≥0∞) ^ (m * k) *
        μ.modulusOfSmoothness p (k + d + 1) f (2 ^ m * t)) ≤
      2⁻¹ ^ (N - m) * μ.modulusOfSmoothness p (k + d + 1) f t := by
  set τ := ENNReal.ofReal t
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hdil : μ.modulusOfSmoothness p (k + d + 1) f (2 ^ m * t) ≤
      (2 ^ m) ^ (k + d + 1) * μ.modulusOfSmoothness p (k + d + 1) f t := by
    simpa [min_eq_left hp] using
      modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq (μ := μ) (p := p) f
        (k + d + 1) (pow_ne_zero m two_ne_zero) t (hdiv _ (pow_ne_zero m two_ne_zero))
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hm
  have hsmall : 2 ^ m * τ ≤ 2⁻¹ ^ (l + 1) := by
    calc 2 ^ m * τ = (2⁻¹ * 2) ^ (l + 1) * (2 ^ m * τ) := by rw [h2, one_pow, one_mul]
      _ = 2⁻¹ ^ (l + 1) * (2 ^ (m + l + 1) * τ) := by ring
      _ ≤ 2⁻¹ ^ (l + 1) := mul_le_of_le_one_right' hNt
  have hsmall₁ : 2 ^ m * τ ≤ 1 := hsmall.trans (pow_le_one (ENNReal.inv_le_one.2 one_le_two) _)
  rw [show m + l + 1 - m = l + 1 by omega]
  calc τ ^ (d + 1) * (2⁻¹ ^ (m * k) * μ.modulusOfSmoothness p (k + d + 1) f (2 ^ m * t))
      ≤ τ ^ (d + 1) * (2⁻¹ ^ (m * k) *
          ((2 ^ m) ^ (k + d + 1) * μ.modulusOfSmoothness p (k + d + 1) f t)) := by gcongr
    _ = (2⁻¹ * 2) ^ (m * k) * (2 ^ m * τ) ^ d * (2 ^ m * τ) *
          μ.modulusOfSmoothness p (k + d + 1) f t := by ring
    _ ≤ 1 * 1 * 2⁻¹ ^ (l + 1) * μ.modulusOfSmoothness p (k + d + 1) f t := by
        gcongr
        · exact (by rw [h2, one_pow] : ((2⁻¹ : ℝ≥0∞) * 2) ^ (m * k) = 1).le
        · exact pow_le_one hsmall₁ d
    _ = _ := by rw [one_mul, one_mul]

/-- The case `0 < t ≤ 1` of
`MeasureTheory.Measure.ofReal_pow_mul_modulusOfSmoothness_le_of_forall_exists_nsmul_eq`, from
Marchaud's inequality and the dilation bound. -/
private theorem ofReal_pow_mul_modulusOfSmoothness_le_of_le_one (hp : 1 ≤ p)
    {k r : ℕ} (hkr : k < r) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ h : G, ∃ h' : G, n • h' = h ∧ ‖h'‖ ≤ ‖h‖ / n) :
    ENNReal.ofReal t ^ (r - k) * μ.modulusOfSmoothness p k f t ≤
      (2 ^ (r + 1)) ^ (r - k) * (μ.modulusOfSmoothness p r f t +
        2 ^ k * (ENNReal.ofReal t ^ r * eLpNorm f p μ)) := by
  have hρ : (min 1 p).toReal = 1 := by rw [min_eq_left hp, ENNReal.toReal_one]
  obtain ⟨N, hNt, hweight⟩ :=
    TauCeti.exists_two_pow_mul_le_one_and_pow_le ht ht₁ k zero_le_one
  simp only [ENNReal.rpow_one] at hweight
  replace hNt : 2 ^ N * ENNReal.ofReal t ≤ 1 := by
    rwa [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
  have h := modulusOfSmoothness_rpow_min_le_sum (μ := μ) (p := p) f hkr N t
  simp only [hρ, ENNReal.rpow_one, ENNReal.one_sub_inv_two, inv_inv, ← pow_succ] at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkr
  rw [show k + d + 1 - k = d + 1 by omega] at h ⊢
  set τ := ENNReal.ofReal t
  calc τ ^ (d + 1) * μ.modulusOfSmoothness p k f t
      ≤ τ ^ (d + 1) * ((2 ^ (k + d + 1 + 1)) ^ (d + 1) * (2⁻¹ ^ (N * k) * eLpNorm f p μ +
          ∑ m ∈ range N, 2⁻¹ ^ (m * k) *
            μ.modulusOfSmoothness p (k + d + 1) f (2 ^ m * t))) := by gcongr
    _ = (2 ^ (k + d + 1 + 1)) ^ (d + 1) * (∑ m ∈ range N, τ ^ (d + 1) * (2⁻¹ ^ (m * k) *
          μ.modulusOfSmoothness p (k + d + 1) f (2 ^ m * t)) +
            τ ^ (d + 1) * (2⁻¹ ^ (N * k) * eLpNorm f p μ)) := by
        rw [← mul_sum]
        ring
    _ ≤ (2 ^ (k + d + 1 + 1)) ^ (d + 1) * (∑ m ∈ range N, 2⁻¹ ^ (N - m) *
          μ.modulusOfSmoothness p (k + d + 1) f t +
            τ ^ (d + 1) * (2 ^ k * τ ^ k * eLpNorm f p μ)) := by
        refine mul_le_mul_right (add_le_add (sum_le_sum fun m hm ↦
          pow_mul_modulusOfSmoothness_two_pow_mul_le f hp (mem_range.1 hm) k d hNt hdiv) ?_) _
        gcongr
    _ ≤ _ := by
        rw [← sum_mul, show τ ^ (d + 1) * (2 ^ k * τ ^ k * eLpNorm f p μ) =
          2 ^ k * (τ ^ (k + d + 1) * eLpNorm f p μ) by ring]
        gcongr
        exact mul_le_of_le_one_left' (sum_two_inv_pow_sub_le_one N)

/-- **Weighted lower-order moduli.** For `1 ≤ p ≤ ∞`, orders `k < r` and every `t`,

`t ^ (r - k) ω_k(f, t)_p ≤ C (ω_r(f, t)_p + 2 ^ k t ^ r ‖f‖_p)`, `C = 2 ^ ((r + 1) (r - k))`,

provided every `h` is `n` times an element of norm at most `‖h‖ / n`, for each `n ≠ 0`, as on a
real normed space or the torus: the lower-order moduli, weighted by their scaling, are controlled by
the modulus of order `r` at the same scale and the size of `f`. For `0 < t ≤ 1` this is Marchaud's
inequality combined with the dilation bound `ω_r(f, 2 ^ m t)_p ≤ 2 ^ (m r) ω_r(f, t)_p`. For `1 ≤ t`
it follows from `ω_k(f, t)_p ≤ 2 ^ k ‖f‖_p`, and for `t ≤ 0` the left side vanishes. -/
theorem ofReal_pow_mul_modulusOfSmoothness_le_of_forall_exists_nsmul_eq (hp : 1 ≤ p) {k r : ℕ}
    (hkr : k < r) (t : ℝ) (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ h : G, ∃ h' : G, n • h' = h ∧ ‖h'‖ ≤ ‖h‖ / n) :
    ENNReal.ofReal t ^ (r - k) * μ.modulusOfSmoothness p k f t ≤
      (2 ^ (r + 1)) ^ (r - k) * (μ.modulusOfSmoothness p r f t +
        2 ^ k * (ENNReal.ofReal t ^ r * eLpNorm f p μ)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ENNReal.ofReal_of_nonpos ht, zero_pow (Nat.sub_ne_zero_of_lt hkr), zero_mul]
    exact bot_le
  rcases le_total t 1 with ht₁ | ht₁
  · exact ofReal_pow_mul_modulusOfSmoothness_le_of_le_one f hp hkr ht ht₁ hdiv
  calc ENNReal.ofReal t ^ (r - k) * μ.modulusOfSmoothness p k f t
      ≤ ENNReal.ofReal t ^ r * (2 ^ k * eLpNorm f p μ) := by
        gcongr
        · exact ENNReal.one_le_ofReal.2 ht₁
        · exact Nat.sub_le r k
        · simpa [min_eq_left hp] using
            modulusOfSmoothness_le_two_pow_rpow_inv_mul (μ := μ) (p := p) f k t
    _ = 2 ^ k * (ENNReal.ofReal t ^ r * eLpNorm f p μ) := mul_left_comm _ _ _
    _ ≤ _ := le_mul_of_one_le_of_le (one_le_pow₀ (one_le_pow₀ one_le_two)) le_add_self

/-- **Weighted lower-order moduli on a real normed space.** For `1 ≤ p ≤ ∞`, orders `k < r` and
every `t`, `t ^ (r - k) ω_k(f, t)_p ≤ C (ω_r(f, t)_p + 2 ^ k t ^ r ‖f‖_p)` with
`C = 2 ^ ((r + 1) (r - k))`. -/
theorem ofReal_pow_mul_modulusOfSmoothness_le [NormedSpace ℝ G] (hp : 1 ≤ p) {k r : ℕ}
    (hkr : k < r) (t : ℝ) :
    ENNReal.ofReal t ^ (r - k) * μ.modulusOfSmoothness p k f t ≤
      (2 ^ (r + 1)) ^ (r - k) * (μ.modulusOfSmoothness p r f t +
        2 ^ k * (ENNReal.ofReal t ^ r * eLpNorm f p μ)) :=
  ofReal_pow_mul_modulusOfSmoothness_le_of_forall_exists_nsmul_eq f hp hkr t fun _ hn h ↦
    (TauCeti.exists_nsmul_eq_and_norm_eq_div h hn).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

end MeasureTheory.Measure
