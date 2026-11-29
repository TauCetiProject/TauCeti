/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Real
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.Basic
import TauCeti.Analysis.Complex.NegNatTopology
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.Analytic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.Bounds
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.SturmLiouville
import TauCeti.Analysis.SpecialFunctions.Integrals.EulerKernel
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Data.Nat.Cast.Basic

/-!
# The zero-balanced hypergeometric connection formula

When `2a ∉ -ℕ`, `₂F₁(a, a; 2a; 1 - x)` agrees on the lens `‖x‖ < 1`, `‖1 - x‖ < 1` with
`TauCeti.zeroBalancedSeries`, identifying that series as the analytic continuation across
`Metric.ball 0 1 ∩ Complex.slitPlane`. For `a, x ∈ (0, 1)`, the unnormalized beta-weighted Euler
integral `I(a, x) = ∫ t in 0..1, t^(a - 1) (1 - t)^(a - 1) (1 - (1 - x) t)^(-a)` (so that
`₂F₁(a, a; 2a; 1 - x) = (Γ(2a) / Γ(a)²) * I(a, x)`) and
`-log x · ₂F₁(a, a; 1; x) + ∑ₖ (a)ₖ² / (k!)² · 2(ψ(k + 1) - ψ(k + a)) xᵏ` both solve
`(x (1 - x)^(2a) y')' = a² (1 - x)^(2a - 1) y` with `0⁺` asymptotic
`-log x + 2(ψ(1) - ψ(a)) + o(1)`; multiplying by `Γ(2a) / Γ(a)²` recovers `₂F₁(a, a; 2a; 1 - x)`.
Wronskian constancy against `₂F₁(a, a; 1; ·)` equates them on `(0, 1)`, and analytic continuation
yields `TauCeti.ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries`,
`TauCeti.zero_balanced_connection`, and the real logarithmic cusp limit
`TauCeti.tendsto_ordinaryHypergeometric_one_sub_div_add_log`.

## References

* F. Calegari, V. Dimitrov and Y. Tang (CDT), *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), Lemma 5.1.20 (p. 672).
* [NIST DLMF, 15.8.10](https://dlmf.nist.gov/15.8.E10), [15.6.1](https://dlmf.nist.gov/15.6.E1),
  [15.2.2](https://dlmf.nist.gov/15.2.E2).
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped Nat Real Topology

namespace TauCeti

/-! ### Sturm-Liouville differential equation on `(0, 1)` -/

private noncomputable def eulerZeroBalanced (a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (a - 1) * (1 - (1 - x) * t) ^ (-a)

private theorem ordinaryHypergeometric_eq_mul_eulerZeroBalanced {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ₂F₁ a a (2 * a) (1 - x) =
      Real.Gamma (2 * a) / Real.Gamma a ^ 2 * eulerZeroBalanced a x := by
  simpa only [eulerZeroBalanced, (by ring : 2 * a - a = a), ← sq] using
    ordinaryHypergeometric_eq_integral (a := a) (b := a) (c := 2 * a) (z := 1 - x)
      ha (by linarith) (abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)

private theorem differentiableAt_and_sturmLiouville_eulerZeroBalanced {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (eulerZeroBalanced a) x ∧
    HasDerivAt (fun y ↦ y * (1 - y) ^ (2 * a) * deriv (eulerZeroBalanced a) y)
      (a ^ 2 * (1 - x) ^ (2 * a - 1) * eulerZeroBalanced a x) x := by
  let γ := Real.Gamma a ^ 2 / Real.Gamma (2 * a)
  have hE_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      eulerZeroBalanced a y = γ * ₂F₁ a a (2 * a) (1 - y) := by
    have h := ordinaryHypergeometric_eq_mul_eulerZeroBalanced ha hy
    dsimp [γ]
    field_simp [(Real.Gamma_pos_of_pos ha).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * a)).ne'] at h ⊢
    linarith
  have hd_at {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (eulerZeroBalanced a) (-γ * deriv (₂F₁ a a (2 * a)) (1 - y)) y :=
    ((((analyticOnNhd_ordinaryHypergeometric ℝ a a (2 * a) (1 - y)
      (mem_ball_zero_iff.mpr (by
        rw [Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩))).differentiableAt.hasDerivAt.comp y
        ((hasDerivAt_id y).const_sub 1)).const_mul γ).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hy.1 hy.2] with u hu using hE_eq hu)).congr_deriv
        (by ring)
  refine ⟨(hd_at hx).differentiableAt, ?_⟩
  have hsl := hasDerivAt_rpow_mul_one_sub_rpow_deriv_ordinaryHypergeometric a a (2 * a)
    (fun k hk ↦ by linarith [ha, k.cast_nonneg (α := ℝ)])
    (abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (Or.inl (sub_pos.mpr hx.2).ne')
  have hcomp := (hsl.comp x ((hasDerivAt_id x).const_sub 1)).const_mul (-γ)
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp only [Function.comp_apply, sub_sub_cancel, (hd_at hy).deriv]
    rw [(by ring : a + a - 2 * a + 1 = 1), Real.rpow_one]
    ring
  · simp only [sub_sub_cancel, hE_eq hx]
    rw [(by ring : a + a - 2 * a = 0), Real.rpow_zero]
    ring

private noncomputable def realDigammaDiff (a : ℝ) (k : ℕ) : ℝ :=
  2 * (Real.digamma (k + 1) - Real.digamma (k + a))

private noncomputable def realDigammaCoeff (a : ℝ) (k : ℕ) : ℝ :=
  ordinaryHypergeometricCoefficient a a 1 k * realDigammaDiff a k

private noncomputable def realV (a : ℝ) : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum (realDigammaCoeff a)

private noncomputable def realU2 (a x : ℝ) : ℝ :=
  -Real.log x * ₂F₁ a a 1 x + realV a x

private theorem realDigammaCoeff_recurrence {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ((k : ℝ) + 1) * ((k : ℝ) + 1) * realDigammaCoeff a (k + 1) -
      ((k : ℝ) + a) ^ 2 * realDigammaCoeff a k =
    2 * ((k : ℝ) + 1) * ordinaryHypergeometricCoefficient a a 1 (k + 1) -
      2 * ((k : ℝ) + a) * ordinaryHypergeometricCoefficient a a 1 k := by
  have hd : realDigammaDiff a (k + 1) =
      realDigammaDiff a k + 2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + a) := by
    dsimp [realDigammaDiff]
    rw [Nat.cast_add, Nat.cast_one,
      Real.digamma_apply_add_one (x := (k : ℝ) + 1) (fun m ↦ by
        linarith [m.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]),
      add_right_comm (k : ℝ) 1 a,
      Real.digamma_apply_add_one (x := (k : ℝ) + a) (fun m ↦ by
        linarith [ha, m.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)])]
    ring
  have hrec : ((k : ℝ) + 1) * ((k : ℝ) + 1) * ordinaryHypergeometricCoefficient a a 1 (k + 1) =
      ((k : ℝ) + a) ^ 2 * ordinaryHypergeometricCoefficient a a 1 k := by
    rw [ordinaryHypergeometricCoefficient_add_one a a 1 k, (by ring : (1 : ℝ) + k = (k : ℝ) + 1)]
    field_simp
    ring
  dsimp [realDigammaCoeff]
  rw [hd]
  linear_combination (realDigammaDiff a k - 2 / ((k : ℝ) + a)) * hrec +
    ((k : ℝ) + 1) * ordinaryHypergeometricCoefficient a a 1 (k + 1) *
      mul_div_cancel₀ 2 (by positivity : (k : ℝ) + 1 ≠ 0) -
    ((k : ℝ) + a) * ordinaryHypergeometricCoefficient a a 1 k *
      mul_div_cancel₀ 2 (by positivity : (k : ℝ) + a ≠ 0)

private theorem norm_le_one_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : ‖a‖ ≤ 1 :=
  (Real.norm_of_nonneg ha.1.le).trans_le ha.2.le

private theorem ofReal_realDigammaCoeff (a : ℝ) (k : ℕ) :
    (realDigammaCoeff a k : ℂ) =
      ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + (a : ℂ)))) := by
  rw [realDigammaCoeff, Complex.ofReal_mul, ofReal_ordinaryHypergeometricCoefficient,
    Complex.ofReal_one]
  simp only [realDigammaDiff, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    ← Complex.digamma_ofReal, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

private theorem hasFPowerSeriesOnBall_realV (a : ℝ) :
    HasFPowerSeriesOnBall (realV a) (FormalMultilinearSeries.ofScalars ℝ (realDigammaCoeff a)) 0
      1 := by
  have h1 : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ (realDigammaCoeff a)).radius :=
    (one_le_radius_zeroBalancedDigammaSeries (a : ℂ)).trans <|
      FormalMultilinearSeries.radius_le_of_le fun k ↦ le_of_eq <| by
        rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.ofScalars_norm,
          ← ofReal_realDigammaCoeff, Complex.norm_real]
  exact ((FormalMultilinearSeries.ofScalars ℝ (realDigammaCoeff a)).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le h1)).mono zero_lt_one h1

private theorem analyticOnNhd_realV (a : ℝ) :
    AnalyticOnNhd ℝ (realV a) (Metric.ball 0 1) := fun _ hx ↦
  (hasFPowerSeriesOnBall_realV a).analyticAt_of_mem
    (by rwa [← ENNReal.ofReal_one, Metric.eball_ofReal])

private noncomputable def frobF (a : ℝ) (s : ℕ) : ℂ := if s = 0 then 1 else -2 * (a : ℂ)
private noncomputable def frobG (a : ℝ) (s : ℕ) : ℂ := if s = 0 then 0 else -((a : ℂ) ^ 2)

private theorem hasSum_frobF {a : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    HasSum (fun s : ℕ ↦ frobF a s * z ^ s) (z * ((1 - (2 * (a : ℂ) + 1) * z) / (z * (1 - z)))) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hz1, norm_one (α := ℂ)]
  have hshift : HasSum (fun n : ℕ ↦ frobF a (n + 1) * z ^ (n + 1))
      (z * ((1 - (2 * (a : ℂ) + 1) * z) / (z * (1 - z))) - frobF a 0 * z ^ 0) := by
    have h := (hasSum_geometric_of_norm_lt_one hz1).mul_left (-2 * (a : ℂ) * z)
    have heq : z * ((1 - (2 * (a : ℂ) + 1) * z) / (z * (1 - z))) - frobF a 0 * z ^ 0 =
        -2 * (a : ℂ) * z * (1 - z)⁻¹ := by
      simp only [frobF, ↓reduceIte, pow_zero, mul_one]
      field_simp [hz0, h1z]
      ring
    rw [heq]
    exact h.congr_fun fun n ↦ by simp [frobF, pow_succ']; ring
  exact (hasSum_nat_add_iff' 1).mp (by simpa only [Finset.sum_range_one] using hshift)

private theorem hasSum_frobG {a : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    HasSum (fun s : ℕ ↦ frobG a s * z ^ s) (z ^ 2 * (-((a : ℂ) ^ 2) / (z * (1 - z)))) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hz1, norm_one (α := ℂ)]
  have hshift : HasSum (fun n : ℕ ↦ frobG a (n + 1) * z ^ (n + 1))
      (z ^ 2 * (-((a : ℂ) ^ 2) / (z * (1 - z))) - frobG a 0 * z ^ 0) := by
    have h := (hasSum_geometric_of_norm_lt_one hz1).mul_left (-((a : ℂ) ^ 2) * z)
    have heq : z ^ 2 * (-((a : ℂ) ^ 2) / (z * (1 - z))) - frobG a 0 * z ^ 0 =
        -((a : ℂ) ^ 2) * z * (1 - z)⁻¹ := by
      simp only [frobG, ↓reduceIte, pow_zero, mul_one, sub_zero]
      field_simp [hz0, h1z]
    rw [heq]
    exact h.congr_fun fun n ↦ by simp [frobG, pow_succ']; ring
  exact (hasSum_nat_add_iff' 1).mp (by simpa only [Finset.sum_range_one] using hshift)

private theorem frob_coeff_sum (a : ℝ) (s : ℕ) :
    ∑ k ∈ Finset.range s, (2 * (a : ℂ) * k + (a : ℂ) ^ 2) *
        ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k =
      (s : ℂ) ^ 2 * ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec := ordinaryHypergeometricCoefficient_add_one (a : ℂ) (a : ℂ) 1 s
    have hs1 : (1 : ℂ) + s ≠ 0 := by norm_cast; omega
    rw [hrec, (by push_cast; ring : ((s + 1 : ℕ) : ℂ) ^ 2 = (1 + (s : ℂ)) * (1 + (s : ℂ)))]
    field_simp [hs1]
    ring

private theorem frob_log_coeff_sum {a : ℝ} (ha : 0 < a) (s : ℕ) :
    ∑ k ∈ Finset.range s, ((2 * (a : ℂ) * k + (a : ℂ) ^ 2) * (realDigammaCoeff a k : ℂ) -
        2 * (a : ℂ) * ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k) =
      (s : ℂ) ^ 2 * (realDigammaCoeff a s : ℂ) -
        2 * (s : ℂ) * ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec : ((s : ℂ) + 1) * ((s : ℂ) + 1) * (realDigammaCoeff a (s + 1) : ℂ) -
          ((s : ℂ) + a) ^ 2 * (realDigammaCoeff a s : ℂ) =
        2 * ((s : ℂ) + 1) * ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 (s + 1) -
          2 * ((s : ℂ) + a) * ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s := by
      have hc1 := (ofReal_ordinaryHypergeometricCoefficient a a 1 (s + 1)).symm
      have hc0 := (ofReal_ordinaryHypergeometricCoefficient a a 1 s).symm
      simp only [Complex.ofReal_one] at hc1 hc0
      rw [hc1, hc0]
      exact_mod_cast realDigammaCoeff_recurrence ha s
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -hrec

private noncomputable def realU2C (a : ℝ) (z : ℂ) : ℂ :=
  z ^ (0 : ℂ) * (∑' s : ℕ, (realDigammaCoeff a s : ℂ) * z ^ s) +
    (-1) * (z ^ (0 : ℂ) *
      (∑' s : ℕ, ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s * z ^ s) *
      Complex.log z)

private theorem frob_ha_rec (a : ℝ) (s : ℕ) (_ : 1 ≤ s) :
    ((0 + s) * (0 + s - 1) + frobF a 0 * (0 + s) + frobG a 0) *
        ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s =
      -∑ k ∈ Finset.range s, ((0 + k) * frobF a (s - k) + frobG a (s - k)) *
        ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k := by
  have hsum : ∑ k ∈ Finset.range s, ((0 + (k : ℂ)) * frobF a (s - k) + frobG a (s - k)) *
        ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k =
      -∑ k ∈ Finset.range s, (2 * (a : ℂ) * k + (a : ℂ) ^ 2) *
        ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : s - k ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)
    simp only [frobF, frobG, hne, ↓reduceIte]
    ring
  rw [hsum, frob_coeff_sum a s]
  simp only [frobF, frobG, ↓reduceIte]
  ring

private theorem frob_hb_rec {a : ℝ} (ha : 0 < a) (s : ℕ) :
    ((0 + s) * (0 + s - 1) + frobF a 0 * (0 + s) + frobG a 0) *
        (realDigammaCoeff a (s + 0) : ℂ) =
      -∑ k ∈ Finset.range (s + 0), ((0 + k) * frobF a (s + 0 - k) + frobG a (s + 0 - k)) *
          (realDigammaCoeff a k : ℂ) -
        (-1) * ((2 * (0 + s) - 1) *
            ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s +
          ∑ k ∈ Finset.range (s + 1),
            frobF a (s - k) * ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k) := by
  have h1 : ∑ k ∈ Finset.range s, ((0 + (k : ℂ)) * frobF a (s - k) + frobG a (s - k)) *
        (realDigammaCoeff a k : ℂ) =
      -∑ k ∈ Finset.range s, (2 * (a : ℂ) * k + (a : ℂ) ^ 2) * (realDigammaCoeff a k : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : s - k ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)
    simp only [frobF, frobG, hne, ↓reduceIte]; ring
  have h2 : ∑ k ∈ Finset.range (s + 1),
        frobF a (s - k) * ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k =
      -(∑ k ∈ Finset.range s, (2 * (a : ℂ)) *
          ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k) +
        ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s := by
    rw [Finset.sum_range_succ, Nat.sub_self, ← Finset.sum_neg_distrib]
    simp only [frobF, ↓reduceIte, one_mul]
    refine congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hne : s - k ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)
    simp only [hne, ↓reduceIte]; ring
  have hsum := frob_log_coeff_sum ha s
  rw [Finset.sum_sub_distrib] at hsum
  simp only [add_zero] at h1 ⊢
  rw [h1, h2]
  simp only [frobF, frobG, ↓reduceIte]
  linear_combination -hsum

private theorem realU2C_differentiableOn_and_ode {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (realU2C a) (Complex.slitPlane ∩ ball 0 1) ∧
      ∀ z, z ∈ Complex.slitPlane → ‖z‖ < 1 →
        deriv (deriv (realU2C a)) z +
          (1 - (2 * (a : ℂ) + 1) * z) / (z * (1 - z)) * deriv (realU2C a) z +
          -((a : ℂ) ^ 2) / (z * (1 - z)) * realU2C a z = 0 := by
  obtain ⟨_, hw_diff, hw_ode⟩ := regularSingular_log_solution
    (z₀ := 0) (α₁ := 0) (α₂ := 0) (c := -1) (N := 0) (r := 1)
    (f := fun z ↦ (1 - (2 * (a : ℂ) + 1) * z) / (z * (1 - z)))
    (g := fun z ↦ -((a : ℂ) ^ 2) / (z * (1 - z)))
    (fs := frobF a) (gs := frobG a)
    (a := fun s ↦ ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s)
    (b := fun s ↦ (realDigammaCoeff a s : ℂ))
    (fun z hz0 hz1 ↦ by
      simpa only [sub_zero] using hasSum_frobF (z := z) (norm_pos_iff.mp (sub_zero z ▸ hz0))
        (sub_zero z ▸ hz1))
    (fun z hz0 hz1 ↦ by
      simpa only [sub_zero] using hasSum_frobG (z := z) (norm_pos_iff.mp (sub_zero z ▸ hz0))
        (sub_zero z ▸ hz1))
    (by simp [frobF, frobG]) (by simp) (frob_ha_rec a)
    (fun _ hs ↦ absurd hs (Nat.not_lt_zero _)) (frob_hb_rec ha) rfl
  have hw_at (z : ℂ) :
      (z - 0) ^ (0 : ℂ) * ∑' s : ℕ, (realDigammaCoeff a s : ℂ) * (z - 0) ^ s +
        (-1) * ((z - 0) ^ (0 : ℂ) *
          (∑' s : ℕ, ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s * (z - 0) ^ s) *
          Complex.log (z - 0)) = realU2C a z := by
    simp only [sub_zero, realU2C]
  have hw_eq : (fun z : ℂ ↦
      (z - 0) ^ (0 : ℂ) * ∑' s : ℕ, (realDigammaCoeff a s : ℂ) * (z - 0) ^ s +
        (-1) * ((z - 0) ^ (0 : ℂ) *
          (∑' s : ℕ, ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s * (z - 0) ^ s) *
          Complex.log (z - 0))) = realU2C a := funext hw_at
  rw [hw_eq] at hw_diff hw_ode
  refine ⟨hw_diff.mono fun z hz ↦ ⟨by simpa only [sub_zero] using hz.1,
    by simpa only [sub_zero, mem_ball_zero_iff] using hz.2⟩, fun z hzs hz1 ↦ ?_⟩
  simpa only [hw_at z] using hw_ode z
    (by simpa only [sub_zero] using hzs) (by simpa only [sub_zero] using hz1)

private theorem realU2C_ofReal_eq {a y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    realU2C a (y : ℂ) = (realU2 a y : ℂ) := by
  have hyn : ‖(y : ℂ)‖ < 1 :=
    (Complex.norm_real y).trans_lt ((Real.norm_of_nonneg hy.1.le).trans_lt hy.2)
  have hV : ∑' s : ℕ, (realDigammaCoeff a s : ℂ) * (y : ℂ) ^ s = (realV a y : ℂ) := by
    simp only [realV, FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul,
      Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]
  have hF : ∑' s : ℕ, ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 s * (y : ℂ) ^ s =
      ((₂F₁ a a 1 y : ℝ) : ℂ) := by
    have h := (hasSum_ordinaryHypergeometric (𝔸 := ℂ) (a : ℂ) (a : ℂ) 1 hyn).tsum_eq
    simp only [smul_eq_mul] at h
    rw [h, ofReal_ordinaryHypergeometric, Complex.ofReal_one]
  dsimp only [realU2C, realU2]
  rw [Complex.cpow_zero, one_mul, one_mul, hV, hF, ← Complex.ofReal_log hy.1.le]
  push_cast; ring

private theorem realU2_sturmLiouville_expanded {a x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (realU2 a)) x ∧
      (x * (1 - x) ^ (2 * a) * deriv (deriv (realU2 a)) x +
        (1 - (2 * a + 1) * x) * (1 - x) ^ (2 * a - 1) * deriv (realU2 a) x +
        (-(a ^ 2) * (1 - x) ^ (2 * a - 1)) * realU2 a x = 0) := by
  let S : Set ℂ := Complex.slitPlane ∩ ball 0 1
  obtain ⟨hw_diff, hw_ode⟩ := realU2C_differentiableOn_and_ode ha.1
  have hS_open : IsOpen S := Complex.isOpen_slitPlane.inter isOpen_ball
  have hy_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : (y : ℂ) ∈ S :=
    ⟨Complex.ofReal_mem_slitPlane.mpr hy.1, mem_ball_zero_iff.mpr <|
      (Complex.norm_real y).trans_lt ((Real.norm_of_nonneg hy.1.le).trans_lt hy.2)⟩
  have hdw {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (realU2 a) (deriv (realU2C a) (y : ℂ)).re y ∧
        deriv (realU2C a) (y : ℂ) = ((deriv (realU2 a) y : ℝ) : ℂ) := by
    have h1 := (hw_diff.differentiableAt (hS_open.mem_nhds (hy_mem hy))).hasDerivAt.comp_ofReal
    have hre : HasDerivAt (realU2 a) (deriv (realU2C a) (y : ℂ)).re y :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h1).congr_of_eventuallyEq <| by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
        simp only [Function.comp_apply, Complex.reCLM_apply, realU2C_ofReal_eq ht,
          Complex.ofReal_re]
    refine ⟨hre, (h1.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht using (realU2C_ofReal_eq ht).symm)).unique
      (hre.ofReal_comp.congr_deriv (by rw [hre.deriv]))⟩
  have h2 := ((hw_diff.analyticOnNhd hS_open (x : ℂ) (hy_mem hx)).deriv.differentiableAt
    ).hasDerivAt.comp_ofReal
  have hre2 : HasDerivAt (deriv (realU2 a)) (deriv (deriv (realU2C a)) (x : ℂ)).re x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      simp only [Function.comp_apply, Complex.reCLM_apply, (hdw ht).2, Complex.ofReal_re]
  have hode_re := congrArg Complex.re
    (hw_ode (x : ℂ) (hy_mem hx).1 (mem_ball_zero_iff.mp (hy_mem hx).2))
  rw [realU2C_ofReal_eq hx, (hdw hx).2] at hode_re
  rw [show (1 - (2 * (a : ℂ) + 1) * (x : ℂ)) / ((x : ℂ) * (1 - (x : ℂ))) =
      (((1 - (2 * a + 1) * x) / (x * (1 - x)) : ℝ) : ℂ) from by push_cast; ring,
    show -((a : ℂ) ^ 2) / ((x : ℂ) * (1 - (x : ℂ))) =
      ((-(a ^ 2) / (x * (1 - x)) : ℝ) : ℂ) from by push_cast; ring] at hode_re
  simp only [Complex.add_re, Complex.zero_re, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← hre2.deriv] at hode_re
  refine ⟨hre2.differentiableAt, ?_⟩
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hpow : (1 - x) ^ (2 * a) = (1 - x) ^ (2 * a - 1) * (1 - x) := by
    simpa only [sub_add_cancel] using Real.rpow_add_one h1x (2 * a - 1)
  have heq := congrArg (fun t ↦ x * (1 - x) ^ (2 * a) * t) hode_re
  rw [mul_add, mul_add, mul_zero, hpow] at heq
  rw [hpow]
  convert heq using 1
  field_simp [hx.1.ne', h1x]

/-! ### Logarithmic asymptotic at `0⁺`, Wronskian uniqueness, and complex continuation -/

private theorem eulerZeroBalanced_eq_split {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    eulerZeroBalanced a x =
      (∫ s in (0 : ℝ)..1, ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a)) +
        (1 - x) ^ (-a) * ((∫ w in (0 : ℝ)..(1 - x), (w ^ (a - 1) - 1) / (1 - w)) - Real.log x) := by
  have hswap : eulerZeroBalanced a x =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ (a - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t ↦ t ^ (a - 1) * (1 - t) ^ (a - 1) * (1 - (1 - x) * t) ^ (-a)) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at h; rw [eulerZeroBalanced, ← h]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [sub_sub_cancel, (by ring : 1 - (1 - x) * (1 - s) = x + (1 - x) * s)]
  have htot := intervalIntegrable_one_sub_rpow_mul_rpow_mul_add_mul_rpow ha ha hx.1 (-a)
  have hsing := intervalIntegrable_rpow_mul_add_mul_rpow ha hx.1 (-a)
  have hdiff : ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a) =
      eulerZeroBalanced a x - ∫ s in (0 : ℝ)..1, s ^ (a - 1) * (x + (1 - x) * s) ^ (-a) := by
    rw [hswap, ← intervalIntegral.integral_sub htot hsing]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hsing_val : ∫ s in (0 : ℝ)..1, s ^ (a - 1) * (x + (1 - x) * s) ^ (-a) =
      (1 - x) ^ (-a) * ((∫ w in (0 : ℝ)..(1 - x), (w ^ (a - 1) - 1) / (1 - w)) - Real.log x) := by
    rw [← Real.one_sub_rpow_mul_integral_rpow_mul_add_mul_rpow_eq_sub_log ha hx, ← mul_assoc,
      ← Real.rpow_add (sub_pos.mpr hx.2), neg_add_cancel, Real.rpow_zero, one_mul]
  linarith

private theorem tendsto_eulerZeroBalanced_add_log {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x ↦ eulerZeroBalanced a x + Real.log x) (𝓝[>] 0)
      (𝓝 (2 * (Real.digamma 1 - Real.digamma a))) := by
  have h1x_lim : Tendsto (fun x : ℝ ↦ (1 - x) ^ (-a)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((ContinuousAt.rpow_const (by fun_prop)
      (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  have hprim : Tendsto (fun x : ℝ ↦ ∫ w in (0 : ℝ)..(1 - x), (w ^ (a - 1) - 1) / (1 - w))
      (𝓝[>] 0) (𝓝 (Real.digamma 1 - Real.digamma a)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (Real.intervalIntegrable_rpow_sub_one_div_one_sub ha.1)
      (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [uIcc_of_le zero_le_one] at hc
    have hcomp := (hc 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousWithinAt
          (x := 0) (s := Ioi 0)).tendsto)
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
            exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    rwa [Real.integral_rpow_sub_one_div_one_sub ha.1] at hcomp
  have hcomb := ((Real.tendsto_integral_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow
      ha.1 ha.2.le).add (h1x_lim.mul hprim)).sub <| by
    simpa using Real.tendsto_sub_mul_log_nhdsGT_zero (f := fun x : ℝ ↦ (1 - x) ^ (-a))
      (((Real.hasDerivAt_rpow_const (p := -a) (Or.inl (by norm_num))).comp 0
        ((hasDerivAt_id 0).const_sub 1)).differentiableAt)
  rw [one_mul, sub_zero, ← two_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [eulerZeroBalanced_eq_split ha.1 hx]; ring

private theorem differentiableAt_ordinaryHypergeometric_zero (a : ℝ) :
    DifferentiableAt ℝ (₂F₁ a a 1 : ℝ → ℝ) 0 :=
  (analyticOnNhd_ordinaryHypergeometric ℝ a a 1 0 (mem_ball_self zero_lt_one)).differentiableAt

private theorem tendsto_realU2_add_log (a : ℝ) :
    Tendsto (fun x ↦ realU2 a x + Real.log x) (𝓝[>] 0)
      (𝓝 (2 * (Real.digamma 1 - Real.digamma a))) := by
  have hv_0 : realV a 0 = 2 * (Real.digamma 1 - Real.digamma a) := by
    simp [realV, FormalMultilinearSeries.ofScalarsSum_zero, realDigammaCoeff, realDigammaDiff,
      ordinaryHypergeometricCoefficient]
  have hv_lim : Tendsto (realV a) (𝓝[>] 0) (𝓝 (2 * (Real.digamma 1 - Real.digamma a))) :=
    hv_0 ▸
      (analyticOnNhd_realV a 0 (mem_ball_self zero_lt_one)).continuousAt.continuousWithinAt.tendsto
  have hsub := hv_lim.sub <| by
    simpa [ordinaryHypergeometric_zero] using
      Real.tendsto_sub_mul_log_nhdsGT_zero (differentiableAt_ordinaryHypergeometric_zero a)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _; dsimp [realU2]; ring

/-! ### Wronskian constancy and uniqueness on `(0, 1)` -/

private noncomputable def realDiff (a x : ℝ) : ℝ := eulerZeroBalanced a x - realU2 a x
private noncomputable def realWronskian (a x : ℝ) : ℝ :=
  ₂F₁ a a 1 x * (x * (1 - x) ^ (2 * a) * deriv (realDiff a) x) -
    (x * (1 - x) ^ (2 * a) * deriv (₂F₁ a a 1) x) * realDiff a x

private theorem differentiableAt_realParts {a x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (eulerZeroBalanced a) x ∧ DifferentiableAt ℝ (₂F₁ a a 1 : ℝ → ℝ) x ∧
    DifferentiableAt ℝ (realU2 a) x ∧ DifferentiableAt ℝ (realDiff a) x := by
  have hx_b : x ∈ Metric.ball (0 : ℝ) 1 :=
    mem_ball_zero_iff.mpr ((Real.norm_of_nonneg hx.1.le).trans_lt hx.2)
  have hdE := (differentiableAt_and_sturmLiouville_eulerZeroBalanced ha.1 hx).1
  have hdu1 := (analyticOnNhd_ordinaryHypergeometric ℝ a a 1 x hx_b).differentiableAt
  have hdv := (analyticOnNhd_realV a x hx_b).differentiableAt
  have hdu2 : DifferentiableAt ℝ (realU2 a) x :=
    ((Real.differentiableAt_log hx.1.ne').neg.mul hdu1).add hdv
  exact ⟨hdE, hdu1, hdu2, hdE.sub hdu2⟩

private theorem sturmLiouville_expanded_of_hasDerivAt {a x : ℝ} {u : ℝ → ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hpu : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ t * (1 - t) ^ (2 * a) * deriv u t)
        (a ^ 2 * (1 - y) ^ (2 * a - 1) * u y) y) :
    DifferentiableAt ℝ (deriv u) x ∧
      (x * (1 - x) ^ (2 * a) * deriv (deriv u) x +
        (1 - (2 * a + 1) * x) * (1 - x) ^ (2 * a - 1) * deriv u x +
        (-(a ^ 2) * (1 - x) ^ (2 * a - 1)) * u x = 0) := by
  let p : ℝ → ℝ := fun y ↦ y * (1 - y) ^ (2 * a)
  have hp_ne {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : p y ≠ 0 :=
    mul_ne_zero hy.1.ne' (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) (2 * a)).ne'
  have hp : HasDerivAt p ((1 - (2 * a + 1) * x) * (1 - x) ^ (2 * a - 1)) x := by
    have hd := (hasDerivAt_id x).mul ((Real.hasDerivAt_rpow_const (p := 2 * a)
      (Or.inl (sub_pos.mpr hx.2).ne')).comp x ((hasDerivAt_id x).const_sub 1))
    refine hd.congr_deriv ?_
    have hpow : (1 - x) ^ (2 * a) = (1 - x) ^ (2 * a - 1) * (1 - x) := by
      simpa only [sub_add_cancel] using Real.rpow_add_one (sub_pos.mpr hx.2).ne' (2 * a - 1)
    simp only [id_eq, Function.comp_apply, hpow]; ring
  have hdiv : DifferentiableAt ℝ (fun t ↦ (p t * deriv u t) / p t) x :=
    (hpu x hx).differentiableAt.div hp.differentiableAt (hp_ne hx)
  have hdu : DifferentiableAt ℝ (deriv u) x := hdiv.congr_of_eventuallyEq <| by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (mul_div_cancel_left₀ (deriv u y) (hp_ne hy)).symm
  refine ⟨hdu, ?_⟩
  have heq := (hp.mul hdu.hasDerivAt).unique (hpu x hx)
  dsimp only [p] at heq
  linear_combination heq

private theorem realWronskian_eq_const {a x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    realWronskian a x = realWronskian a (1 / 2) := by
  let p : ℝ → ℝ := fun y ↦ y * (1 - y) ^ (2 * a)
  let p' : ℝ → ℝ := fun y ↦ (1 - (2 * a + 1) * y) * (1 - y) ^ (2 * a - 1)
  let q : ℝ → ℝ := fun y ↦ -(a ^ 2) * (1 - y) ^ (2 * a - 1)
  have hp (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt p (p' y) y := by
    have hd := (hasDerivAt_id y).mul ((Real.hasDerivAt_rpow_const (p := 2 * a)
      (Or.inl (sub_pos.mpr hy.2).ne')).comp y ((hasDerivAt_id y).const_sub 1))
    refine hd.congr_deriv ?_
    have hpow : (1 - y) ^ (2 * a) = (1 - y) ^ (2 * a - 1) * (1 - y) := by
      simpa only [sub_add_cancel] using Real.rpow_add_one (sub_pos.mpr hy.2).ne' (2 * a - 1)
    simp only [id_eq, Function.comp_apply, hpow, p']; ring
  have hu_sl {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :=
    sturmLiouville_expanded_of_hasDerivAt hy fun z hz ↦ by
      simpa only [two_mul, sq] using hasDerivAt_mul_one_sub_rpow_deriv_ordinaryHypergeometric a a
        (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩)
  have hE_sl {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :=
    sturmLiouville_expanded_of_hasDerivAt hy fun z hz ↦
      (differentiableAt_and_sturmLiouville_eulerZeroBalanced ha.1 hz).2
  have hD_sl {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ (deriv (realDiff a)) y ∧
        p y * deriv (deriv (realDiff a)) y + p' y * deriv (realDiff a) y +
          q y * realDiff a y = 0 := by
    have hd1 := (hE_sl hy).1.sub (realU2_sturmLiouville_expanded ha hy).1
    have hcongr : deriv (realDiff a) =ᶠ[𝓝 y] fun z ↦
        deriv (eulerZeroBalanced a) z - deriv (realU2 a) z := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      obtain ⟨hdEz, _, hdu2z, _⟩ := differentiableAt_realParts ha hz
      exact deriv_fun_sub hdEz hdu2z
    have hd2 : DifferentiableAt ℝ (deriv (realDiff a)) y := hd1.congr_of_eventuallyEq hcongr
    refine ⟨hd2, ?_⟩
    rw [hcongr.deriv_eq, deriv_fun_sub (hE_sl hy).1 (realU2_sturmLiouville_expanded ha hy).1,
      hcongr.eq_of_nhds]
    dsimp only [realDiff, p, p', q]
    linear_combination (hE_sl hy).2 - (realU2_sturmLiouville_expanded ha hy).2
  have hW := mul_wronskian_eq_of_sturmLiouville
    isOpen_Ioo isPreconnected_Ioo hp
    (fun y hy ↦ (differentiableAt_realParts ha hy).2.1.differentiableWithinAt)
    (fun y hy ↦ (hu_sl hy).1.differentiableWithinAt)
    (fun y hy ↦ (differentiableAt_realParts ha hy).2.2.2.differentiableWithinAt)
    (fun y hy ↦ (hD_sl hy).1.differentiableWithinAt)
    (fun y hy ↦ (hu_sl hy).2) (fun y hy ↦ (hD_sl hy).2) (z := (1 / 2 : ℝ))
    hx ⟨by norm_num, by norm_num⟩
  dsimp only [realWronskian, p] at hW ⊢
  linear_combination hW

private theorem ordinaryHypergeometric_self_one_pos {a x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < ₂F₁ a a 1 x :=
  lt_of_lt_of_le zero_lt_one (one_le_ordinaryHypergeometric_self_one a hx.1.le hx.2)

private theorem hasDerivAt_realDiff_div_realU1 {a x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ realDiff a y / ₂F₁ a a 1 y)
      (realWronskian a (1 / 2) / (x * (1 - x) ^ (2 * a) * (₂F₁ a a 1 x) ^ 2)) x := by
  obtain ⟨_, hdu1, _, hdD⟩ := differentiableAt_realParts ha hx
  have hu1_pos : 0 < ₂F₁ a a 1 x := ordinaryHypergeometric_self_one_pos hx
  refine (hdD.hasDerivAt.div hdu1.hasDerivAt hu1_pos.ne').congr_deriv ?_
  rw [← realWronskian_eq_const ha hx]; dsimp [realWronskian]
  field_simp [hu1_pos.ne', hx.1.ne', (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) (2 * a)).ne']

private theorem tendsto_realDiff_div_realU1 {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x ↦ realDiff a x / ₂F₁ a a 1 x) (𝓝[>] 0) (𝓝 0) := by
  have hD : Tendsto (realDiff a) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_eulerZeroBalanced_add_log ha).sub (tendsto_realU2_add_log a)
    rw [sub_self] at h; exact h.congr fun _ ↦ by dsimp [realDiff]; ring
  have hu1_lim : Tendsto (₂F₁ a a 1 : ℝ → ℝ) (𝓝[>] 0) (𝓝 1) := by
    simpa [ordinaryHypergeometric_zero] using
      (differentiableAt_ordinaryHypergeometric_zero a).continuousAt.continuousWithinAt.tendsto
  exact (zero_div (1 : ℝ) ▸ hD.div hu1_lim one_ne_zero).congr fun _ ↦ Pi.div_apply _ _ _

private theorem realWronskian_half_eq_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    realWronskian a (1 / 2) = 0 := by
  by_contra hC
  let C := realWronskian a (1 / 2)
  let g : ℝ → ℝ := fun y ↦ C * (realDiff a y / ₂F₁ a a 1 y) - (C ^ 2 / 4) * Real.log y
  have hdg (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
      HasDerivAt g (C ^ 2 / (y * (1 - y) ^ (2 * a) * (₂F₁ a a 1 y) ^ 2) - C ^ 2 / (4 * y)) y :=
    (((hasDerivAt_realDiff_div_realU1 ha ⟨hy.1, by linarith [hy.2]⟩).const_mul C).sub
      ((Real.hasDerivAt_log hy.1.ne').const_mul (C ^ 2 / 4))).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ioc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (1 / 2))
      (fun y hy ↦ (hdg y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hdg y (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ ?_
    have hy' := interior_subset hy
    have hy_oo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy'.1, by linarith [hy'.2]⟩
    have ha1 : ‖a‖ ≤ 1 := norm_le_one_of_mem_Ioo ha
    have hy1 : ‖y‖ < 1 := (Real.norm_of_nonneg hy_oo.1.le).trans_lt hy_oo.2
    have hu1_le : ₂F₁ a a 1 y ≤ 2 := (le_abs_self _).trans <| by
      rw [← Real.norm_eq_abs]
      refine (norm_ordinaryHypergeometric_one_le ha1 ha1 hy1).trans ?_
      rw [Real.norm_of_nonneg hy_oo.1.le]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hy'.2])
    have h1y := Real.rpow_le_one (by linarith [hy'.2] : 0 ≤ 1 - y) (by linarith [hy'.1])
      (by linarith [ha.1] : 0 ≤ 2 * a)
    exact sub_nonneg.mpr <| div_le_div_of_nonneg_left (sq_nonneg C)
      (mul_pos (mul_pos hy'.1 (Real.rpow_pos_of_pos (sub_pos.mpr hy_oo.2) (2 * a)))
        (pow_pos (ordinaryHypergeometric_self_one_pos hy_oo) 2)) <|
      (mul_le_mul (mul_le_of_le_one_right hy'.1.le h1y)
        (by nlinarith [(ordinaryHypergeometric_self_one_pos (a := a) hy_oo).le] :
          (₂F₁ a a 1 y) ^ 2 ≤ 4)
        (sq_nonneg _) hy'.1.le).trans_eq (by ring)
  have hg_top : Tendsto g (𝓝[>] 0) atTop :=
    (((by simpa using (tendsto_realDiff_div_realU1 ha).const_mul C :
        Tendsto (fun y ↦ C * (realDiff a y / ₂F₁ a a 1 y)) (𝓝[>] 0) (𝓝 0)).add_atTop
      (Tendsto.const_mul_atTop (div_pos (sq_pos_of_ne_zero hC) (by norm_num : (0 : ℝ) < 4))
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)))).congr
      fun _ ↦ by dsimp [g]; ring
  obtain ⟨x, hgx, hx_mem⟩ := ((hg_top.eventually (eventually_gt_atTop (g (1 / 2)))).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact not_le_of_gt hgx (hmono ⟨hx_mem.1, hx_mem.2.le⟩ ⟨by norm_num, le_rfl⟩ hx_mem.2.le)

private theorem eulerZeroBalanced_eq_realU2 {a x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    eulerZeroBalanced a x = realU2 a x := by
  let Q : ℝ → ℝ := fun y ↦ realDiff a y / ₂F₁ a a 1 y
  have hQ_deriv (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt Q 0 y := by
    have h0 := hasDerivAt_realDiff_div_realU1 ha hy
    rw [realWronskian_half_eq_zero ha, zero_div] at h0; exact h0
  have hQ_const (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : Q y = Q (1 / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hQ_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hQ_deriv z hz).deriv) hy ⟨by norm_num, by norm_num⟩
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 (Q (1 / 2))) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy using (hQ_const y hy).symm
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((hQ_const x hx).trans
    (tendsto_nhds_unique hQ_lim (tendsto_realDiff_div_realU1 ha)))).resolve_right
    (ordinaryHypergeometric_self_one_pos hx).ne')

/-! ### Complex analytic continuation and the connection theorem -/

private theorem norm_ofReal_lt_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖(x : ℂ)‖ < 1 :=
  (Complex.norm_real x).trans_lt ((Real.norm_of_nonneg hx.1.le).trans_lt hx.2)

private theorem ordinaryHypergeometric_ofReal_eq_zeroBalancedSeries {a x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric (a : ℂ) (a : ℂ) (2 * (a : ℂ)) (1 - (x : ℂ)) =
      zeroBalancedSeries (a : ℂ) (x : ℂ) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := norm_ofReal_lt_one_of_mem_Ioo hx
  have hV : Complex.ofReal (realV a x) =
      ∑' k : ℕ, ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + (a : ℂ)))) * (x : ℂ) ^ k := by
    simp only [realV, FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul,
      Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ofReal_realDigammaCoeff]
  have hreal := (ordinaryHypergeometric_eq_mul_eulerZeroBalanced ha.1 hx).trans
    (congrArg (Real.Gamma (2 * a) / Real.Gamma a ^ 2 * ·) (eulerZeroBalanced_eq_realU2 ha hx))
  have hrealC := congrArg Complex.ofReal hreal
  dsimp only [realU2] at hrealC
  push_cast [← Complex.Gamma_ofReal, Complex.ofReal_log hx.1.le] at hrealC
  rw [hV] at hrealC
  exact hrealC.trans (zeroBalancedSeries_eq_log_mul_add (a : ℂ) hx_norm).symm

/-- On the overlap lens `‖x‖ < 1`, `‖1 - x‖ < 1`, the zero-balanced Gauss hypergeometric function
`₂F₁(a, a; 2a; 1 - x)` agrees with `zeroBalancedSeries a x` whenever `2a` is not a nonpositive
integer. -/
theorem ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries {a x : ℂ}
    (ha : ∀ n : ℕ, 2 * a ≠ -(n : ℂ)) (hx0 : ‖x‖ < 1) (hx1 : ‖1 - x‖ < 1) :
    ordinaryHypergeometric a a (2 * a) (1 - x) = zeroBalancedSeries a x := by
  let L : Set ℂ := ball 0 1 ∩ ball 1 1
  have hL_open : IsOpen L := isOpen_ball.inter isOpen_ball
  have hL_conn : IsPreconnected L :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball (1 : ℂ) 1)).isPreconnected
  have hhalf_L : (((1 / 2 : ℝ) : ℂ)) ∈ L := by
    simp only [L, mem_inter_iff, mem_ball, dist_eq_norm, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    norm_num
  have hL_slit : L ⊆ ball 0 1 ∩ Complex.slitPlane := fun z hz ↦ ⟨hz.1,
    sub_sub_cancel 1 z ▸ Complex.one_sub_mem_slitPlane_of_norm_lt_one
      (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz.2)⟩
  have hIoo : ∃ᶠ t : ℝ in 𝓝[≠] (1 / 2 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))).frequently
  have hstage1 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      ordinaryHypergeometric (t : ℂ) (t : ℂ) (2 * (t : ℂ)) (1 - x) =
        zeroBalancedSeries (t : ℂ) x :=
    DifferentiableOn.eqOn_of_frequently_ofReal_eq
      (f := fun z ↦ ordinaryHypergeometric (t : ℂ) (t : ℂ) (2 * (t : ℂ)) (1 - z))
      (fun z hz ↦ ((analyticOnNhd_ordinaryHypergeometric ℂ (t : ℂ) (t : ℂ) (2 * (t : ℂ)) (1 - z)
        (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz.2)).comp
        (analyticAt_const.sub analyticAt_id)).differentiableAt.differentiableWithinAt)
      ((analyticOnNhd_zeroBalancedSeries (t : ℂ)).mono hL_slit).differentiableOn
      hL_open hL_conn hhalf_L
      (hIoo.mono fun _ hs ↦ ordinaryHypergeometric_ofReal_eq_zeroBalancedSeries ht hs)
      ⟨by simpa using hx0, by rwa [mem_ball, dist_eq_norm, norm_sub_rev]⟩
  let Ω : Set ℂ := {b : ℂ | ∀ n : ℕ, 2 * b ≠ -(n : ℂ)}
  have hΩ_eq : Ω = (fun b : ℂ ↦ 2 * b) ⁻¹' {s : ℂ | ∀ n : ℕ, s ≠ -(n : ℂ)} := rfl
  have hΩ_open : IsOpen Ω := hΩ_eq ▸ Complex.isOpen_ne_neg_natCast.preimage (by fun_prop)
  have hΩ_conn : IsPreconnected Ω :=
    (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).isPreconnected_preimage.mpr
      Complex.isConnected_ne_neg_natCast.isPreconnected
  have hhalf_Ω : (((1 / 2 : ℝ) : ℂ)) ∈ Ω :=
    Complex.ne_neg_natCast_of_re_pos (by simp)
  exact DifferentiableOn.eqOn_of_frequently_ofReal_eq
    (f := fun b : ℂ ↦ ₂F₁ b b (2 * b) (1 - x))
    (fun _ hb ↦ (analyticAt_id.ordinaryHypergeometric analyticAt_id
      (analyticAt_const.mul analyticAt_id) analyticAt_const hb
      hx1).differentiableAt.differentiableWithinAt)
    (analyticOnNhd_zeroBalancedSeries_left hx0).differentiableOn
    hΩ_open hΩ_conn hhalf_Ω
    (hIoo.mono fun _ ht ↦ hstage1 ht) ha

/-- The zero-balanced connection formula: when `2a` is not a nonpositive integer, the series is
analytic on the slit unit disc `Metric.ball 0 1 ∩ Complex.slitPlane` and equals the native
`₂F₁(a, a; 2a; 1 - x)` on the lens `‖x‖ < 1`, `‖1 - x‖ < 1`; by the identity theorem it is the
continuation of the native series across the slit disc (CDT Lemma 5.1.20, p. 672). -/
theorem zero_balanced_connection (a : ℂ) (ha : ∀ n : ℕ, 2 * a ≠ -(n : ℂ)) :
    AnalyticOnNhd ℂ (zeroBalancedSeries a) (ball 0 1 ∩ Complex.slitPlane) ∧
    ∀ x : ℂ, ‖x‖ < 1 → ‖1 - x‖ < 1 →
      ordinaryHypergeometric a a (2 * a) (1 - x) = zeroBalancedSeries a x :=
  ⟨analyticOnNhd_zeroBalancedSeries a,
    fun _ hx0 hx1 ↦ ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries ha hx0 hx1⟩

/-- Real logarithmic cusp limit at `x → 0⁺`: whenever `2a` is not a nonpositive integer,
`₂F₁(a, a; 2a; 1 - x) / (Γ(2a) / Γ(a)²) + log x` tends to `2 * (ψ(1) - ψ(a))` as `x → 0⁺`
(CDT Lemma 5.1.20). -/
theorem tendsto_ordinaryHypergeometric_one_sub_div_add_log {a : ℝ}
    (ha : ∀ n : ℕ, 2 * a ≠ -(n : ℝ)) :
    Tendsto (fun x : ℝ ↦
        ₂F₁ a a (2 * a) (1 - x) / (Real.Gamma (2 * a) / Real.Gamma a ^ 2) + Real.log x)
      (𝓝[>] 0) (𝓝 (2 * (Real.digamma 1 - Real.digamma a))) := by
  have haC : ∀ n : ℕ, 2 * (a : ℂ) ≠ -(n : ℂ) := by
    simpa only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul] using
      Complex.forall_ofReal_ne_neg_natCast_iff.mpr ha
  have hgamma : Real.Gamma (2 * a) / Real.Gamma a ^ 2 ≠ 0 :=
    div_ne_zero (Real.Gamma_ne_zero ha)
      (pow_ne_zero 2 (Real.Gamma_ne_zero (ne_neg_natCast_of_two_mul_ne ha)))
  have htail_lim : Tendsto (fun x : ℝ ↦ (zeroBalancedTail (a : ℂ) (x : ℂ)).re) (𝓝[>] 0) (𝓝 0) := by
    simpa [zeroBalancedTail_zero_right, Function.comp_def] using
      (Complex.continuous_re.continuousAt.comp
        (continuousAt_zeroBalancedTail_zero (a : ℂ))).tendsto.comp
        (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  rw [← add_zero (2 * (Real.digamma 1 - Real.digamma a))]
  refine (tendsto_const_nhds.add htail_lim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hxn : ‖(x : ℂ)‖ < 1 := norm_ofReal_lt_one_of_mem_Ioo hx
  have h1xn : ‖1 - (x : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hx.2).le]
    linarith [hx.1]
  let G : ℝ := Real.Gamma (2 * a) / Real.Gamma a ^ 2
  have hgam : Complex.Gamma (2 * (a : ℂ)) / Complex.Gamma (a : ℂ) ^ 2 = (G : ℂ) := by
    simp only [G, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.Gamma_ofReal,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have heq := ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries haC hxn h1xn
  rw [zeroBalancedSeries_eq_add_zeroBalancedTail (a : ℂ) hxn, hgam] at heq
  have hlhs : ₂F₁ (a : ℂ) (a : ℂ) (2 * (a : ℂ)) (1 - (x : ℂ)) =
      ((₂F₁ a a (2 * a) (1 - x) : ℝ) : ℂ) := by
    symm
    simp only [ofReal_ordinaryHypergeometric, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [hlhs] at heq
  have hdiv := congrArg (fun z : ℂ ↦ (z / (G : ℂ)).re) heq
  rw [← Complex.ofReal_div, Complex.ofReal_re,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hgamma)] at hdiv
  have hr : -Complex.log (x : ℂ) - 2 * (Real.eulerMascheroniConstant : ℂ) -
      2 * Complex.digamma (a : ℂ) =
      ((-Real.log x - 2 * Real.eulerMascheroniConstant - 2 * Real.digamma a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hx.1.le, Complex.digamma_ofReal]
    simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hdiv, hr, Complex.add_re, Complex.ofReal_re, Real.digamma_one]
  ring

end TauCeti
