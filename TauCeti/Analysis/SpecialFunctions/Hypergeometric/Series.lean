/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Series expansions, nonpositive-integer limits, and symmetries of `F` and `𝐅`

This file develops the power-series, negative-parameter, polynomial, and symmetry properties of the
principal branches `Complex.regularizedGaussHypergeometric` (`𝐅(a, b; c; z)`) and
`Complex.gaussHypergeometric` (`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`):

* agreement with Mathlib's unit-disk series `Complex.regularizedGaussHGFun` (DLMF 15.2.2) and
  `ordinaryHypergeometric` (`₂F₁`, DLMF 15.2.1), plus `HasSum` expansions on `‖z‖ < 1`;
* the lower-parameter nonpositive-integer reduction `DLMF 15.2.3_5`
  (`Complex.regularizedGaussHypergeometric_neg_nat`), the limit `F / Γ(c) → 𝐅(a, b; -n; z)`,
  and the simple-pole residue limit
  `(c + n) F(a, b; c; z) → (-1)^n / n! · 𝐅(a, b; -n; z)`;
* terminating binomial polynomials at `a = -m` (DLMF 15.2.4), the iterated limit at `c = -m - ℓ`
  (DLMF 15.2.5), and the diagonal limit `a → -m` of `F(a, b; a - ℓ; z)` (DLMF 15.2.6);
* symmetry in `(a, b)`, values at `z = 0` and at `a = 0` or `b = 0`, and conjugation symmetry.

## References

* NIST Digital Library of Mathematical Functions, §15.2 (15.2.1–15.2.6).
* N. N. Lebedev, *Special Functions and Their Applications*, Ch. 9 (§§9.1–9.4).
* N. M. Temme, *Special Functions*, Ch. 5 (§5.1).
-/

public section

noncomputable section

open Complex Filter Set
open scoped Nat Topology ComplexConjugate

namespace Complex

/-! ### Simple poles at nonpositive integer lower parameter -/

private theorem ne_neg_natCast_of_dist_lt_one {w : ℂ} {n : ℕ}
    (hball : w ∈ Metric.ball (-(n : ℂ)) 1) (hne : w ≠ -(n : ℂ)) (k : ℕ) :
    w ≠ -(k : ℂ) := by
  rintro rfl
  have hdist : ‖-(k : ℂ) - -(n : ℂ)‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  have hkn : |(n : ℝ) - k| < 1 := by
    have heq : -(k : ℂ) - -(n : ℂ) = (((n : ℝ) - k : ℝ) : ℂ) := by push_cast; ring
    rwa [heq, Complex.norm_real, Real.norm_eq_abs] at hdist
  have hkeq : k = n := by
    rcases abs_lt.mp hkn with ⟨h₁, h₂⟩
    have hlt₁ : n < k + 1 := by exact_mod_cast (by linarith : (n : ℝ) < k + 1)
    have hlt₂ : k < n + 1 := by exact_mod_cast (by linarith : (k : ℝ) < n + 1)
    omega
  exact hne (by simp [hkeq])

private theorem tendsto_Gamma_add_add_one_div_ascPochhammer (n : ℕ) :
    Tendsto (fun w : ℂ => Gamma (w + n + 1) / (ascPochhammer ℂ n).eval w)
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n / (n ! : ℂ))) := by
  have hG1 : Tendsto (fun w : ℂ => Gamma (w + n + 1))
      (𝓝[≠] (-(n : ℂ))) (𝓝 (Gamma 1)) := by
    have hdiff : DifferentiableAt ℂ Gamma 1 :=
      differentiableAt_Gamma _ fun m h => by
        have hre := congrArg Complex.re h
        simp only [one_re, neg_re, natCast_re] at hre
        linarith [m.cast_nonneg (α := ℝ)]
    have hadd : ContinuousAt (fun w : ℂ => w + n + 1) (-(n : ℂ)) :=
      (continuousAt_id.add continuousAt_const).add continuousAt_const
    have h1 : -(n : ℂ) + n + 1 = 1 := by ring
    have hcont : ContinuousAt (fun w : ℂ => Gamma (w + n + 1)) (-(n : ℂ)) :=
      hdiff.continuousAt.comp_of_eq hadd h1
    simpa [h1] using hcont.continuousWithinAt.tendsto
  have hP : Tendsto (fun w : ℂ => (ascPochhammer ℂ n).eval w)
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n * (n ! : ℂ))) := by
    simpa [TauCeti.ascPochhammer_eval_neg_natCast] using
      ((ascPochhammer ℂ n).continuous.continuousAt.mono_left nhdsWithin_le_nhds :
        Tendsto (fun w : ℂ => (ascPochhammer ℂ n).eval w) (𝓝[≠] (-(n : ℂ)))
          (𝓝 ((ascPochhammer ℂ n).eval (-(n : ℂ)))))
  have hne : (-1 : ℂ) ^ n * (n ! : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hval : Gamma 1 / ((-1 : ℂ) ^ n * (n ! : ℂ)) = (-1 : ℂ) ^ n / (n ! : ℂ) := by
    rw [Gamma_one, div_eq_mul_inv, one_mul, mul_inv, ← inv_pow, inv_neg, inv_one]
    ring
  exact hval ▸ hG1.div hP hne

private theorem add_mul_Gamma_eq_div_ascPochhammer {w : ℂ} {n : ℕ}
    (hw_ball : w ∈ Metric.ball (-(n : ℂ)) 1) (hw_ne : w ≠ -(n : ℂ)) :
    (w + n) * Gamma w = Gamma (w + n + 1) / (ascPochhammer ℂ n).eval w := by
  have hw_not_pole := ne_neg_natCast_of_dist_lt_one hw_ball hw_ne
  have hΓeq := Gamma_add_natCast_eq_ascPochhammer_eval_mul hw_not_pole (n + 1)
  rw [ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one, ← add_assoc] at hΓeq
  have hPne := TauCeti.ascPochhammer_eval_ne_zero hw_not_pole n
  rw [hΓeq, mul_assoc, mul_div_cancel_left₀ _ hPne]

/-- As a function of `c`, `F(a, b; c; z)` has at most simple poles at the nonpositive integers:
`(c + n) F(a, b; c; z) → (-1)^n / n! · 𝐅(a, b; -n; z)` as `c → -n` along `𝓝[≠] (-n)`. -/
theorem tendsto_add_mul_gaussHypergeometric_neg_natCast (a b z : ℂ) (n : ℕ) :
    Tendsto (fun c => (c + n) * gaussHypergeometric a b c z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / (n ! : ℂ) *
        regularizedGaussHypergeometric a b (-n) z)) := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hlimΓ := tendsto_Gamma_add_add_one_div_ascPochhammer n
    have hlimF : Tendsto (fun c => regularizedGaussHypergeometric a b c z)
        (𝓝[≠] (-(n : ℂ))) (𝓝 (regularizedGaussHypergeometric a b (-n) z)) :=
      (isEulerContinuation_regularizedGaussHypergeometric.differentiable_c
        a b hz).continuous.continuousAt.mono_left nhdsWithin_le_nhds
    refine (hlimΓ.mul hlimF).congr' ?_
    have hev : ∀ᶠ c in 𝓝[≠] (-(n : ℂ)),
        c ∈ Metric.ball (-(n : ℂ)) 1 \ {(-(n : ℂ))} :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)) self_mem_nhdsWithin
    filter_upwards [hev] with c ⟨hc_ball, hc_ne⟩
    rw [mem_singleton_iff] at hc_ne
    rw [gaussHypergeometric_def, ← mul_assoc, ← add_mul_Gamma_eq_div_ascPochhammer hc_ball hc_ne,
      mul_assoc]
  · simp [hz]

/-! ### Agreement with the hypergeometric series and polynomial cases -/

/-- **Unit-disk series** (DLMF 15.2.2): `Complex.regularizedGaussHypergeometric` agrees with
Mathlib's `Complex.regularizedGaussHGFun` on `‖z‖ < 1`, for all complex `a`, `b`, `c`. -/
theorem regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHGFun a b c z := by
  have hz_cut : 1 - z ∈ slitPlane := one_sub_mem_slitPlane_of_norm_lt_one hz
  have hreg := isEulerContinuation_regularizedGaussHypergeometric
  have hd_b (c' : ℂ) : Differentiable ℂ fun b' => regularizedGaussHGFun a b' c' z :=
    Differentiable.regularizedGaussHGFun (differentiable_const _) differentiable_id
      (differentiable_const _) (differentiable_const _) fun _ => hz
  have hd_c (b' : ℂ) : Differentiable ℂ fun c' => regularizedGaussHGFun a b' c' z :=
    Differentiable.regularizedGaussHGFun (differentiable_const _) (differentiable_const _)
      differentiable_id (differentiable_const _) fun _ => hz
  have step1 {b' : ℂ} (hb' : 0 < b'.re) (c' : ℂ) :
      regularizedGaussHypergeometric a b' c' z = regularizedGaussHGFun a b' c' z :=
    (hreg.differentiable_c a b' hz_cut).differentiableOn.eqOn_of_eqOn_re_gt
      (hd_c b').differentiableOn (a := c'.re - 1) (b := b'.re)
      (fun w hw => by
        dsimp only
        rw [hreg.eq_eulerIntegral a hz_cut hb' hw,
          regularizedGaussHGFun_eq_eulerIntegral a hb' hw hz])
      (by simp only [mem_ofPred_eq]; linarith)
  exact (hreg.differentiable_b a c hz_cut).differentiableOn.eqOn_of_eqOn_re_gt
    (hd_b c).differentiableOn (a := b.re - 1) (b := 0) (fun w hw => step1 hw c)
    (by simp only [mem_ofPred_eq]; linarith)

/-- **Unit-disk ordinary series** (DLMF 15.2.1): on `‖z‖ < 1`, `Complex.gaussHypergeometric`
equals Mathlib's `₂F₁ a b c z` whenever `c ∉ {0, -1, -2, …}`. -/
theorem gaussHypergeometric_eq_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    gaussHypergeometric a b c z = ₂F₁ a b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hz,
    ← ordinaryHypergeometric_div_Gamma_eq hc, mul_div_cancel₀ _ (Gamma_ne_zero hc)]

/-- Power-series expansion of `Complex.gaussHypergeometric` on the open unit disk (DLMF 15.2.1):
`∑ (a)ₛ (b)ₛ / ((c)ₛ s!) zˢ` when `c ∉ {0, -1, -2, …}` and `‖z‖ < 1`. -/
theorem hasSum_gaussHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    HasSum (fun s : ℕ => (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval b /
        ((ascPochhammer ℂ s).eval c * (s ! : ℂ)) * z ^ s)
      (gaussHypergeometric a b c z) := by
  rw [gaussHypergeometric_eq_ordinaryHypergeometric a b hc hz]
  simpa only [← TauCeti.ordinaryHypergeometricCoefficient_eq_div, smul_eq_mul] using
    TauCeti.hasSum_ordinaryHypergeometric a b c hz

/-- Gamma-quotient series form of `Complex.gaussHypergeometric` on the open unit disk (DLMF 15.2.1):
`Γ(c)/(Γ(a)Γ(b)) ∑ Γ(a + s)Γ(b + s)/(Γ(c + s) s!) zˢ` for `a, b ∉ {0, -1, -2, …}` and
`‖z‖ < 1`. -/
theorem hasSum_gaussHypergeometric_gamma {a b c z : ℂ} (ha : ∀ k : ℕ, a ≠ -k)
    (hb : ∀ k : ℕ, b ≠ -k) (hz : ‖z‖ < 1) :
    HasSum (fun s : ℕ => Gamma c / (Gamma a * Gamma b) *
        (Gamma (a + s) * Gamma (b + s) / (Gamma (c + s) * (s ! : ℂ)) * z ^ s))
      (gaussHypergeometric a b c z) := by
  by_cases hc : ∀ k : ℕ, c ≠ -k
  · refine (hasSum_gaussHypergeometric a b hc hz).congr_fun fun s => ?_
    rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul ha s,
      Gamma_add_natCast_eq_ascPochhammer_eval_mul hb s,
      Gamma_add_natCast_eq_ascPochhammer_eval_mul hc s]
    have hGa : Gamma a ≠ 0 := Gamma_ne_zero ha
    have hGb : Gamma b ≠ 0 := Gamma_ne_zero hb
    have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc
    field_simp [hGa, hGb, hGc]
  · push Not at hc
    obtain ⟨k, rfl⟩ := hc
    rw [gaussHypergeometric_neg_natCast, Gamma_neg_nat_eq_zero]
    simp [zero_div, zero_mul]

private theorem coeff_regularizedGaussHGFunSeries_neg_natCast_add (a b : ℂ) (n m : ℕ) :
    (regularizedGaussHGFunSeries a b (-n)).coeff (m + (n + 1)) =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b *
        (regularizedGaussHGFunSeries (a + n + 1) (b + n + 1) (n + 2)).coeff m := by
  simp only [coeff_regularizedGaussHGFunSeries]
  have hcm1 : -(n : ℂ) + ((n + 1 + m : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  have hcm2 : (n : ℂ) + 2 + m = (((n + 1 + m : ℕ) : ℂ)) + 1 := by push_cast; ring
  rw [add_comm m (n + 1), TauCeti.ascPochhammer_add_eval a (n + 1) m,
    TauCeti.ascPochhammer_add_eval b (n + 1) m,
    hcm1, Gamma_nat_eq_factorial m, hcm2, Gamma_nat_eq_factorial (n + 1 + m)]
  have hfac₁ : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac₂ : ((n + 1 + m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [← add_assoc a, ← add_assoc b]
  field_simp [hfac₁, hfac₂]

private theorem regularizedGaussHGFun_neg_nat_ball (a b : ℂ) (n : ℕ) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) :
    regularizedGaussHGFun a b (-n) ζ =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / ((n + 1)! : ℂ) *
        ζ ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) ζ := by
  have hLsum := hasSum_regularizedGaussHGFun a b (-n) hζ
  have hRsum := ((hasSum_regularizedGaussHGFun (a + n + 1) (b + n + 1) (n + 2) hζ).mul_left
    ((ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b * ζ ^ (n + 1)))
  have hzero : ∑ k ∈ Finset.range (n + 1),
      (regularizedGaussHGFunSeries a b (-n)).coeff k * ζ ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hshift : -(n : ℂ) + (k : ℂ) = -((n - k : ℕ) : ℂ) := by rw [Nat.cast_sub hk_le]; ring
    rw [coeff_regularizedGaussHGFunSeries, hshift, Gamma_neg_nat_eq_zero]
    simp
  have hshiftSum : HasSum (fun m : ℕ =>
      (regularizedGaussHGFunSeries a b (-n)).coeff (m + (n + 1)) * ζ ^ (m + (n + 1)))
      (regularizedGaussHGFun a b (-n) ζ) := by
    simpa [hzero] using (hasSum_nat_add_iff' (n + 1)).2 hLsum
  have hn2 : (n : ℂ) + 2 = (((n + 1 : ℕ) : ℂ)) + 1 := by push_cast; ring
  have heqR :
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b * ζ ^ (n + 1) *
        regularizedGaussHGFun (a + n + 1) (b + n + 1) (n + 2) ζ =
        (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / ((n + 1)! : ℂ) *
          ζ ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) ζ := by
    rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hζ,
      hn2, Gamma_nat_eq_factorial (n + 1)]
    have hfac : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
  rw [← heqR]
  refine hshiftSum.unique (hRsum.congr_fun fun m => ?_)
  rw [coeff_regularizedGaussHGFunSeries_neg_natCast_add, pow_add]
  ring

/-- **Regularized Gauss function at a nonpositive integer third parameter** (DLMF 15.2.3_5):
`𝐅(a, b; -n; z) = ((a)_{n+1} (b)_{n+1} / (n + 1)!) z^{n+1} F(a + n + 1, b + n + 1; n + 2; z)`
for all `a`, `b`, `n`, and `z` (both sides vanish off `{z | 1 - z ∈ slitPlane}`). -/
theorem regularizedGaussHypergeometric_neg_nat (a b : ℂ) (n : ℕ) (z : ℂ) :
    regularizedGaussHypergeometric a b (-n) z =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / ((n + 1)! : ℂ) *
        z ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hL : AnalyticOnNhd ℂ (fun ζ => regularizedGaussHypergeometric a b (-n) ζ)
        {ζ | 1 - ζ ∈ slitPlane} := analyticOnNhd_regularizedGaussHypergeometric_arg a b (-n)
    have hR : AnalyticOnNhd ℂ (fun ζ =>
        (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / ((n + 1)! : ℂ) *
          ζ ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) ζ)
        {ζ | 1 - ζ ∈ slitPlane} :=
      ((analyticOnNhd_const.mul (analyticOnNhd_id.pow _)).mul
        (analyticOnNhd_gaussHypergeometric_arg (a + n + 1) (b + n + 1) (n + 2)))
    refine hL.eqOn_one_sub_slitPlane_of_eqOn_ball hR (fun ζ hζ => ?_) hz
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    dsimp only
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b (-n) hζ']
    exact regularizedGaussHGFun_neg_nat_ball a b n hζ'
  · simp [hz]

/-- Limit form of DLMF 15.2.3_5: `F(a, b; c; z) / Γ(c) → 𝐅(a, b; -n; z)` as `c → -n` along
`𝓝[≠] (-n)`, for all `a`, `b`, `z`, and `n`. -/
theorem tendsto_gaussHypergeometric_div_Gamma_neg_natCast (a b z : ℂ) (n : ℕ) :
    Tendsto (fun c => gaussHypergeometric a b c z / Gamma c) (𝓝[≠] (-(n : ℂ)))
      (𝓝 (regularizedGaussHypergeometric a b (-n) z)) := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hlim : Tendsto (fun c => regularizedGaussHypergeometric a b c z)
        (𝓝[≠] (-(n : ℂ))) (𝓝 (regularizedGaussHypergeometric a b (-n) z)) :=
      (isEulerContinuation_regularizedGaussHypergeometric.differentiable_c
        a b hz).continuous.continuousAt.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have hev : ∀ᶠ c in 𝓝[≠] (-(n : ℂ)),
        c ∈ Metric.ball (-(n : ℂ)) 1 \ {(-(n : ℂ))} :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)) self_mem_nhdsWithin
    filter_upwards [hev] with c ⟨hc_ball, hc_ne⟩
    rw [mem_singleton_iff] at hc_ne
    exact regularizedGaussHypergeometric_eq_gaussHypergeometric_div_Gamma a b
      (ne_neg_natCast_of_dist_lt_one hc_ball hc_ne) z
  · simp [hz]

/-- **Terminating regularized Gauss polynomial** (regularized form of DLMF 15.2.4): for
`m : ℕ` and `1 - z ∈ slitPlane`, `𝐅(-m, b; c; z)` equals its terminating binomial polynomial. -/
theorem regularizedGaussHypergeometric_neg_natCast_left (m : ℕ) (b c : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric (-m) b c z =
      ∑ k ∈ Finset.range (m + 1),
        (-1) ^ k * m.choose k * (ascPochhammer ℂ k).eval b / Gamma (c + k) * z ^ k := by
  have hL := analyticOnNhd_regularizedGaussHypergeometric_arg (-m) b c
  have hR : AnalyticOnNhd ℂ (fun ζ : ℂ => ∑ k ∈ Finset.range (m + 1),
      (-1) ^ k * m.choose k * (ascPochhammer ℂ k).eval b / Gamma (c + k) * ζ ^ k)
      {ζ | 1 - ζ ∈ slitPlane} :=
    (Finset.analyticOnNhd_fun_sum _ fun k _ => analyticOnNhd_const.mul (analyticOnNhd_id.pow k))
  refine hL.eqOn_one_sub_slitPlane_of_eqOn_ball hR (fun ζ hζ => ?_) hz
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  dsimp only
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun (-m) b c hζ',
    regularizedGaussHGFun_neg_natCast b c ζ m]

/-- **Terminating ordinary hypergeometric polynomial** (DLMF 15.2.4): Mathlib's
`₂F₁(-m, b; c; z)` equals the explicit terminating binomial sum at every complex `z` and for all
`b`, `c`. -/
theorem ordinaryHypergeometric_neg_natCast_left (m : ℕ) (b c z : ℂ) :
    ₂F₁ (-m : ℂ) b c z =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ k * (m.choose k : ℂ) * (ascPochhammer ℂ k).eval b /
          (ascPochhammer ℂ k).eval c * z ^ k := by
  rw [TauCeti.ordinaryHypergeometric_neg_nat_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [TauCeti.ascPochhammer_eval_neg_natCast, smul_eq_mul]
  field_simp [hfac]

/-- **Terminating Gauss polynomial** on the cut plane (DLMF 15.2.4): for `c ∉ {0, -1, -2, …}`
and `1 - z ∈ slitPlane`,
`F(-m, b; c; z) = ∑_{k ≤ m} (-1)^k C(m, k) (b)_k / (c)_k z^k = ₂F₁(-m, b; c; z)`. -/
theorem gaussHypergeometric_neg_natCast_left (m : ℕ) (b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric (-m) b c z = ₂F₁ (-m : ℂ) b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_neg_natCast_left m b c hz,
    ordinaryHypergeometric_neg_natCast_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hc k]
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc
  have hP := TauCeti.ascPochhammer_eval_ne_zero hc k
  field_simp [hGc, hP]

/-- **DLMF 15.2.5 (inner limit)** (Temme Remark 5.1): for `c ∉ {0, -1, -2, …}` and
`1 - z ∈ slitPlane`, `F(a, b; c; z) → ₂F₁(-m, b; c; z)` as `a → -m`. -/
theorem tendsto_gaussHypergeometric_neg_natCast_left (m : ℕ) (b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun a => gaussHypergeometric a b c z)
      (𝓝 (-m : ℂ)) (𝓝 (₂F₁ (-m : ℂ) b c z)) := by
  rw [← gaussHypergeometric_neg_natCast_left m b hc hz]
  simp only [gaussHypergeometric_def]
  have ha : AnalyticAt ℂ (fun a : ℂ => regularizedGaussHypergeometric a b c z) (-m : ℂ) :=
    analyticAt_id.regularizedGaussHypergeometric analyticAt_const analyticAt_const
      analyticAt_const hz
  exact ((continuousAt_const (y := Gamma c)).fun_mul ha.continuousAt).tendsto

/-- **DLMF 15.2.5 (outer limit)** (Temme Remark 5.1):
`₂F₁(-m, b; c; z) → ₂F₁(-m, b; -m - ℓ; z)` as `c → -(m + ℓ : ℕ)`, matching the iterated-limit
convention at `c = -m - ℓ`. -/
theorem tendsto_ordinaryHypergeometric_neg_natCast_sub (m ℓ : ℕ) (b z : ℂ) :
    Tendsto (fun c => ₂F₁ (-m : ℂ) b c z) (𝓝 (-((m + ℓ : ℕ) : ℂ)))
      (𝓝 (₂F₁ (-m : ℂ) b (-((m + ℓ : ℕ) : ℂ)) z)) := by
  simp_rw [ordinaryHypergeometric_neg_natCast_left]
  refine tendsto_finsetSum _ fun k hk => ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hne : (ascPochhammer ℂ k).eval (-((m + ℓ : ℕ) : ℂ)) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hj, hzero⟩
    have hj_eq : j = m + ℓ := by
      exact_mod_cast (by simpa using hzero : (j : ℂ) = ((m + ℓ : ℕ) : ℂ))
    omega
  exact ((continuousAt_const.div (ascPochhammer ℂ k).continuous.continuousAt hne).mul
    continuousAt_const).tendsto

private theorem regularizedGaussHypergeometric_sub_natCast_eq_zero (m ℓ : ℕ) (b : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric (-m) b (-m - ℓ) z = 0 := by
  have hcast : -(m : ℂ) - (ℓ : ℂ) = -((m + ℓ : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, regularizedGaussHypergeometric_neg_natCast_left m b _ hz]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpole : -((m + ℓ : ℕ) : ℂ) + (k : ℂ) = -((m + ℓ - k : ℕ) : ℂ) := by
    rw [Nat.cast_sub (hk_le.trans (Nat.le_add_right m ℓ))]; push_cast; ring
  rw [hpole, Gamma_neg_nat_eq_zero]
  simp

/-- **DLMF 15.2.6**: for `m, ℓ : ℕ`, `b, z : ℂ`, `a ↦ gaussHypergeometric a b (a - ℓ) z` has
a finite limit as `a → -m` along `𝓝[≠] (-m : ℂ)`, given by
`(-1)^(m + ℓ) / (m + ℓ)!` times
`deriv (fun a => regularizedGaussHypergeometric a b (a - ℓ) z) (-m)`. -/
theorem tendsto_gaussHypergeometric_sub_natCast (m ℓ : ℕ) (b z : ℂ) :
    Tendsto (fun a => gaussHypergeometric a b (a - ℓ) z) (𝓝[≠] (-m : ℂ))
      (𝓝 ((-1 : ℂ) ^ (m + ℓ) / ((m + ℓ)! : ℂ) *
        deriv (fun a => regularizedGaussHypergeometric a b (a - ℓ) z) (-m))) := by
  by_cases hz : 1 - z ∈ slitPlane
  · let f : ℂ → ℂ := fun a => regularizedGaussHypergeometric a b (a - ℓ) z
    have hf_diff : DifferentiableAt ℂ f (-m : ℂ) :=
      DifferentiableAt.regularizedGaussHypergeometric differentiableAt_id (differentiableAt_const _)
        (differentiableAt_id.sub_const _) (differentiableAt_const _) hz
    have hslope : Tendsto (fun a => f a / (a + m)) (𝓝[≠] (-m : ℂ)) (𝓝 (deriv f (-m : ℂ))) := by
      convert hf_diff.hasDerivAt.tendsto_slope using 1
      ext a
      dsimp only [f]
      rw [slope_def_field, regularizedGaussHypergeometric_sub_natCast_eq_zero m ℓ b hz,
        sub_zero, sub_neg_eq_add]
    have hsub : Tendsto (fun a : ℂ => a - ℓ)
        (𝓝[≠] (-(m : ℂ))) (𝓝[≠] (-((m + ℓ : ℕ) : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun a ha => ?_⟩
      · have hcast : -(m : ℂ) - (ℓ : ℂ) = -((m + ℓ : ℕ) : ℂ) := by push_cast; ring
        have hcont : ContinuousAt (fun a : ℂ => a - ℓ) (-(m : ℂ)) := by fun_prop
        simpa [hcast] using hcont.mono_left nhdsWithin_le_nhds
      · simp only [mem_compl_iff, mem_singleton_iff] at ha ⊢
        exact fun heq => ha (by push_cast at heq ⊢; linear_combination heq)
    have hlimΓ := (tendsto_Gamma_add_add_one_div_ascPochhammer (m + ℓ)).comp hsub
    refine (hlimΓ.mul hslope).congr' ?_
    have hev : ∀ᶠ a in 𝓝[≠] (-(m : ℂ)), a ∈ Metric.ball (-(m : ℂ)) 1 \ {(-(m : ℂ))} :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)) self_mem_nhdsWithin
    filter_upwards [hev] with a ⟨ha_ball, ha_ne⟩
    rw [mem_singleton_iff] at ha_ne
    have hdiff : a - (ℓ : ℂ) - -((m + ℓ : ℕ) : ℂ) = a - -(m : ℂ) := by push_cast; ring
    have ha_ball' : a - (ℓ : ℂ) ∈ Metric.ball (-((m + ℓ : ℕ) : ℂ)) 1 := by
      rwa [Metric.mem_ball, dist_eq_norm, hdiff, ← dist_eq_norm, ← Metric.mem_ball]
    have ha_ne' : a - (ℓ : ℂ) ≠ -((m + ℓ : ℕ) : ℂ) :=
      fun h => ha_ne (by push_cast at h ⊢; linear_combination h)
    have h1 : a - (ℓ : ℂ) + ((m + ℓ : ℕ) : ℂ) = a + m := by push_cast; ring
    have hΓeq := add_mul_Gamma_eq_div_ascPochhammer ha_ball' ha_ne'
    rw [h1] at hΓeq
    have ham : a + m ≠ 0 := fun h => ha_ne (eq_neg_of_add_eq_zero_left h)
    dsimp only [Function.comp_def, f]
    rw [h1, ← hΓeq, gaussHypergeometric_def]
    field_simp [ham]
  · simp [hz]

/-! ### Symmetry, origin values, and conjugation -/

/-- Symmetry in the upper parameters: `𝐅(a, b; c; z) = 𝐅(b, a; c; z)`. -/
theorem regularizedGaussHypergeometric_comm (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHypergeometric b a c z := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hL := analyticOnNhd_regularizedGaussHypergeometric_arg a b c
    have hR := analyticOnNhd_regularizedGaussHypergeometric_arg b a c
    refine hL.eqOn_one_sub_slitPlane_of_eqOn_ball hR (fun ζ hζ => ?_) hz
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hζ',
      regularizedGaussHypergeometric_eq_regularizedGaussHGFun b a c hζ',
      regularizedGaussHGFun_symm a b c]
  · simp [hz]

/-- Symmetry in the upper parameters: `F(a, b; c; z) = F(b, a; c; z)`. -/
theorem gaussHypergeometric_comm (a b c z : ℂ) :
    gaussHypergeometric a b c z = gaussHypergeometric b a c z := by
  rw [gaussHypergeometric_def, gaussHypergeometric_def, regularizedGaussHypergeometric_comm]

/-- At `z = 0`, `𝐅(a, b; c; 0) = (Γ(c))⁻¹` for all complex parameters `a`, `b`, `c`. -/
@[simp]
theorem regularizedGaussHypergeometric_zero (a b c : ℂ) :
    regularizedGaussHypergeometric a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (by simp),
    regularizedGaussHGFun_zero]

/-- At `z = 0`, `F(a, b; c; 0) = 1` when `c ∉ {0, -1, -2, …}`. -/
@[simp]
theorem gaussHypergeometric_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    gaussHypergeometric a b c 0 = 1 := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_zero,
    mul_inv_cancel₀ (Gamma_ne_zero hc)]

/-- With first upper parameter `0`, `𝐅(0, b; c; z) = (Γ(c))⁻¹` throughout
`{z | 1 - z ∈ slitPlane}`. -/
@[simp]
theorem regularizedGaussHypergeometric_zero_left (b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric 0 b c z = (Gamma c)⁻¹ := by
  refine (analyticOnNhd_regularizedGaussHypergeometric_arg 0 b
    c).eqOn_one_sub_slitPlane_of_eqOn_ball analyticOnNhd_const (fun ζ hζ => ?_) hz
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  dsimp only
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun 0 b c hζ',
    regularizedGaussHGFun_zero_left]

/-- With second upper parameter `0`, `𝐅(a, 0; c; z) = (Γ(c))⁻¹` throughout
`{z | 1 - z ∈ slitPlane}`. -/
@[simp]
theorem regularizedGaussHypergeometric_zero_right (a c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a 0 c z = (Gamma c)⁻¹ := by
  rw [regularizedGaussHypergeometric_comm, regularizedGaussHypergeometric_zero_left a c hz]

/-- With first upper parameter `0`, `F(0, b; c; z) = 1` for `c ∉ {0, -1, -2, …}` and
`1 - z ∈ slitPlane`. -/
@[simp]
theorem gaussHypergeometric_zero_left (b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric 0 b c z = 1 := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_zero_left b c hz,
    mul_inv_cancel₀ (Gamma_ne_zero hc)]

/-- With second upper parameter `0`, `F(a, 0; c; z) = 1` for `c ∉ {0, -1, -2, …}` and
`1 - z ∈ slitPlane`. -/
@[simp]
theorem gaussHypergeometric_zero_right (a : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric a 0 c z = 1 := by
  rw [gaussHypergeometric_comm, gaussHypergeometric_zero_left a hc hz]

private theorem regularizedGaussHGFun_conj (a b c z : ℂ) :
    regularizedGaussHGFun (conj a) (conj b) (conj c) (conj z) =
      conj (regularizedGaussHGFun a b c z) := by
  have heval (n : ℕ) (w : ℂ) :
      (ascPochhammer ℂ n).eval (conj w) = conj ((ascPochhammer ℂ n).eval w) := by
    rw [TauCeti.ascPochhammer_eval_eq_prod_range, TauCeti.ascPochhammer_eval_eq_prod_range,
      map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp
  rw [regularizedGaussHGFun_eq_tsum_coeff_mul_pow, regularizedGaussHGFun_eq_tsum_coeff_mul_pow,
    Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [coeff_regularizedGaussHGFunSeries, map_mul, map_div₀, map_natCast, map_pow, heval]
  have hconj_add : conj c + (n : ℂ) = conj (c + n) := by simp
  rw [hconj_add, Gamma_conj]

/-- **Conjugation symmetry**: `𝐅(ā, b̄; c̄; z̄) = conj 𝐅(a, b; c; z)` for all complex `a`,
`b`, `c`, `z`. -/
theorem regularizedGaussHypergeometric_conj (a b c z : ℂ) :
    regularizedGaussHypergeometric (conj a) (conj b) (conj c) (conj z) =
      conj (regularizedGaussHypergeometric a b c z) := by
  have hconj_slit (w : ℂ) : 1 - conj w ∈ slitPlane ↔ 1 - w ∈ slitPlane := by
    have heq : 1 - conj w = conj (1 - w) := by simp
    rw [heq]
    exact conj_mem_slitPlane
  by_cases hz : 1 - z ∈ slitPlane
  · let g₁ : ℂ → ℂ :=
      conj ∘ regularizedGaussHypergeometric (conj a) (conj b) (conj c) ∘ conj
    have hg₁ : DifferentiableOn ℂ g₁ {ζ | 1 - ζ ∈ slitPlane} := fun ζ hζ =>
      (differentiableAt_conj_conj_iff.mpr
        ((analyticOnNhd_regularizedGaussHypergeometric_arg (conj a) (conj b) (conj c) (conj ζ)
          ((hconj_slit ζ).mpr hζ)).differentiableAt)).differentiableWithinAt
    have hg₂ : DifferentiableOn ℂ (regularizedGaussHypergeometric a b c)
        {ζ | 1 - ζ ∈ slitPlane} :=
      differentiableOn_regularizedGaussHypergeometric_arg a b c
    have heq := hg₁.eqOn_one_sub_slitPlane_of_eqOn_ball hg₂ (fun ζ hζ => by
      have hζ' : ‖ζ‖ < 1 := by simpa using hζ
      dsimp only [g₁, Function.comp_def]
      rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (by simpa using hζ'),
        regularizedGaussHGFun_conj, Complex.conj_conj,
        regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hζ']) hz
    calc regularizedGaussHypergeometric (conj a) (conj b) (conj c) (conj z)
        = conj (g₁ z) := by simp [g₁]
      _ = conj (regularizedGaussHypergeometric a b c z) := congrArg conj heq
  · have hz' : 1 - conj z ∉ slitPlane := fun h => hz ((hconj_slit z).mp h)
    simp [hz, hz']

/-- **Conjugation symmetry** of `F`: `F(ā, b̄; c̄; z̄) = conj F(a, b; c; z)` for all complex
`a`, `b`, `c`, `z`. -/
theorem gaussHypergeometric_conj (a b c z : ℂ) :
    gaussHypergeometric (conj a) (conj b) (conj c) (conj z) =
      conj (gaussHypergeometric a b c z) := by
  rw [gaussHypergeometric_def, gaussHypergeometric_def, Gamma_conj,
    regularizedGaussHypergeometric_conj, map_mul]


/-- For real parameters `a`, `b`, `c` and real argument `x`, `𝐅(a, b; c; x)` is real. -/
@[simp]
theorem regularizedGaussHypergeometric_ofReal_im (a b c x : ℝ) :
    (regularizedGaussHypergeometric a b c x).im = 0 := by
  rw [← conj_eq_iff_im]
  simpa using (regularizedGaussHypergeometric_conj a b c x).symm

/-- For real parameters `a`, `b`, `c` and real argument `x`, `F(a, b; c; x)` is real. -/
@[simp]
theorem gaussHypergeometric_ofReal_im (a b c x : ℝ) :
    (gaussHypergeometric a b c x).im = 0 := by
  rw [← conj_eq_iff_im]
  simpa using (gaussHypergeometric_conj a b c x).symm

end Complex
