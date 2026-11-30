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
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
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
  (`Complex.regularizedGaussHypergeometric_neg_nat`), the limit
  `F / Γ(c) → 𝐅(a, b; -n; z)`, and the simple-pole residue limit
  `(c + n) F(a, b; c; z) → (-1)^n / n! · 𝐅(a, b; -n; z)`;
* terminating binomial polynomials at `a = -m` (DLMF 15.2.4), the iterated limit at `c = -m - ℓ`
  (DLMF 15.2.5), and the limit-existence step toward DLMF 15.2.6 (`a → -m` of `F(a, b; a - ℓ; z)`);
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

/-- As a function of `c`, `F(a, b; c; z)` has at most simple poles at the nonpositive integers:
`(c + n) F(a, b; c; z) → (-1)^n / n! · 𝐅(a, b; -n; z)` as `c → -n` along `𝓝[≠] (-n)`. -/
theorem tendsto_add_mul_gaussHypergeometric_neg_natCast (a b z : ℂ) (n : ℕ) :
    Tendsto (fun c => (c + n) * gaussHypergeometric a b c z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / (n ! : ℂ) *
        regularizedGaussHypergeometric a b (-n) z)) := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hlimF : Tendsto (fun c => regularizedGaussHypergeometric a b c z)
        (𝓝[≠] (-(n : ℂ))) (𝓝 (regularizedGaussHypergeometric a b (-n) z)) :=
      (isEulerContinuation_regularizedGaussHypergeometric.differentiable_c
        a b hz).continuous.continuousAt.mono_left nhdsWithin_le_nhds
    refine ((tendsto_add_natCast_mul_Gamma n).mul hlimF).congr fun c => ?_
    rw [gaussHypergeometric_def, mul_assoc]
  · simp [hz]

/-! ### Agreement with the hypergeometric series and polynomial cases -/

/-- **Unit-disk series** (DLMF 15.2.2): `Complex.regularizedGaussHypergeometric` agrees with
Mathlib's `Complex.regularizedGaussHGFun` on `‖z‖ < 1`, for all complex `a`, `b`, `c`. -/
theorem regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHGFun a b c z := by
  have hz_cut : 1 - z ∈ slitPlane := one_sub_mem_slitPlane_of_norm_lt_one hz
  have hreg := isEulerContinuation_regularizedGaussHypergeometric
  refine congr_fun₂ (TauCeti.eq_of_differentiable₂_of_eqOn_wedge 0 0
    (fun c' => hreg.differentiable_b a c' hz_cut)
    (fun c' => Differentiable.regularizedGaussHGFun (differentiable_const _) differentiable_id
      (differentiable_const _) (differentiable_const _) fun _ => hz)
    (fun b' => hreg.differentiable_c a b' hz_cut)
    (fun b' => Differentiable.regularizedGaussHGFun (differentiable_const _)
      (differentiable_const _) differentiable_id (differentiable_const _) fun _ => hz)
    (fun {b' c'} hb' hbc' => ?_)) b c
  have hbc'' : b'.re < c'.re := by simpa using hbc'
  dsimp only [id_eq]
  rw [hreg.eq_eulerIntegral a hz_cut hb' hbc'',
    regularizedGaussHGFun_eq_eulerIntegral a hb' hbc'' hz]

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

private theorem regularizedGaussHGFun_neg_natCast_lower_ball (a b : ℂ) (n : ℕ) {ζ : ℂ}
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
        {ζ | 1 - ζ ∈ slitPlane} := analyticOnNhd_regularizedGaussHypergeometric_z a b (-n)
    have hR : AnalyticOnNhd ℂ (fun ζ =>
        (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / ((n + 1)! : ℂ) *
          ζ ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) ζ)
        {ζ | 1 - ζ ∈ slitPlane} :=
      ((analyticOnNhd_const.mul (analyticOnNhd_id.pow _)).mul
        (analyticOnNhd_gaussHypergeometric_z (a + n + 1) (b + n + 1) (n + 2)))
    refine hL.eqOn_one_sub_slitPlane_of_eqOn_ball hR (fun ζ hζ => ?_) hz
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    dsimp only
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b (-n) hζ']
    exact regularizedGaussHGFun_neg_natCast_lower_ball a b n hζ'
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
    filter_upwards [eventually_ne_neg_natCast_nhdsWithin_neg_natCast n] with c hc
    exact regularizedGaussHypergeometric_eq_gaussHypergeometric_div_Gamma a b hc z
  · simp [hz]

/-- **Terminating regularized Gauss polynomial** (regularized form of DLMF 15.2.4): for
`m : ℕ` and `1 - z ∈ slitPlane`, `𝐅(-m, b; c; z)` equals its terminating binomial polynomial. -/
theorem regularizedGaussHypergeometric_neg_natCast_left (m : ℕ) (b c : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric (-m) b c z =
      ∑ k ∈ Finset.range (m + 1),
        (-1) ^ k * m.choose k * (ascPochhammer ℂ k).eval b / Gamma (c + k) * z ^ k := by
  have hL := analyticOnNhd_regularizedGaussHypergeometric_z (-m) b c
  have hR : AnalyticOnNhd ℂ (fun ζ : ℂ => ∑ k ∈ Finset.range (m + 1),
      (-1) ^ k * m.choose k * (ascPochhammer ℂ k).eval b / Gamma (c + k) * ζ ^ k)
      {ζ | 1 - ζ ∈ slitPlane} :=
    (Finset.analyticOnNhd_fun_sum _ fun k _ => analyticOnNhd_const.mul (analyticOnNhd_id.pow k))
  refine hL.eqOn_one_sub_slitPlane_of_eqOn_ball hR (fun ζ hζ => ?_) hz
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  dsimp only
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun (-m) b c hζ',
    regularizedGaussHGFun_neg_natCast b c ζ m]

/-- **Terminating Gauss polynomial** on the cut plane (DLMF 15.2.4): for `c ∉ {0, -1, -2, …}`
and `1 - z ∈ slitPlane`,
`F(-m, b; c; z) = ∑_{k ≤ m} (-1)^k C(m, k) (b)_k / (c)_k z^k = ₂F₁(-m, b; c; z)`. -/
theorem gaussHypergeometric_neg_natCast_left (m : ℕ) (b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric (-m) b c z = ₂F₁ (-m : ℂ) b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_neg_natCast_left m b c hz,
    TauCeti.ordinaryHypergeometric_neg_natCast_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hc k, smul_eq_mul]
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

/-- **Limit-existence step toward DLMF 15.2.6**: for `m, ℓ : ℕ`, `b, z : ℂ`,
`a ↦ gaussHypergeometric a b (a - ℓ) z` has a finite limit as `a → -m` along
`𝓝[≠] (-m : ℂ)`, given by `(-1)^(m + ℓ) / (m + ℓ)!` times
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
    have hlimΓ := (tendsto_add_natCast_mul_Gamma (m + ℓ)).comp hsub
    refine (hlimΓ.mul hslope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [mem_compl_iff, mem_singleton_iff] at ha
    have ham : a + m ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
    have h1 : a - (ℓ : ℂ) + ((m + ℓ : ℕ) : ℂ) = a + m := by push_cast; ring
    dsimp only [Function.comp_def, f]
    rw [h1, gaussHypergeometric_def]
    field_simp [ham]
  · simp [hz]

/-! ### Symmetry, origin values, and conjugation -/

/-- Symmetry in the upper parameters: `𝐅(a, b; c; z) = 𝐅(b, a; c; z)`. -/
theorem regularizedGaussHypergeometric_comm (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHypergeometric b a c z := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hL := analyticOnNhd_regularizedGaussHypergeometric_z a b c
    have hR := analyticOnNhd_regularizedGaussHypergeometric_z b a c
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
  refine (analyticOnNhd_regularizedGaussHypergeometric_z 0 b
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

/-- **Conjugation symmetry**: `𝐅(ā, b̄; c̄; z̄) = conj 𝐅(a, b; c; z)` for all complex `a`,
`b`, `c`, `z`. -/
theorem regularizedGaussHypergeometric_conj (a b c z : ℂ) :
    regularizedGaussHypergeometric (conj a) (conj b) (conj c) (conj z) =
      conj (regularizedGaussHypergeometric a b c z) := by
  by_cases hz : 1 - z ∈ slitPlane
  · let g₁ : ℂ → ℂ :=
      conj ∘ regularizedGaussHypergeometric (conj a) (conj b) (conj c) ∘ conj
    have hg₁ : DifferentiableOn ℂ g₁ {ζ | 1 - ζ ∈ slitPlane} := fun ζ hζ =>
      (differentiableAt_conj_conj_iff.mpr
        ((analyticOnNhd_regularizedGaussHypergeometric_z (conj a) (conj b) (conj c) (conj ζ)
          (one_sub_conj_mem_slitPlane.mpr hζ)).differentiableAt)).differentiableWithinAt
    have hg₂ : DifferentiableOn ℂ (regularizedGaussHypergeometric a b c)
        {ζ | 1 - ζ ∈ slitPlane} :=
      differentiableOn_regularizedGaussHypergeometric_z a b c
    have heq := hg₁.eqOn_one_sub_slitPlane_of_eqOn_ball hg₂ (fun ζ hζ => by
      have hζ' : ‖ζ‖ < 1 := by simpa using hζ
      dsimp only [g₁, Function.comp_def]
      rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (by simpa using hζ'),
        regularizedGaussHGFun_conj, Complex.conj_conj,
        regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hζ']) hz
    calc regularizedGaussHypergeometric (conj a) (conj b) (conj c) (conj z)
        = conj (g₁ z) := by simp [g₁]
      _ = conj (regularizedGaussHypergeometric a b c z) := congrArg conj heq
  · have hz' : 1 - conj z ∉ slitPlane := fun h => hz (one_sub_conj_mem_slitPlane.mp h)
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
