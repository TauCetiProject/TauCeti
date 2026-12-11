/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.Filter.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.QuadraticTransformation
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Values of the Gauss function at `1/2` from quadratic transformations

Gauss's second summation theorem and Bailey's theorem evaluate the Gauss series at `z = 1/2`
(DLMF 15.4.28 and 15.4.30):

`F(a, b; (a + b + 1)/2; 1/2) = √π Γ((a + b + 1)/2) / (Γ((a + 1)/2) Γ((b + 1)/2))`,
`F(a, 1 − a; c; 1/2) = 2^{1−c} √π Γ(c) / (Γ((a + c)/2) Γ((c − a + 1)/2))`.

The quadratic transformations DLMF 15.8.18 and 15.8.20, which main proves as identities of germs
at `0` (`TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq`,
`TauCeti.ordinaryHypergeometric_quadratic_15_8_20_eventuallyEq`), are first extended by the
identity theorem to the real interval `{x < 1/2, 4x(1 − x) > −1}`, on which `|x| < 1` and
`|4x(1 − x)| < 1`. As `x → 1/2⁻` the argument `4x(1 − x)` tends to `1` from inside the unit disk
and the parameters satisfy `c − a − b = 1/2`, so Gauss's summation theorem in its Abel-limit form
(`Complex.tendsto_regularizedGaussHGFun_nhdsWithin_ball_one`) gives the value.

The statements are for Mathlib's series `₂F₁`; on the unit disk it agrees with the principal
branch of the Gauss function.

## Main results

* `Complex.ordinaryHypergeometric_four_mul_mul_one_sub`,
  `Complex.ordinaryHypergeometric_self_one_sub`: DLMF 15.8.18 and 15.8.20 on the real interval;
* `Complex.tendsto_ordinaryHypergeometric_four_mul_mul_one_sub`: the limit as `x → 1/2⁻`;
* `Complex.ordinaryHypergeometric_half`: DLMF 15.4.28 (Gauss's second theorem);
* `Complex.ordinaryHypergeometric_one_sub_half`: DLMF 15.4.30 (Bailey's theorem).

## References

* NIST *Digital Library of Mathematical Functions*, 15.4.28 and 15.4.30, <https://dlmf.nist.gov/15.4>.
* D. Duverney, *Number Theory*, World Scientific, 2010, (4.52) and (4.58), pp. 121–122.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
  `DLMF/Hypergeometric/Elementary/AlgebraicValues.lean`.
-/

public section

open Filter Set
open scoped Topology Real

namespace Complex

/-- The real interval `{x < 1/2, 4x(1 − x) > −1}`, on which the quadratic transformations hold,
is open and order-connected, contains `0`, and on it `|x| < 1` and `|4x(1 − x)| < 1`. -/
private theorem quadraticInterval_props :
    IsOpen {x : ℝ | -1 < 4 * x * (1 - x) ∧ x < 1 / 2} ∧
      IsPreconnected {x : ℝ | -1 < 4 * x * (1 - x) ∧ x < 1 / 2} ∧
      (0 : ℝ) ∈ {x : ℝ | -1 < 4 * x * (1 - x) ∧ x < 1 / 2} ∧
      ∀ x : ℝ, -1 < 4 * x * (1 - x) → x < 1 / 2 →
        ‖(x : ℂ)‖ < 1 ∧ ‖4 * (x : ℂ) * (1 - x)‖ < 1 := by
  refine ⟨(isOpen_lt (continuous_const : Continuous fun _ : ℝ => (-1 : ℝ))
    (by fun_prop : Continuous fun x : ℝ => 4 * x * (1 - x))).inter
    (isOpen_lt continuous_id continuous_const),
    Set.OrdConnected.isPreconnected ⟨fun p hp q hq t ht => ?_⟩,
    ⟨by norm_num, by norm_num⟩, fun x h₁ h₂ => ⟨?_, ?_⟩⟩
  · exact ⟨by nlinarith [ht.1, ht.2, hp.1, hq.2], lt_of_le_of_lt ht.2 hq.2⟩
  · rw [norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith
  · rw [show 4 * (x : ℂ) * (1 - x) = ((4 * x * (1 - x) : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;>
      nlinarith [sq_nonneg (1 - 2 * x), sq_pos_of_pos (by linarith : (0 : ℝ) < 1 - 2 * x)]

/-- DLMF 15.8.18 on the real interval `{x < 1/2, 4x(1 − x) > −1}`:
`F(a, b; a + b + 1/2; 4x(1 − x)) = F(2a, 2b; a + b + 1/2; x)`. -/
theorem ordinaryHypergeometric_four_mul_mul_one_sub {a b : ℂ}
    (hc : ∀ k : ℕ, (k : ℂ) ≠ -(a + b + 1 / 2)) {x : ℝ} (hx₀ : -1 < 4 * x * (1 - x))
    (hx₁ : x < 1 / 2) :
    ₂F₁ a b (a + b + 1 / 2) (4 * (x : ℂ) * (1 - x)) =
      ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) (x : ℂ) := by
  obtain ⟨-, hpre, h0, hnorm⟩ := quadraticInterval_props
  have hf : AnalyticOnNhd ℝ (fun t : ℝ => ₂F₁ a b (a + b + 1 / 2) (4 * (t : ℂ) * (1 - t)))
      {x : ℝ | -1 < 4 * x * (1 - x) ∧ x < 1 / 2} := fun t ht =>
    ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (a + b + 1 / 2) _
      (mem_ball_zero_iff.2 (hnorm t ht.1 ht.2).2)).comp
        (f := fun w : ℂ => 4 * w * (1 - w)) (by fun_prop)).restrictScalars.comp
      (ofRealCLM.analyticAt t)
  have hg : AnalyticOnNhd ℝ (fun t : ℝ => ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) (t : ℂ))
      {x : ℝ | -1 < 4 * x * (1 - x) ∧ x < 1 / 2} := fun t ht =>
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (2 * a) (2 * b) (a + b + 1 / 2) _
      (mem_ball_zero_iff.2 (hnorm t ht.1 ht.2).1)).restrictScalars.comp (ofRealCLM.analyticAt t)
  have hgerm := (TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq hc).comp_tendsto
    (by simpa using (continuous_ofReal.tendsto 0 : Tendsto ofReal (𝓝 0) (𝓝 ((0 : ℝ) : ℂ))))
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hpre h0 hgerm ⟨hx₀, hx₁⟩

/-- DLMF 15.8.20 on the real interval `{x < 1/2, 4x(1 − x) > −1}`:
`F(a, 1 − a; c; x) = (1 − x)^{c−1} F(c/2 − a/2, c/2 + a/2 − 1/2; c; 4x(1 − x))`. -/
theorem ordinaryHypergeometric_self_one_sub {a c : ℂ} (hc : ∀ k : ℕ, (k : ℂ) ≠ -c) {x : ℝ}
    (hx₀ : -1 < 4 * x * (1 - x)) (hx₁ : x < 1 / 2) :
    ₂F₁ a (1 - a) c (x : ℂ) = (1 - (x : ℂ)) ^ (c - 1) *
      ₂F₁ (c / 2 - a / 2) (c / 2 + a / 2 - 1 / 2) c (4 * (x : ℂ) * (1 - x)) := by
  obtain ⟨-, hpre, h0, hnorm⟩ := quadraticInterval_props
  have hf : AnalyticOnNhd ℝ (fun t : ℝ => ₂F₁ a (1 - a) c (t : ℂ))
      {x : ℝ | -1 < 4 * x * (1 - x) ∧ x < 1 / 2} := fun t ht =>
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (1 - a) c _
      (mem_ball_zero_iff.2 (hnorm t ht.1 ht.2).1)).restrictScalars.comp (ofRealCLM.analyticAt t)
  have hg : AnalyticOnNhd ℝ (fun t : ℝ => (1 - (t : ℂ)) ^ (c - 1) *
      ₂F₁ (c / 2 - a / 2) (c / 2 + a / 2 - 1 / 2) c (4 * (t : ℂ) * (1 - t)))
      {x : ℝ | -1 < 4 * x * (1 - x) ∧ x < 1 / 2} := fun t ht => by
    have hslit : 1 - (t : ℂ) ∈ slitPlane := by
      rw [show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.2 (by linarith [ht.2])
    have hp : AnalyticAt ℂ (fun w : ℂ => (1 - w) ^ (c - 1)) (t : ℂ) :=
      (analyticAt_const.sub analyticAt_id).cpow analyticAt_const hslit
    have hF := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (c / 2 - a / 2)
      (c / 2 + a / 2 - 1 / 2) c _ (mem_ball_zero_iff.2 (hnorm t ht.1 ht.2).2)).comp
        (f := fun w : ℂ => 4 * w * (1 - w)) (by fun_prop)
    exact (hp.mul hF).restrictScalars.comp (ofRealCLM.analyticAt t)
  have hgerm :=
    (TauCeti.ordinaryHypergeometric_quadratic_15_8_20_eventuallyEq (a := a) hc).comp_tendsto
    (by simpa using (continuous_ofReal.tendsto 0 : Tendsto ofReal (𝓝 0) (𝓝 ((0 : ℝ) : ℂ))))
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hpre h0 hgerm ⟨hx₀, hx₁⟩

/-- As `x → 1/2⁻` along the reals, `F(a, b; c; 4x(1 − x))` tends to Gauss's value
`Γ(c) Γ(c − a − b) / (Γ(c − a) Γ(c − b))` of `F(a, b; c; 1)`, when `c ∉ {0, −1, −2, …}` and
`Re(c − a − b) > 0`. -/
theorem tendsto_ordinaryHypergeometric_four_mul_mul_one_sub {a b c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (h : 0 < (c - a - b).re) :
    Tendsto (fun x : ℝ => ₂F₁ a b c (4 * (x : ℂ) * (1 - x))) (𝓝[<] (1 / 2))
      (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
  have hmap : Tendsto (fun x : ℝ => 4 * (x : ℂ) * (1 - x)) (𝓝[<] (1 / 2))
      (𝓝[Metric.ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous fun x : ℝ => 4 * (x : ℂ) * (1 - x) := by fun_prop
      have := (hcont.tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Iio (1 / 2 : ℝ)))
      convert this using 2
      push_cast
      norm_num
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
      exact mem_ball_zero_iff.2 (quadraticInterval_props.2.2.2 x (by nlinarith [hx.1, hx.2])
        hx.2).2
  have hlim := ((tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := a) (b := b) (c := c)
    (by simp only [sub_re, add_re] at h ⊢; linarith)).comp hmap).const_mul (Gamma c)
  rw [← mul_div_assoc] at hlim
  refine hlim.congr fun x => ?_
  exact Gamma_mul_regularizedGaussHGFun hc

/-- **Gauss's second summation theorem** (DLMF 15.4.28): for `(a + b + 1)/2 ∉ {0, −1, −2, …}`,
`F(a, b; (a + b + 1)/2; 1/2) = √π Γ((a + b + 1)/2) / (Γ((a + 1)/2) Γ((b + 1)/2))`. -/
theorem ordinaryHypergeometric_half {a b : ℂ} (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -k) :
    ₂F₁ a b ((a + b + 1) / 2) (1 / 2) =
      √π * Gamma ((a + b + 1) / 2) / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) := by
  have hc' : ∀ k : ℕ, (k : ℂ) ≠ -(a / 2 + b / 2 + 1 / 2) := fun k hk =>
    hc k (by linear_combination hk)
  have hL : Tendsto (fun x : ℝ => ₂F₁ a b ((a + b + 1) / 2) (x : ℂ)) (𝓝[<] (1 / 2))
      (𝓝 (₂F₁ a b ((a + b + 1) / 2) (1 / 2))) := by
    have hc0 := ((continuous_ofReal.tendsto (1 / 2 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Iio (1 / 2 : ℝ))))
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at hc0
    exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b ((a + b + 1) / 2) (1 / 2)
      (by simp; norm_num)).continuousAt.tendsto.comp hc0
  have hR := tendsto_ordinaryHypergeometric_four_mul_mul_one_sub (a := a / 2) (b := b / 2) hc
    (by rw [show (a + b + 1) / 2 - a / 2 - b / 2 = 1 / 2 by ring]; norm_num)
  have heq : (fun x : ℝ => ₂F₁ (a / 2) (b / 2) ((a + b + 1) / 2) (4 * (x : ℂ) * (1 - x)))
      =ᶠ[𝓝[<] (1 / 2)]
      fun x : ℝ => ₂F₁ a b ((a + b + 1) / 2) (x : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    have h := ordinaryHypergeometric_four_mul_mul_one_sub hc' (x := x) (by nlinarith [hx.1, hx.2])
      hx.2
    rwa [show a / 2 + b / 2 + 1 / 2 = (a + b + 1) / 2 by ring, show 2 * (a / 2) = a by ring,
      show 2 * (b / 2) = b by ring] at h
  rw [tendsto_nhds_unique hL (hR.congr' heq), show (a + b + 1) / 2 - a / 2 - b / 2 = 1 / 2 by ring,
    show (a + b + 1) / 2 - a / 2 = (b + 1) / 2 by ring,
    show (a + b + 1) / 2 - b / 2 = (a + 1) / 2 by ring, Gamma_one_half_eq_sqrt]
  ring

/-- **Bailey's summation theorem** (DLMF 15.4.30): for `c ∉ {0, −1, −2, …}`,
`F(a, 1 − a; c; 1/2) = 2^{1−c} √π Γ(c) / (Γ((a + c)/2) Γ((c − a + 1)/2))`. -/
theorem ordinaryHypergeometric_one_sub_half {a c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    ₂F₁ a (1 - a) c (1 / 2) =
      2 ^ (1 - c) * √π * Gamma c / (Gamma ((a + c) / 2) * Gamma ((c - a + 1) / 2)) := by
  have hc' : ∀ k : ℕ, (k : ℂ) ≠ -c := fun k hk => hc k (by linear_combination hk)
  have hc0 := ((continuous_ofReal.tendsto (1 / 2 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Iio (1 / 2 : ℝ))))
  rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at hc0
  have hL : Tendsto (fun x : ℝ => ₂F₁ a (1 - a) c (x : ℂ)) (𝓝[<] (1 / 2))
      (𝓝 (₂F₁ a (1 - a) c (1 / 2))) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (1 - a) c (1 / 2)
      (by simp; norm_num)).continuousAt.tendsto.comp hc0
  have hp : Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ (c - 1)) (𝓝[<] (1 / 2))
      (𝓝 ((1 - 1 / 2) ^ (c - 1))) :=
    (((continuous_const.sub continuous_id).continuousAt.tendsto.comp hc0).cpow tendsto_const_nhds
      (by norm_num [slitPlane]))
  have hR := hp.mul (tendsto_ordinaryHypergeometric_four_mul_mul_one_sub
    (a := c / 2 - a / 2) (b := c / 2 + a / 2 - 1 / 2) hc
    (by rw [show c - (c / 2 - a / 2) - (c / 2 + a / 2 - 1 / 2) = 1 / 2 by ring]; norm_num))
  have heq : (fun x : ℝ => (1 - (x : ℂ)) ^ (c - 1) *
      ₂F₁ (c / 2 - a / 2) (c / 2 + a / 2 - 1 / 2) c (4 * (x : ℂ) * (1 - x))) =ᶠ[𝓝[<] (1 / 2)]
      fun x : ℝ => ₂F₁ a (1 - a) c (x : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    exact (ordinaryHypergeometric_self_one_sub hc' (by nlinarith [hx.1, hx.2]) hx.2).symm
  have h2 : ((1 : ℂ) - 1 / 2) ^ (c - 1) = 2 ^ (1 - c) := by
    have harg : (2 : ℂ).arg ≠ π := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_pos.ne
    rw [show (1 : ℂ) - 1 / 2 = 2⁻¹ by norm_num, inv_cpow _ _ harg, ← cpow_neg, neg_sub]
  rw [tendsto_nhds_unique hL (hR.congr' heq), h2,
    show c - (c / 2 - a / 2) - (c / 2 + a / 2 - 1 / 2) = 1 / 2 by ring,
    show c - (c / 2 - a / 2) = (a + c) / 2 by ring,
    show c - (c / 2 + a / 2 - 1 / 2) = (c - a + 1) / 2 by ring, Gamma_one_half_eq_sqrt]
  ring

end Complex
