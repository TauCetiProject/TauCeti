/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Holomorphy
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Principal branch of the Gauss hypergeometric function via Euler's integral

This module constructs and characterizes the principal branch of Olver's regularized Gauss
hypergeometric function `Complex.regularizedGaussHypergeometric` (`𝐅(a, b; c; z)`, DLMF 15.2.2)
and the ordinary Gauss hypergeometric function `Complex.gaussHypergeometric`
(`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`, DLMF 15.2.1) for all complex parameters `a`, `b`, `c` and
all `z` in the principal cut plane `{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`).

A function `G : ℂ → ℂ → ℂ → ℂ → ℂ` satisfies `Complex.IsEulerContinuation G` if,
at every `z` with `1 - z ∈ Complex.slitPlane` and fixed remaining parameters, `G` is entire in `b`
and entire in `c`, and agrees with Euler's normalized integral `Complex.eulerIntegral` wherever
`0 < b.re < c.re`. Uniqueness (`Complex.IsEulerContinuation.eq`) follows from the identity theorem
applied first in `c` and then in `b`. Existence (`Complex.exists_isEulerContinuation`) is proved
by iterating the regularized contiguous shift relations (DLMF 15.5.15 in `c` and DLMF 15.5.16_5
in `b`) with fixed integer counts `(p, q)` on the open regions `R_{p,q}` where `-p < b.re`,
`p - q < (c - b).re`, and `1 - z ∈ slitPlane`; compatibility between different shift counts holds
on convex `(b, c)`-slices of `R_{p,q} ∩ R_{p',q'}` by the multivariable identity principle. This
simultaneously establishes joint four-variable holomorphy on
`ℂ × ℂ × ℂ × {z | 1 - z ∈ slitPlane}`.

On the open unit disk `‖z‖ < 1`, the principal branch agrees with
`Complex.regularizedGaussHGFun` for all complex parameters and with Mathlib's
`ordinaryHypergeometric` (`₂F₁`) whenever `c ∉ -ℕ`. It also satisfies the pole formula
`Complex.regularizedGaussHypergeometric_neg_nat` (DLMF 15.2.3_5) throughout the cut plane,
symmetry in `(a, b)`, and Schwarz reflection.

## Main results

* `Complex.IsEulerContinuation`, `Complex.IsEulerContinuation.eq`,
  `Complex.exists_isEulerContinuation`: characterization, uniqueness, and existence of the analytic
  continuation of Euler's integral in `(b, c)` on `{z | 1 - z ∈ slitPlane}`.
* `Complex.regularizedGaussHypergeometric`, `Complex.gaussHypergeometric`: the principal branches
  `𝐅(a, b; c; z)` and `F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`, totalized to `0` off the cut
  plane.
* `Complex.regularizedGaussHypergeometric_eq_eulerIntegral`: DLMF 15.6.1 for `0 < b.re < c.re`
  and `1 - z ∈ slitPlane`.
* `Complex.regularizedGaussHypergeometric_shift_c`,
  `Complex.regularizedGaussHypergeometric_shift_b`: regularized contiguous shift relations (DLMF
  15.5.15 and 15.5.16_5) for all parameters on the cut plane.
* `Complex.regularizedGaussHypergeometric_eq_regularizedGaussHGFun`,
  `Complex.gaussHypergeometric_eq_ordinaryHypergeometric`: identification with the hypergeometric
  power series on `‖z‖ < 1`.
* `Complex.regularizedGaussHypergeometric_neg_nat`,
  `Complex.tendsto_gaussHypergeometric_div_Gamma_neg_nat`: DLMF 15.2.3_5 on the cut plane and the
  limit `F(a, b; c; z) / Γ(c) → 𝐅(a, b; -n; z)` as `c → -n`.
* `Complex.analyticOnNhd_regularizedGaussHypergeometric`,
  `Complex.differentiableOn_regularizedGaussHypergeometric`,
  `Complex.analyticOnNhd_gaussHypergeometric`, `Complex.differentiableOn_gaussHypergeometric`:
  joint four-variable holomorphy and composition lemmas.
* `Complex.regularizedGaussHypergeometric_comm`, `Complex.gaussHypergeometric_comm`,
  `Complex.regularizedGaussHypergeometric_conj`, `Complex.gaussHypergeometric_conj`,
  `Complex.eqOn_regularizedGaussHypergeometric_of_eqOn`: symmetry, conjugation, and cut-plane
  uniqueness.

## References

* NIST Digital Library of Mathematical Functions, §15.2, §15.5 (equations 15.5.15, 15.5.16_5),
  and §15.6 (equation 15.6.1).
* N. N. Lebedev, *Special Functions and Their Applications*, §§9.1–9.4.
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5, §9.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Nat Topology

namespace Complex

/-! ### Continuation predicate and Euler integral identities -/

/-- A function `G : ℂ → ℂ → ℂ → ℂ → ℂ` continues Euler's integral if, for every
`z` in the principal cut plane `{z | 1 - z ∈ slitPlane}`, `G` is entire in `b` and entire in `c`
with the remaining arguments fixed, and agrees with `Complex.eulerIntegral` wherever
`0 < b.re < c.re`. -/
@[expose]
def IsEulerContinuation (G : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ fun b => G a b c z) ∧
  (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ fun c => G a b c z) ∧
  (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re →
    G a b c z = eulerIntegral a b c z)

/-- An `IsEulerContinuation` is entire in its second parameter `b` on the cut plane. -/
theorem IsEulerContinuation.differentiable_second {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : IsEulerContinuation G) (a c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    Differentiable ℂ fun b => G a b c z :=
  hG.1 a c z hz

/-- An `IsEulerContinuation` is entire in its third parameter `c` on the cut plane. -/
theorem IsEulerContinuation.differentiable_third {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : IsEulerContinuation G) (a b : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    Differentiable ℂ fun c => G a b c z :=
  hG.2.1 a b z hz

/-- An `IsEulerContinuation` agrees with `Complex.eulerIntegral` when `0 < b.re < c.re` and
`1 - z ∈ slitPlane`. -/
theorem IsEulerContinuation.eq_eulerIntegral {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : IsEulerContinuation G) {a b c z : ℂ} (hz : 1 - z ∈ slitPlane)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    G a b c z = eulerIntegral a b c z :=
  hG.2.2 a b c z hz hb hbc

/-- Uniqueness of the analytic continuation of Euler's integral: any two continuations agree at
every parameter tuple `(a, b, c)` whenever `1 - z ∈ slitPlane`. -/
theorem IsEulerContinuation.eq {G₁ G₂ : ℂ → ℂ → ℂ → ℂ → ℂ}
    (h₁ : IsEulerContinuation G₁) (h₂ : IsEulerContinuation G₂) {a b c z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    G₁ a b c z = G₂ a b c z := by
  have hc_eq {b' : ℂ} (hb' : 0 < b'.re) (c' : ℂ) : G₁ a b' c' z = G₂ a b' c' z := by
    have h := (h₁.differentiable_third a b' hz).eq_of_ofReal_gt_eq
      (h₂.differentiable_third a b' hz) (a := b'.re) fun t ht => by
        rw [h₁.eq_eulerIntegral hz hb' (by simpa using ht),
          h₂.eq_eulerIntegral hz hb' (by simpa using ht)]
    exact congrFun h c'
  have hb_eq := (h₁.differentiable_second a c hz).eq_of_ofReal_gt_eq
    (h₂.differentiable_second a c hz) (a := 0) fun t ht => hc_eq (by simpa using ht) c
  exact congrFun hb_eq b

/-- Euler's normalized integral satisfies the regularized shift relation in `c` (DLMF 15.5.15)
throughout the cut plane `1 - z ∈ slitPlane` when `0 < b.re < c.re`. -/
theorem eulerIntegral_shift_c (a : ℂ) {b c z : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re)
    (hz : 1 - z ∈ slitPlane) :
    eulerIntegral a b c z =
      (c - a) * eulerIntegral a b (c + 1) z + a * eulerIntegral (a + 1) b (c + 1) z := by
  have hbc1 : b.re < (c + 1).re := by simp only [add_re, one_re]; linarith
  have hL : AnalyticOnNhd ℂ (fun ζ => eulerIntegral a b c ζ) {ζ | 1 - ζ ∈ slitPlane} :=
    fun ζ hζ => (analyticOnNhd_eulerIntegral hb hbc (a, ζ) hζ).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hR₁ : AnalyticOnNhd ℂ (fun ζ => eulerIntegral a b (c + 1) ζ)
      {ζ | 1 - ζ ∈ slitPlane} :=
    fun ζ hζ => (analyticOnNhd_eulerIntegral hb hbc1 (a, ζ) hζ).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hR₂ : AnalyticOnNhd ℂ (fun ζ => eulerIntegral (a + 1) b (c + 1) ζ)
      {ζ | 1 - ζ ∈ slitPlane} :=
    fun ζ hζ => (analyticOnNhd_eulerIntegral hb hbc1 (a + 1, ζ) hζ).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hR : AnalyticOnNhd ℂ
      (fun ζ => (c - a) * eulerIntegral a b (c + 1) ζ + a * eulerIntegral (a + 1) b (c + 1) ζ)
      {ζ | 1 - ζ ∈ slitPlane} :=
    ((analyticOnNhd_const (v := c - a)).mul hR₁).add ((analyticOnNhd_const (v := a)).mul hR₂)
  have hev : (fun ζ => eulerIntegral a b c ζ) =ᶠ[𝓝 (0 : ℂ)] fun ζ =>
      (c - a) * eulerIntegral a b (c + 1) ζ + a * eulerIntegral (a + 1) b (c + 1) ζ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    rw [← regularizedGaussHGFun_eq_eulerIntegral a hb hbc hζ',
      ← regularizedGaussHGFun_eq_eulerIntegral a hb hbc1 hζ',
      ← regularizedGaussHGFun_eq_eulerIntegral (a + 1) hb hbc1 hζ',
      regularizedGaussHGFun_eq_sub_mul_add_mul a b c hζ']
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_setOf_one_sub_mem_slitPlane
    (by simp : (1 - (0 : ℂ)) ∈ slitPlane) hev hz

/-- Euler's normalized integral satisfies the regularized shift relation in `b` (DLMF 15.5.16_5)
throughout the cut plane `1 - z ∈ slitPlane` when `0 < b.re` and `b.re + 1 < c.re`. -/
theorem eulerIntegral_shift_b (a : ℂ) {b c z : ℂ} (hb : 0 < b.re) (hbc : b.re + 1 < c.re)
    (hz : 1 - z ∈ slitPlane) :
    eulerIntegral a b c z =
      eulerIntegral a (b + 1) c z - a * z * eulerIntegral (a + 1) (b + 1) (c + 1) z := by
  have hb1 : 0 < (b + 1).re := by simp only [add_re, one_re]; linarith
  have hbc0 : b.re < c.re := by linarith
  have hb1c : (b + 1).re < c.re := by simp only [add_re, one_re]; exact hbc
  have hb1c1 : (b + 1).re < (c + 1).re := by simp only [add_re, one_re]; linarith
  have hL : AnalyticOnNhd ℂ (fun ζ => eulerIntegral a b c ζ) {ζ | 1 - ζ ∈ slitPlane} :=
    fun ζ hζ => (analyticOnNhd_eulerIntegral hb hbc0 (a, ζ) hζ).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hR₁ : AnalyticOnNhd ℂ (fun ζ => eulerIntegral a (b + 1) c ζ)
      {ζ | 1 - ζ ∈ slitPlane} :=
    fun ζ hζ => (analyticOnNhd_eulerIntegral hb1 hb1c (a, ζ) hζ).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hR₂ :
      AnalyticOnNhd ℂ (fun ζ => eulerIntegral (a + 1) (b + 1) (c + 1) ζ)
        {ζ | 1 - ζ ∈ slitPlane} :=
    fun ζ hζ => (analyticOnNhd_eulerIntegral hb1 hb1c1 (a + 1, ζ) hζ).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hR : AnalyticOnNhd ℂ
      (fun ζ => eulerIntegral a (b + 1) c ζ - a * ζ * eulerIntegral (a + 1) (b + 1) (c + 1) ζ)
      {ζ | 1 - ζ ∈ slitPlane} :=
    hR₁.sub (((analyticOnNhd_const (v := a)).mul (analyticOnNhd_id (𝕜 := ℂ))).mul hR₂)
  have hev : (fun ζ => eulerIntegral a b c ζ) =ᶠ[𝓝 (0 : ℂ)]
      fun ζ => eulerIntegral a (b + 1) c ζ -
        a * ζ * eulerIntegral (a + 1) (b + 1) (c + 1) ζ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    rw [← regularizedGaussHGFun_eq_eulerIntegral a hb hbc0 hζ',
      ← regularizedGaussHGFun_eq_eulerIntegral a hb1 hb1c hζ',
      ← regularizedGaussHGFun_eq_eulerIntegral (a + 1) hb1 hb1c1 hζ',
      regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hζ']
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_setOf_one_sub_mem_slitPlane
    (by simp : (1 - (0 : ℂ)) ∈ slitPlane) hev hz

/-- Conjugating all arguments conjugates `Complex.eulerIntegral` on the cut plane
`1 - z ∈ slitPlane`. -/
theorem eulerIntegral_conj (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    eulerIntegral (conj a) (conj b) (conj c) (conj z) = conj (eulerIntegral a b c z) := by
  rw [eulerIntegral_def, eulerIntegral_def, map_mul, map_inv₀, map_mul, ← Gamma_conj,
    ← Gamma_conj, map_sub, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht_slit : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ht.1
  have h1t_slit : 1 - (t : ℂ) ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)
  have hzt_slit : 1 - z * (t : ℂ) ∈ slitPlane :=
    one_sub_mul_ofReal_mem_slitPlane hz (Ioo_subset_Icc_self ht)
  have ht_cpow : (t : ℂ) ^ (conj b - 1) = conj ((t : ℂ) ^ (b - 1)) := by
    have h := Complex.conj_cpow (t : ℂ) (conj b - 1) (slitPlane_arg_ne_pi ht_slit)
    simpa [conj_ofReal, map_sub, map_one] using h
  have h1t_cpow : (1 - (t : ℂ)) ^ (conj c - conj b - 1) =
      conj ((1 - (t : ℂ)) ^ (c - b - 1)) := by
    have h := Complex.conj_cpow (1 - (t : ℂ)) (conj c - conj b - 1)
      (slitPlane_arg_ne_pi h1t_slit)
    simpa [map_sub, map_one, conj_ofReal] using h
  have hzt_cpow : (1 - conj z * (t : ℂ)) ^ (-conj a) =
      conj ((1 - z * (t : ℂ)) ^ (-a)) := by
    have h := Complex.conj_cpow (1 - z * (t : ℂ)) (-conj a) (slitPlane_arg_ne_pi hzt_slit)
    simpa [map_sub, map_one, map_mul, map_neg, conj_ofReal] using h
  rw [ht_cpow, h1t_cpow, hzt_cpow, ← map_mul, ← map_mul]

/-! ### Construction of the analytic continuation by fixed-count shifts -/

/-- Fixed-count `c`-shift operator `S_{0, q}` iterating DLMF 15.5.15 `q` times. -/
private def eulerShiftC : ℕ → ℂ × ℂ × ℂ × ℂ → ℂ
  | 0, q => eulerIntegral q.1 q.2.1 q.2.2.1 q.2.2.2
  | n + 1, (a, b, c, z) =>
    (c - a) * eulerShiftC n (a, b, c + 1, z) + a * eulerShiftC n (a + 1, b, c + 1, z)

/-- Fixed-count `(b, c)`-shift operator `S_{p, q}` iterating DLMF 15.5.16_5 `p` times after
`S_{0, q}`. -/
private def eulerShift : ℕ → ℕ → ℂ × ℂ × ℂ × ℂ → ℂ
  | 0, q, x => eulerShiftC q x
  | p + 1, q, (a, b, c, z) =>
    eulerShift p q (a, b + 1, c, z) - a * z * eulerShift p q (a + 1, b + 1, c + 1, z)

/-- The open domain `R_{p,q}` on which `eulerShift p q` only evaluates `eulerIntegral` inside
`0 < b'.re < c'.re` and `1 - z ∈ slitPlane`. -/
private def eulerShiftRegion (p q : ℕ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {x | -(p : ℝ) < x.2.1.re ∧ (p : ℝ) - (q : ℝ) < (x.2.2.1 - x.2.1).re ∧
    1 - x.2.2.2 ∈ slitPlane}

private theorem isOpen_eulerShiftRegion (p q : ℕ) : IsOpen (eulerShiftRegion p q) :=
  (isOpen_lt continuous_const (continuous_re.comp (continuous_fst.comp continuous_snd))).inter
    ((isOpen_lt continuous_const
      (continuous_re.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd)))).inter
      (isOpen_slitPlane.preimage
        (continuous_const.sub (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

private theorem analyticOnNhd_eulerShiftC (q : ℕ) :
    AnalyticOnNhd ℂ (eulerShiftC q) (eulerShiftRegion 0 q) := by
  induction q with
  | zero =>
    intro x hx
    refine analyticOnNhd_eulerIntegral_joint x ⟨by simpa using hx.1, ?_, hx.2.2⟩
    have h := hx.2.1
    simp only [Nat.cast_zero, sub_zero, sub_re] at h
    linarith
  | succ q ih =>
    intro ⟨a, b, c, z⟩ hx
    have hmem₁ : (a, b, c + 1, z) ∈ eulerShiftRegion 0 q := by
      refine ⟨hx.1, ?_, hx.2.2⟩
      have h := hx.2.1
      simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, sub_re] at h ⊢
      simp only [add_re, one_re]
      linarith
    have hmem₂ : (a + 1, b, c + 1, z) ∈ eulerShiftRegion 0 q := hmem₁
    have hmap₁ :
        AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2))
          (a, b, c, z) :=
      analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd |>.prod
        ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd) |>.add analyticAt_const).prod
          (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))
    have hmap₂ :
        AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => (x.1 + 1, x.2.1, x.2.2.1 + 1, x.2.2.2))
          (a, b, c, z) :=
      (analyticAt_fst.add analyticAt_const).prod (analyticAt_fst.comp analyticAt_snd |>.prod
        ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd) |>.add analyticAt_const).prod
          (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))
    have h₁ :
        AnalyticAt ℂ
          (fun x : ℂ × ℂ × ℂ × ℂ => eulerShiftC q (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2))
          (a, b, c, z) := (ih _ hmem₁).comp_of_eq hmap₁ rfl
    have h₂ :
        AnalyticAt ℂ
          (fun x : ℂ × ℂ × ℂ × ℂ => eulerShiftC q (x.1 + 1, x.2.1, x.2.2.1 + 1, x.2.2.2))
          (a, b, c, z) := (ih _ hmem₂).comp_of_eq hmap₂ rfl
    have hca : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.2.2.1 - x.1) (a, b, c, z) :=
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).sub analyticAt_fst
    have ha : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.1) (a, b, c, z) :=
      analyticAt_fst
    exact (hca.mul h₁).add (ha.mul h₂)

private theorem analyticOnNhd_eulerShift (p q : ℕ) :
    AnalyticOnNhd ℂ (eulerShift p q) (eulerShiftRegion p q) := by
  induction p with
  | zero => exact analyticOnNhd_eulerShiftC q
  | succ p ih =>
    intro ⟨a, b, c, z⟩ hx
    have hmem₁ : (a, b + 1, c, z) ∈ eulerShiftRegion p q := by
      refine ⟨?_, ?_, hx.2.2⟩
      · have h := hx.1
        simp only [Nat.cast_add, Nat.cast_one, add_re, one_re] at h ⊢
        linarith
      · have h := hx.2.1
        simp only [Nat.cast_add, Nat.cast_one, sub_re, add_re, one_re] at h ⊢
        linarith
    have hmem₂ : (a + 1, b + 1, c + 1, z) ∈ eulerShiftRegion p q := by
      refine ⟨hmem₁.1, ?_, hx.2.2⟩
      have h := hx.2.1
      simp only [Nat.cast_add, Nat.cast_one, sub_re, add_re, one_re] at h ⊢
      linarith
    have hmap₁ :
        AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => (x.1, x.2.1 + 1, x.2.2.1, x.2.2.2))
          (a, b, c, z) :=
      analyticAt_fst.prod (((analyticAt_fst.comp analyticAt_snd).add analyticAt_const).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).prod
          (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))
    have hmap₂ :
        AnalyticAt ℂ
          (fun x : ℂ × ℂ × ℂ × ℂ => (x.1 + 1, x.2.1 + 1, x.2.2.1 + 1, x.2.2.2))
          (a, b, c, z) :=
      (analyticAt_fst.add analyticAt_const).prod
        (((analyticAt_fst.comp analyticAt_snd).add analyticAt_const).prod
          (((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).add analyticAt_const).prod
            (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))
    have h₁ :
        AnalyticAt ℂ
          (fun x : ℂ × ℂ × ℂ × ℂ => eulerShift p q (x.1, x.2.1 + 1, x.2.2.1, x.2.2.2))
          (a, b, c, z) := (ih _ hmem₁).comp_of_eq hmap₁ rfl
    have h₂ :
        AnalyticAt ℂ
          (fun x : ℂ × ℂ × ℂ × ℂ =>
            eulerShift p q (x.1 + 1, x.2.1 + 1, x.2.2.1 + 1, x.2.2.2))
          (a, b, c, z) := (ih _ hmem₂).comp_of_eq hmap₂ rfl
    have haz : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.1 * x.2.2.2) (a, b, c, z) :=
      analyticAt_fst.mul (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
    exact h₁.sub (haz.mul h₂)

private theorem eulerShiftC_eq_eulerIntegral (q : ℕ) {a b c z : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) (hz : 1 - z ∈ slitPlane) :
    eulerShiftC q (a, b, c, z) = eulerIntegral a b c z := by
  induction q generalizing a c with
  | zero => rfl
  | succ q ih =>
    have hbc1 : b.re < (c + 1).re := by simp only [add_re, one_re]; linarith
    simp only [eulerShiftC]
    rw [ih hbc1, ih hbc1, ← eulerIntegral_shift_c a hb hbc hz]

private theorem eulerShift_eq_eulerIntegral (p q : ℕ) {a b c z : ℂ} (hb : 0 < b.re)
    (hp : (p : ℝ) < (c - b).re) (hz : 1 - z ∈ slitPlane) :
    eulerShift p q (a, b, c, z) = eulerIntegral a b c z := by
  induction p generalizing a b c with
  | zero =>
    refine eulerShiftC_eq_eulerIntegral q hb ?_ hz
    simp only [Nat.cast_zero, sub_re] at hp
    linarith
  | succ p ih =>
    have hb1 : 0 < (b + 1).re := by simp only [add_re, one_re]; linarith
    have hp' : (p : ℝ) < (c - (b + 1)).re := by
      simp only [Nat.cast_add, Nat.cast_one, sub_re, add_re, one_re] at hp ⊢
      linarith
    have hp1 : (p : ℝ) < (c + 1 - (b + 1)).re := by
      simp only [Nat.cast_add, Nat.cast_one, sub_re, add_re, one_re] at hp ⊢
      linarith
    have hbc1 : b.re + 1 < c.re := by
      simp only [Nat.cast_add, Nat.cast_one, sub_re] at hp
      linarith [Nat.cast_nonneg (α := ℝ) p]
    simp only [eulerShift]
    rw [ih hb1 hp', ih hb1 hp1, ← eulerIntegral_shift_b a hb hbc1 hz]

private theorem eulerShift_eq_of_mem {p₁ q₁ p₂ q₂ : ℕ} {x : ℂ × ℂ × ℂ × ℂ}
    (hx₁ : x ∈ eulerShiftRegion p₁ q₁) (hx₂ : x ∈ eulerShiftRegion p₂ q₂) :
    eulerShift p₁ q₁ x = eulerShift p₂ q₂ x := by
  rcases x with ⟨a, b, c, z⟩
  have hz : 1 - z ∈ slitPlane := hx₁.2.2
  let m₁ : ℝ := max (-(p₁ : ℝ)) (-(p₂ : ℝ))
  let m₂ : ℝ := max ((p₁ : ℝ) - q₁) ((p₂ : ℝ) - q₂)
  let Ω : Set (ℂ × ℂ) := {w | m₁ < w.1.re ∧ m₂ < (w.2 - w.1).re}
  have hΩ_conv : Convex ℝ Ω := by
    rintro ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ s t hs ht hst
    have hlin {u₁ u₂ m : ℝ} (hu₁ : m < u₁) (hu₂ : m < u₂) :
        m < s * u₁ + t * u₂ := by
      rcases hs.eq_or_lt with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        simpa [ht1] using hu₂
      · rcases ht.eq_or_lt with rfl | ht_pos
        · have hs1 : s = 1 := by linarith
          simpa [hs1] using hu₁
        · have hm : m = s * m + t * m := by linear_combination -m * hst
          rw [hm]
          exact add_lt_add (mul_lt_mul_of_pos_left hu₁ hs_pos)
            (mul_lt_mul_of_pos_left hu₂ ht_pos)
    refine ⟨?_, ?_⟩
    · change m₁ < (s • b₁ + t • b₂).re
      simpa only [add_re, real_smul, smul_eq_mul, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero] using hlin h₁.1 h₂.1
    · change m₂ < (s • c₁ + t • c₂ - (s • b₁ + t • b₂)).re
      simpa only [sub_re, add_re, real_smul, smul_eq_mul, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero, show s * c₁.re + t * c₂.re - (s * b₁.re + t * b₂.re) =
          s * (c₁.re - b₁.re) + t * (c₂.re - b₂.re) by ring] using hlin h₁.2 h₂.2
  have hbc : (b, c) ∈ Ω :=
    ⟨max_lt hx₁.1 hx₂.1, max_lt hx₁.2.1 hx₂.2.1⟩
  let w₀ : ℂ × ℂ := (1, 1 + (max p₁ p₂ : ℕ) + 1)
  have hw₀ : w₀ ∈ Ω := by
    refine ⟨max_lt ?_ ?_, max_lt ?_ ?_⟩ <;>
      simp only [w₀, one_re, add_re, natCast_re, sub_re]
    · exact lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg p₁)) one_pos
    · exact lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg p₂)) one_pos
    · have hp : (p₁ : ℝ) ≤ (max p₁ p₂ : ℕ) := by exact_mod_cast le_max_left p₁ p₂
      linarith [Nat.cast_nonneg (α := ℝ) q₁]
    · have hp : (p₂ : ℝ) ≤ (max p₁ p₂ : ℕ) := by exact_mod_cast le_max_right p₁ p₂
      linarith [Nat.cast_nonneg (α := ℝ) q₂]
  let f₁ : ℂ × ℂ → ℂ := fun w => eulerShift p₁ q₁ (a, w.1, w.2, z)
  let f₂ : ℂ × ℂ → ℂ := fun w => eulerShift p₂ q₂ (a, w.1, w.2, z)
  have hmap : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => (a, w.1, w.2, z)) univ :=
    fun _ _ => analyticAt_const.prod (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hf₁ : AnalyticOnNhd ℂ f₁ Ω := fun w hw =>
    (analyticOnNhd_eulerShift p₁ q₁ _ ⟨lt_of_le_of_lt (le_max_left _ _) hw.1,
      lt_of_le_of_lt (le_max_left _ _) hw.2, hz⟩).comp (hmap w trivial)
  have hf₂ : AnalyticOnNhd ℂ f₂ Ω := fun w hw =>
    (analyticOnNhd_eulerShift p₂ q₂ _ ⟨lt_of_le_of_lt (le_max_right _ _) hw.1,
      lt_of_le_of_lt (le_max_right _ _) hw.2, hz⟩).comp (hmap w trivial)
  let V : Set (ℂ × ℂ) := {w | 0 < w.1.re ∧ (max p₁ p₂ : ℝ) < (w.2 - w.1).re}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_re.comp (continuous_snd.sub continuous_fst)))
  have hw₀V : w₀ ∈ V := by
    refine ⟨by simp [w₀], ?_⟩
    simp only [w₀, sub_re, add_re, one_re, natCast_re]
    push_cast [Nat.cast_max]
    linarith
  have hev : f₁ =ᶠ[𝓝 w₀] f₂ := by
    filter_upwards [hV_open.mem_nhds hw₀V] with w hw
    have hp₁ : (p₁ : ℝ) < (w.2 - w.1).re := lt_of_le_of_lt (le_max_left _ _) hw.2
    have hp₂ : (p₂ : ℝ) < (w.2 - w.1).re := lt_of_le_of_lt (le_max_right _ _) hw.2
    dsimp only [f₁, f₂]
    rw [eulerShift_eq_eulerIntegral p₁ q₁ hw.1 hp₁ hz,
      eulerShift_eq_eulerIntegral p₂ q₂ hw.1 hp₂ hz]
  exact hf₁.eqOn_of_preconnected_of_eventuallyEq hf₂ hΩ_conv.isPreconnected hw₀ hev hbc

/-- Canonical witness function for `exists_isEulerContinuation` constructed from `eulerShift`. -/
private def eulerContinuation (a b c z : ℂ) : ℂ :=
  let p : ℕ := ⌈1 - b.re⌉₊
  let q : ℕ := ⌈1 + (p : ℝ) - (c - b).re⌉₊
  eulerShift p q (a, b, c, z)

private theorem mem_eulerShiftRegion_ceil (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    (a, b, c, z) ∈
      eulerShiftRegion ⌈1 - b.re⌉₊ ⌈1 + (⌈1 - b.re⌉₊ : ℝ) - (c - b).re⌉₊ := by
  refine ⟨?_, ?_, hz⟩
  · have h : 1 - b.re ≤ (⌈1 - b.re⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only
    linarith
  · have h : 1 + (⌈1 - b.re⌉₊ : ℝ) - (c - b).re ≤
        (⌈1 + (⌈1 - b.re⌉₊ : ℝ) - (c - b).re⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only
    linarith

private theorem analyticOnNhd_eulerContinuation :
    AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ × ℂ × ℂ => eulerContinuation x.1 x.2.1 x.2.2.1 x.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) := by
  rintro ⟨a₀, b₀, c₀, z₀⟩ hx₀
  have hz₀ : 1 - z₀ ∈ slitPlane := hx₀.2.2.2
  let p₀ : ℕ := ⌈1 - b₀.re⌉₊
  let q₀ : ℕ := ⌈1 + (p₀ : ℝ) - (c₀ - b₀).re⌉₊
  have hmem₀ : (a₀, b₀, c₀, z₀) ∈ eulerShiftRegion p₀ q₀ :=
    mem_eulerShiftRegion_ceil a₀ b₀ c₀ hz₀
  refine (analyticOnNhd_eulerShift p₀ q₀ (a₀, b₀, c₀, z₀) hmem₀).congr ?_
  filter_upwards [(isOpen_eulerShiftRegion p₀ q₀).mem_nhds hmem₀] with ⟨a, b, c, z⟩ hx
  exact (eulerShift_eq_of_mem (mem_eulerShiftRegion_ceil a b c hx.2.2) hx).symm

private theorem isEulerContinuation_eulerContinuation :
    IsEulerContinuation eulerContinuation := by
  refine ⟨fun a c z hz => ?_, fun a b z hz => ?_, fun a b c z hz hb hbc => ?_⟩
  · intro b
    exact ((analyticOnNhd_eulerContinuation (a, b, c, z)
      ⟨trivial, trivial, trivial, hz⟩).comp_of_eq
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).differentiableAt
  · intro c
    exact ((analyticOnNhd_eulerContinuation (a, b, c, z)
      ⟨trivial, trivial, trivial, hz⟩).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)))
      rfl).differentiableAt
  · have hmem₀ : (a, b, c, z) ∈ eulerShiftRegion 0 0 := by
      refine ⟨by simpa using hb, ?_, hz⟩
      simp only [Nat.cast_zero, sub_zero, sub_re]
      linarith
    dsimp only [eulerContinuation]
    rw [eulerShift_eq_of_mem (mem_eulerShiftRegion_ceil a b c hz) hmem₀,
      eulerShift_eq_eulerIntegral 0 0 hb (by simp only [Nat.cast_zero, sub_re]; linarith) hz]

/-- Existence of an analytic continuation of Euler's integral in `(b, c)` throughout the
principal cut plane `{z | 1 - z ∈ slitPlane}`. -/
theorem exists_isEulerContinuation : ∃ G, IsEulerContinuation G :=
  ⟨eulerContinuation, isEulerContinuation_eulerContinuation⟩

/-! ### The principal branches `regularizedGaussHypergeometric` and `gaussHypergeometric` -/

open scoped Classical in
/-- The principal branch of Olver's regularized Gauss hypergeometric function `𝐅(a, b; c; z)`
(DLMF 15.2.2) for all complex parameters `a`, `b`, `c` and `1 - z ∈ slitPlane`, defined as the
unique analytic continuation in `(b, c)` of Euler's integral `Complex.eulerIntegral`. Off the cut
plane `{z | 1 - z ∈ slitPlane}` its value is `0`. -/
@[expose]
def regularizedGaussHypergeometric (a b c z : ℂ) : ℂ :=
  if h : ∃ G, IsEulerContinuation G then
    if 1 - z ∈ slitPlane then h.choose a b c z else 0
  else 0

/-- The principal branch of the Gauss hypergeometric function
`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)` (DLMF 15.2.1), taking the value `0` at `c ∈ -ℕ` and off
the cut plane `{z | 1 - z ∈ slitPlane}`. -/
@[expose]
def gaussHypergeometric (a b c z : ℂ) : ℂ :=
  Gamma c * regularizedGaussHypergeometric a b c z

local notation "𝐅" => regularizedGaussHypergeometric

/-- Off the principal cut plane `{z | 1 - z ∈ slitPlane}`,
`Complex.regularizedGaussHypergeometric` vanishes identically. -/
theorem regularizedGaussHypergeometric_of_notMem_slitPlane {a b c z : ℂ}
    (hz : 1 - z ∉ slitPlane) : 𝐅 a b c z = 0 := by
  simp [regularizedGaussHypergeometric, hz]

/-- Defining relation `F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`. -/
theorem gaussHypergeometric_def (a b c z : ℂ) :
    gaussHypergeometric a b c z = Gamma c * 𝐅 a b c z := rfl

/-- Off the principal cut plane `{z | 1 - z ∈ slitPlane}`, `Complex.gaussHypergeometric` vanishes
identically. -/
theorem gaussHypergeometric_of_notMem_slitPlane {a b c z : ℂ} (hz : 1 - z ∉ slitPlane) :
    gaussHypergeometric a b c z = 0 := by
  simp [gaussHypergeometric, regularizedGaussHypergeometric_of_notMem_slitPlane hz]

/-- At nonpositive integer lower parameter `-n`, `Complex.gaussHypergeometric` vanishes. -/
@[simp]
theorem gaussHypergeometric_neg_natCast (a b : ℂ) (n : ℕ) (z : ℂ) :
    gaussHypergeometric a b (-n) z = 0 := by
  simp [gaussHypergeometric, Gamma_neg_nat_eq_zero]

/-- At `c = 0`, `Complex.gaussHypergeometric` vanishes. -/
@[simp]
theorem gaussHypergeometric_zero_lower (a b z : ℂ) :
    gaussHypergeometric a b 0 z = 0 := by
  simp [gaussHypergeometric]

/-- When `c ∉ -ℕ`, dividing `Complex.gaussHypergeometric` by `Γ(c)` recovers
`Complex.regularizedGaussHypergeometric`. -/
theorem gaussHypergeometric_div_Gamma_eq (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (z : ℂ) :
    gaussHypergeometric a b c z / Gamma c = 𝐅 a b c z := by
  rw [gaussHypergeometric_def, mul_div_cancel_left₀ _ (Gamma_ne_zero hc)]

private theorem regularizedGaussHypergeometric_eq_eulerContinuation {a b c z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    𝐅 a b c z = eulerContinuation a b c z := by
  have h := exists_isEulerContinuation
  classical
  rw [regularizedGaussHypergeometric]
  split_ifs
  exact h.choose_spec.eq isEulerContinuation_eulerContinuation hz

/-- `Complex.regularizedGaussHypergeometric` is an `IsEulerContinuation`. -/
theorem isEulerContinuation_regularizedGaussHypergeometric :
    IsEulerContinuation 𝐅 := by
  refine ⟨fun a c z hz => ?_, fun a b z hz => ?_, fun a b c z hz hb hbc => ?_⟩
  · simpa only [regularizedGaussHypergeometric_eq_eulerContinuation hz] using
      isEulerContinuation_eulerContinuation.differentiable_second a c hz
  · simpa only [regularizedGaussHypergeometric_eq_eulerContinuation hz] using
      isEulerContinuation_eulerContinuation.differentiable_third a b hz
  · rw [regularizedGaussHypergeometric_eq_eulerContinuation hz]
    exact isEulerContinuation_eulerContinuation.eq_eulerIntegral hz hb hbc

/-- Any `IsEulerContinuation` agrees with `Complex.regularizedGaussHypergeometric` on the cut
plane `1 - z ∈ slitPlane`. -/
theorem IsEulerContinuation.eq_regularizedGaussHypergeometric
    {G : ℂ → ℂ → ℂ → ℂ → ℂ} (hG : IsEulerContinuation G) {a b c z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    G a b c z = 𝐅 a b c z :=
  hG.eq isEulerContinuation_regularizedGaussHypergeometric hz

/-- **DLMF 15.6.1**: `Complex.regularizedGaussHypergeometric` equals `Complex.eulerIntegral` when
`0 < b.re < c.re` and `1 - z ∈ slitPlane`. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegral {a b c z : ℂ}
    (hz : 1 - z ∈ slitPlane) (hb : 0 < b.re) (hbc : b.re < c.re) :
    𝐅 a b c z = eulerIntegral a b c z :=
  isEulerContinuation_regularizedGaussHypergeometric.eq_eulerIntegral hz hb hbc

/-! ### Joint holomorphy and composition lemmas -/

/-- **Joint four-variable holomorphy** of `Complex.regularizedGaussHypergeometric` on
`ℂ × ℂ × ℂ × {z | 1 - z ∈ slitPlane}`. -/
theorem analyticOnNhd_regularizedGaussHypergeometric :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ × ℂ => 𝐅 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) := by
  rintro ⟨a₀, b₀, c₀, z₀⟩ hp
  have hmem : (a₀, b₀, c₀, z₀) ∈
      univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane} := hp
  have hopen : IsOpen ((univ : Set ℂ) ×ˢ (univ : Set ℂ) ×ˢ (univ : Set ℂ) ×ˢ
      {z : ℂ | 1 - z ∈ slitPlane}) :=
    isOpen_univ.prod (isOpen_univ.prod (isOpen_univ.prod isOpen_setOf_one_sub_mem_slitPlane))
  refine (analyticOnNhd_eulerContinuation (a₀, b₀, c₀, z₀) hmem).congr ?_
  filter_upwards [hopen.mem_nhds hmem] with ⟨a, b, c, z⟩ hp'
  exact (regularizedGaussHypergeometric_eq_eulerContinuation hp'.2.2.2).symm

/-- **Joint four-variable complex differentiability** of `Complex.regularizedGaussHypergeometric`
on `ℂ × ℂ × ℂ × {z | 1 - z ∈ slitPlane}`. -/
theorem differentiableOn_regularizedGaussHypergeometric :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ × ℂ => 𝐅 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) :=
  analyticOnNhd_regularizedGaussHypergeometric.differentiableOn

/-- `Complex.regularizedGaussHypergeometric` composed with four analytic functions is analytic
wherever `1 - fz x ∈ slitPlane`. -/
theorem _root_.AnalyticAt.regularizedGaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : AnalyticAt ℂ fa x) (hb : AnalyticAt ℂ fb x) (hc : AnalyticAt ℂ fc x)
    (hz : AnalyticAt ℂ fz x) (hz_cut : 1 - fz x ∈ slitPlane) :
    AnalyticAt ℂ (fun w => 𝐅 (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticOnNhd_regularizedGaussHypergeometric (fa x, fb x, fc x, fz x)
    ⟨trivial, trivial, trivial, hz_cut⟩).comp_of_eq (ha.prod (hb.prod (hc.prod hz))) rfl

/-- `Complex.regularizedGaussHypergeometric` composed with four complex-differentiable functions
at `x` is complex-differentiable at `x` when `1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableAt.regularizedGaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : DifferentiableAt ℂ fa x) (hb : DifferentiableAt ℂ fb x)
    (hc : DifferentiableAt ℂ fc x) (hz : DifferentiableAt ℂ fz x)
    (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableAt ℂ (fun w => 𝐅 (fa w) (fb w) (fc w) (fz w)) x :=
  by simpa only [Function.comp_def] using
    (analyticOnNhd_regularizedGaussHypergeometric (fa x, fb x, fc x, fz x)
      ⟨trivial, trivial, trivial, hz_cut⟩).differentiableAt.comp x
      (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- `Complex.regularizedGaussHypergeometric` composed with four functions complex-differentiable
within `s` at `x` is complex-differentiable within `s` at `x` when `1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableWithinAt.regularizedGaussHypergeometric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} {x : E}
    (ha : DifferentiableWithinAt ℂ fa s x) (hb : DifferentiableWithinAt ℂ fb s x)
    (hc : DifferentiableWithinAt ℂ fc s x) (hz : DifferentiableWithinAt ℂ fz s x)
    (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableWithinAt ℂ (fun w => 𝐅 (fa w) (fb w) (fc w) (fz w)) s x :=
  by simpa only [Function.comp_def] using
    (analyticOnNhd_regularizedGaussHypergeometric (fa x, fb x, fc x, fz x)
      ⟨trivial, trivial, trivial, hz_cut⟩).differentiableAt.comp_differentiableWithinAt x
      (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- `Complex.regularizedGaussHypergeometric` composed with four functions complex-differentiable on
`s` is complex-differentiable on `s` when `1 - fz x ∈ slitPlane` on `s`. -/
theorem _root_.DifferentiableOn.regularizedGaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E}
    (ha : DifferentiableOn ℂ fa s) (hb : DifferentiableOn ℂ fb s)
    (hc : DifferentiableOn ℂ fc s) (hz : DifferentiableOn ℂ fz s)
    (hz_cut : ∀ x ∈ s, 1 - fz x ∈ slitPlane) :
    DifferentiableOn ℂ (fun w => 𝐅 (fa w) (fb w) (fc w) (fz w)) s :=
  fun x hx => (ha x hx).regularizedGaussHypergeometric (hb x hx) (hc x hx) (hz x hx) (hz_cut x hx)

/-- `Complex.regularizedGaussHypergeometric` composed with four complex-differentiable functions
is complex-differentiable everywhere when `1 - fz x ∈ slitPlane` everywhere. -/
theorem _root_.Differentiable.regularizedGaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ}
    (ha : Differentiable ℂ fa) (hb : Differentiable ℂ fb)
    (hc : Differentiable ℂ fc) (hz : Differentiable ℂ fz)
    (hz_cut : ∀ x, 1 - fz x ∈ slitPlane) :
    Differentiable ℂ fun w => 𝐅 (fa w) (fb w) (fc w) (fz w) :=
  fun x => (ha x).regularizedGaussHypergeometric (hb x) (hc x) (hz x) (hz_cut x)

/-- **Joint four-variable holomorphy** of `Complex.gaussHypergeometric` on
`ℂ × ℂ × (ℂ \ -ℕ) × {z | 1 - z ∈ slitPlane}`. -/
theorem analyticOnNhd_gaussHypergeometric :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ℂ × ℂ => gaussHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      (univ ×ˢ univ ×ˢ {c : ℂ | ∀ k : ℕ, c ≠ -(k : ℂ)} ×ˢ
        {z | 1 - z ∈ slitPlane}) := by
  rintro p ⟨_, _, hc, hz⟩
  have hΓ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => Gamma q.2.2.1) p :=
    (analyticAt_Gamma hc).comp_of_eq (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)) rfl
  exact hΓ.mul (analyticOnNhd_regularizedGaussHypergeometric p ⟨trivial, trivial, trivial, hz⟩)

/-- **Joint four-variable complex differentiability** of `Complex.gaussHypergeometric` on
`ℂ × ℂ × (ℂ \ -ℕ) × {z | 1 - z ∈ slitPlane}`. -/
theorem differentiableOn_gaussHypergeometric :
    DifferentiableOn ℂ
      (fun p : ℂ × ℂ × ℂ × ℂ => gaussHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      (univ ×ˢ univ ×ˢ {c : ℂ | ∀ k : ℕ, c ≠ -(k : ℂ)} ×ˢ
        {z | 1 - z ∈ slitPlane}) :=
  analyticOnNhd_gaussHypergeometric.differentiableOn

/-- `Complex.gaussHypergeometric` composed with four analytic functions is analytic wherever
`fc x ∉ -ℕ` and `1 - fz x ∈ slitPlane`. -/
theorem _root_.AnalyticAt.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : AnalyticAt ℂ fa x) (hb : AnalyticAt ℂ fb x) (hc : AnalyticAt ℂ fc x)
    (hz : AnalyticAt ℂ fz x) (hc_ne : ∀ k : ℕ, fc x ≠ -k)
    (hz_cut : 1 - fz x ∈ slitPlane) :
    AnalyticAt ℂ (fun w => gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticOnNhd_gaussHypergeometric (fa x, fb x, fc x, fz x)
    ⟨trivial, trivial, hc_ne, hz_cut⟩).comp_of_eq (ha.prod (hb.prod (hc.prod hz))) rfl

/-- `Complex.gaussHypergeometric` composed with four complex-differentiable functions at `x` is
complex-differentiable at `x` when `fc x ∉ -ℕ` and `1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableAt.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : DifferentiableAt ℂ fa x) (hb : DifferentiableAt ℂ fb x)
    (hc : DifferentiableAt ℂ fc x) (hz : DifferentiableAt ℂ fz x)
    (hc_ne : ∀ k : ℕ, fc x ≠ -k) (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableAt ℂ (fun w => gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) x :=
  by simpa only [Function.comp_def] using
    (analyticOnNhd_gaussHypergeometric (fa x, fb x, fc x, fz x)
      ⟨trivial, trivial, hc_ne, hz_cut⟩).differentiableAt.comp x
      (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- `Complex.gaussHypergeometric` composed with four functions complex-differentiable
within `s` at `x` is complex-differentiable within `s` at `x` when `fc x ∉ -ℕ` and
`1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableWithinAt.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} {x : E}
    (ha : DifferentiableWithinAt ℂ fa s x) (hb : DifferentiableWithinAt ℂ fb s x)
    (hc : DifferentiableWithinAt ℂ fc s x) (hz : DifferentiableWithinAt ℂ fz s x)
    (hc_ne : ∀ k : ℕ, fc x ≠ -k) (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableWithinAt ℂ (fun w => gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) s x :=
  by simpa only [Function.comp_def] using
    (analyticOnNhd_gaussHypergeometric (fa x, fb x, fc x, fz x)
      ⟨trivial, trivial, hc_ne, hz_cut⟩).differentiableAt.comp_differentiableWithinAt x
      (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- `Complex.gaussHypergeometric` composed with four functions complex-differentiable on `s` is
complex-differentiable on `s` when `fc x ∉ -ℕ` and `1 - fz x ∈ slitPlane` on `s`. -/
theorem _root_.DifferentiableOn.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E}
    (ha : DifferentiableOn ℂ fa s) (hb : DifferentiableOn ℂ fb s)
    (hc : DifferentiableOn ℂ fc s) (hz : DifferentiableOn ℂ fz s)
    (hc_ne : ∀ x ∈ s, ∀ k : ℕ, fc x ≠ -k) (hz_cut : ∀ x ∈ s, 1 - fz x ∈ slitPlane) :
    DifferentiableOn ℂ (fun w => gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) s :=
  fun x hx =>
    (ha x hx).gaussHypergeometric (hb x hx) (hc x hx) (hz x hx) (hc_ne x hx) (hz_cut x hx)

/-- `Complex.gaussHypergeometric` composed with four complex-differentiable functions is
complex-differentiable everywhere when `fc x ∉ -ℕ` and `1 - fz x ∈ slitPlane` everywhere. -/
theorem _root_.Differentiable.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ}
    (ha : Differentiable ℂ fa) (hb : Differentiable ℂ fb)
    (hc : Differentiable ℂ fc) (hz : Differentiable ℂ fz)
    (hc_ne : ∀ x, ∀ k : ℕ, fc x ≠ -k) (hz_cut : ∀ x, 1 - fz x ∈ slitPlane) :
    Differentiable ℂ fun w => gaussHypergeometric (fa w) (fb w) (fc w) (fz w) :=
  fun x => (ha x).gaussHypergeometric (hb x) (hc x) (hz x) (hc_ne x) (hz_cut x)

/-- **Identity principle on the cut plane**: any function holomorphic on `{z | 1 - z ∈ slitPlane}`
that agrees with `regularizedGaussHypergeometric a b c` on a nonempty open subset of the cut
plane agrees with it throughout `{z | 1 - z ∈ slitPlane}`. -/
theorem eqOn_regularizedGaussHypergeometric_of_eqOn {a b c : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 1 - z ∈ slitPlane})
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUsub : U ⊆ {z | 1 - z ∈ slitPlane})
    (hEq : Set.EqOn f (𝐅 a b c) U) :
    Set.EqOn f (𝐅 a b c) {z | 1 - z ∈ slitPlane} := by
  obtain ⟨z₀, hz₀⟩ := hUne
  refine (hf.analyticOnNhd isOpen_setOf_one_sub_mem_slitPlane).eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => analyticAt_const.regularizedGaussHypergeometric
      analyticAt_const analyticAt_const analyticAt_id hz)
    isPreconnected_setOf_one_sub_mem_slitPlane (hUsub hz₀)
    (Filter.eventually_of_mem (hU.mem_nhds hz₀) hEq)

/-! ### Unit-disk overlap, shift relations, special values, and symmetries -/

/-- **DLMF 15.2.2**: on the open unit disk `‖z‖ < 1`, `Complex.regularizedGaussHypergeometric`
agrees with Mathlib's `Complex.regularizedGaussHGFun` for all complex parameters `a`, `b`, `c`. -/
theorem regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) : 𝐅 a b c z = regularizedGaussHGFun a b c z := by
  have hz_cut : 1 - z ∈ slitPlane := one_sub_mem_slitPlane_of_norm_lt_one hz
  have h_pos {b' : ℂ} (hb' : 0 < b'.re) (c' : ℂ) :
      𝐅 a b' c' z = regularizedGaussHGFun a b' c' z := by
    have hL : Differentiable ℂ fun w => 𝐅 a b' w z :=
      isEulerContinuation_regularizedGaussHypergeometric.differentiable_third a b' hz_cut
    have hR : Differentiable ℂ fun w => regularizedGaussHGFun a b' w z := fun w =>
      (analyticAt_const.regularizedGaussHGFun analyticAt_const analyticAt_id analyticAt_const
        hz).differentiableAt
    have h := hL.eq_of_ofReal_gt_eq hR (a := b'.re) fun t ht => by
      rw [regularizedGaussHypergeometric_eq_eulerIntegral hz_cut hb' (by simpa using ht),
        regularizedGaussHGFun_eq_eulerIntegral a hb' (by simpa using ht) hz]
    exact congrFun h c'
  have hL : Differentiable ℂ fun w => 𝐅 a w c z :=
    isEulerContinuation_regularizedGaussHypergeometric.differentiable_second a c hz_cut
  have hR : Differentiable ℂ fun w => regularizedGaussHGFun a w c z := fun w =>
    (analyticAt_const.regularizedGaussHGFun analyticAt_id analyticAt_const analyticAt_const
      hz).differentiableAt
  exact congrFun (hL.eq_of_ofReal_gt_eq hR (a := 0) fun t ht => h_pos (by simpa using ht) c) b

/-- **DLMF 15.2.1**: on the open unit disk `‖z‖ < 1`, `Complex.gaussHypergeometric` agrees with
Mathlib's `ordinaryHypergeometric` (`₂F₁`) whenever `c ∉ -ℕ`. -/
theorem gaussHypergeometric_eq_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    gaussHypergeometric a b c z = ₂F₁ a b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hz,
    ← ordinaryHypergeometric_div_Gamma_eq hc, mul_div_cancel₀ _ (Gamma_ne_zero hc)]

/-- **DLMF 15.5.15**: regularized contiguous shift relation in `c`, valid for all complex `a`, `b`,
`c` on the cut plane `1 - z ∈ slitPlane`. -/
theorem regularizedGaussHypergeometric_shift_c (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    𝐅 a b c z = (c - a) * 𝐅 a b (c + 1) z + a * 𝐅 (a + 1) b (c + 1) z := by
  have hf : DifferentiableOn ℂ
      (fun ζ => (c - a) * 𝐅 a b (c + 1) ζ + a * 𝐅 (a + 1) b (c + 1) ζ)
      {ζ | 1 - ζ ∈ slitPlane} := by
    refine ((differentiableOn_const _).mul ?_).add ((differentiableOn_const _).mul ?_)
    · exact (differentiableOn_const a).regularizedGaussHypergeometric (differentiableOn_const b)
        (differentiableOn_const (c + 1)) differentiableOn_id fun _ hζ => hζ
    · exact (differentiableOn_const (a + 1)).regularizedGaussHypergeometric
        (differentiableOn_const b) (differentiableOn_const (c + 1)) differentiableOn_id
        fun _ hζ => hζ
  refine (eqOn_regularizedGaussHypergeometric_of_eqOn hf
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨0, by simp⟩
    (fun _ hζ => one_sub_mem_slitPlane_of_norm_lt_one (by simpa using hζ))
    (fun ζ hζ => ?_) hz).symm
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b (c + 1) hζ',
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a + 1) b (c + 1) hζ',
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hζ',
    ← regularizedGaussHGFun_eq_sub_mul_add_mul a b c hζ']

/-- **DLMF 15.5.16_5**: regularized contiguous shift relation in `b`, valid for all complex `a`,
`b`, `c` on the cut plane `1 - z ∈ slitPlane`. -/
theorem regularizedGaussHypergeometric_shift_b (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    𝐅 a b c z = 𝐅 a (b + 1) c z - a * z * 𝐅 (a + 1) (b + 1) (c + 1) z := by
  have hf : DifferentiableOn ℂ
      (fun ζ => 𝐅 a (b + 1) c ζ - a * ζ * 𝐅 (a + 1) (b + 1) (c + 1) ζ)
      {ζ | 1 - ζ ∈ slitPlane} := by
    refine DifferentiableOn.sub ?_ (((differentiableOn_const a).mul differentiableOn_id).mul ?_)
    · exact (differentiableOn_const a).regularizedGaussHypergeometric
        (differentiableOn_const (b + 1)) (differentiableOn_const c) differentiableOn_id
        fun _ hζ => hζ
    · exact (differentiableOn_const (a + 1)).regularizedGaussHypergeometric
        (differentiableOn_const (b + 1)) (differentiableOn_const (c + 1)) differentiableOn_id
        fun _ hζ => hζ
  refine (eqOn_regularizedGaussHypergeometric_of_eqOn hf
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨0, by simp⟩
    (fun _ hζ => one_sub_mem_slitPlane_of_norm_lt_one (by simpa using hζ))
    (fun ζ hζ => ?_) hz).symm
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a (b + 1) c hζ',
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hζ',
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hζ',
    ← regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hζ']

/-- At `z = 0`, `Complex.regularizedGaussHypergeometric a b c 0 = (Gamma c)⁻¹`. -/
@[simp]
theorem regularizedGaussHypergeometric_zero (a b c : ℂ) :
    𝐅 a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (by simp),
    regularizedGaussHGFun_zero]

/-- At `z = 0`, `Complex.gaussHypergeometric a b c 0 = 1` whenever `c ∉ -ℕ`. -/
@[simp]
theorem gaussHypergeometric_zero_of_ne_neg_natCast (a b : ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) :
    gaussHypergeometric a b c 0 = 1 := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_zero,
    mul_inv_cancel₀ (Gamma_ne_zero hc)]

/-- For `a = 0` on the cut plane `1 - z ∈ slitPlane`, `𝐅(0, b; c; z) = (Gamma c)⁻¹`. -/
theorem regularizedGaussHypergeometric_zero_left (b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    𝐅 0 b c z = (Gamma c)⁻¹ := by
  refine (eqOn_regularizedGaussHypergeometric_of_eqOn (differentiableOn_const _)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨0, by simp⟩
    (fun _ hζ => one_sub_mem_slitPlane_of_norm_lt_one (by simpa using hζ))
    (fun ζ hζ => ?_) hz).symm
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun 0 b c (by simpa using hζ),
    regularizedGaussHGFun_zero_left]

/-- For `b = 0` on the cut plane `1 - z ∈ slitPlane`, `𝐅(a, 0; c; z) = (Gamma c)⁻¹`. -/
theorem regularizedGaussHypergeometric_zero_right (a c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    𝐅 a 0 c z = (Gamma c)⁻¹ := by
  refine (eqOn_regularizedGaussHypergeometric_of_eqOn (differentiableOn_const _)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨0, by simp⟩
    (fun _ hζ => one_sub_mem_slitPlane_of_norm_lt_one (by simpa using hζ))
    (fun ζ hζ => ?_) hz).symm
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a 0 c (by simpa using hζ),
    regularizedGaussHGFun_zero_right]

/-- For `a = 0`, `c ∉ -ℕ`, and `1 - z ∈ slitPlane`, `F(0, b; c; z) = 1`. -/
theorem gaussHypergeometric_zero_left (b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric 0 b c z = 1 := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_zero_left b c hz,
    mul_inv_cancel₀ (Gamma_ne_zero hc)]

/-- For `b = 0`, `c ∉ -ℕ`, and `1 - z ∈ slitPlane`, `F(a, 0; c; z) = 1`. -/
theorem gaussHypergeometric_zero_right (a : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric a 0 c z = 1 := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_zero_right a c hz,
    mul_inv_cancel₀ (Gamma_ne_zero hc)]

/-- Symmetry of `Complex.regularizedGaussHypergeometric` in the upper parameters `a` and `b`. -/
theorem regularizedGaussHypergeometric_comm (a b c z : ℂ) : 𝐅 a b c z = 𝐅 b a c z := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hf : DifferentiableOn ℂ (fun ζ => 𝐅 b a c ζ) {ζ | 1 - ζ ∈ slitPlane} :=
      (differentiableOn_const b).regularizedGaussHypergeometric (differentiableOn_const a)
        (differentiableOn_const c) differentiableOn_id fun _ hζ => hζ
    refine (eqOn_regularizedGaussHypergeometric_of_eqOn hf
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨0, by simp⟩
      (fun _ hζ => one_sub_mem_slitPlane_of_norm_lt_one (by simpa using hζ))
      (fun ζ hζ => ?_) hz).symm
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun b a c hζ',
      regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hζ',
      funext_iff.mp (regularizedGaussHGFun_symm b a c) ζ]
  · simp [regularizedGaussHypergeometric_of_notMem_slitPlane hz]

/-- Symmetry of `Complex.gaussHypergeometric` in the upper parameters `a` and `b`. -/
theorem gaussHypergeometric_comm (a b c z : ℂ) :
    gaussHypergeometric a b c z = gaussHypergeometric b a c z := by
  simp only [gaussHypergeometric_def, regularizedGaussHypergeometric_comm a b c z]

/-- Conjugation symmetry of `Complex.regularizedGaussHypergeometric`. -/
theorem regularizedGaussHypergeometric_conj (a b c z : ℂ) :
    𝐅 (conj a) (conj b) (conj c) (conj z) = conj (𝐅 a b c z) := by
  by_cases hz : 1 - z ∈ slitPlane
  · let G : ℂ → ℂ → ℂ → ℂ → ℂ := fun a' b' c' z' =>
      conj (𝐅 (conj a') (conj b') (conj c') (conj z'))
    have hG : IsEulerContinuation G := by
      refine ⟨fun a' c' z' hz' => ?_, fun a' b' z' hz' => ?_, fun a' b' c' z' hz' hb hbc => ?_⟩
      · have hcz : 1 - conj z' ∈ slitPlane := by
          simpa only [map_sub, map_one] using conj_mem_slitPlane.mpr hz'
        have hd : Differentiable ℂ fun w => 𝐅 (conj a') w (conj c') (conj z') :=
          isEulerContinuation_regularizedGaussHypergeometric.differentiable_second (conj a')
            (conj c') hcz
        intro w
        simpa only [Function.comp_def, conj_conj] using (hd (conj w)).conj_conj
      · have hcz : 1 - conj z' ∈ slitPlane := by
          simpa only [map_sub, map_one] using conj_mem_slitPlane.mpr hz'
        have hd : Differentiable ℂ fun w => 𝐅 (conj a') (conj b') w (conj z') :=
          isEulerContinuation_regularizedGaussHypergeometric.differentiable_third (conj a')
            (conj b') hcz
        intro w
        simpa only [Function.comp_def, conj_conj] using (hd (conj w)).conj_conj
      · have hcz : 1 - conj z' ∈ slitPlane := by
          simpa only [map_sub, map_one] using conj_mem_slitPlane.mpr hz'
        dsimp only [G]
        rw [regularizedGaussHypergeometric_eq_eulerIntegral hcz (by simpa using hb)
          (by simpa using hbc), eulerIntegral_conj a' b' c' hz', conj_conj]
    have hEq := hG.eq_regularizedGaussHypergeometric (a := conj a) (b := conj b) (c := conj c)
      (z := conj z) (by simpa only [map_sub, map_one] using conj_mem_slitPlane.mpr hz)
    simpa [G, conj_conj] using hEq.symm
  · have hz' : 1 - conj z ∉ slitPlane := by
      simpa only [map_sub, map_one] using (conj_mem_slitPlane (z := 1 - z)).not.mpr hz
    simp [regularizedGaussHypergeometric_of_notMem_slitPlane hz,
      regularizedGaussHypergeometric_of_notMem_slitPlane hz']

/-- Conjugation symmetry of `Complex.gaussHypergeometric`. -/
theorem gaussHypergeometric_conj (a b c z : ℂ) :
    gaussHypergeometric (conj a) (conj b) (conj c) (conj z) =
      conj (gaussHypergeometric a b c z) := by
  simp only [gaussHypergeometric_def, map_mul, Gamma_conj, regularizedGaussHypergeometric_conj]

/-- **DLMF 15.2.3_5**: pole formula for `Complex.regularizedGaussHypergeometric` at nonpositive
integer lower parameter `-n`, throughout the cut plane `1 - z ∈ slitPlane`. -/
theorem regularizedGaussHypergeometric_neg_nat (a b : ℂ) (n : ℕ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    𝐅 a b (-n) z =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / ((n + 1)! : ℂ) *
        z ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) z := by
  let f : ℂ → ℂ := fun ζ =>
    (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / ((n + 1)! : ℂ) *
      ζ ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) ζ
  have hf : DifferentiableOn ℂ f {ζ | 1 - ζ ∈ slitPlane} := by
    refine ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul ?_
    refine (differentiableOn_const _).gaussHypergeometric (differentiableOn_const _)
      (differentiableOn_const _) differentiableOn_id (fun _ _ k => ?_) (fun _ hζ => hζ)
    refine ne_neg_natCast_of_re_pos ?_ k
    simp only [add_re, natCast_re, re_ofNat]
    linarith
  refine (eqOn_regularizedGaussHypergeometric_of_eqOn hf
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨0, by simp⟩
    (fun _ hζ => one_sub_mem_slitPlane_of_norm_lt_one (by simpa using hζ))
    (fun ζ hζ => ?_) hz).symm
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  have hΓ : Gamma ((n : ℂ) + 2) = ((n + 1)! : ℂ) := by
    rw [show (n : ℂ) + 2 = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  dsimp only [f]
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b (-n) hζ',
    gaussHypergeometric_def,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a + n + 1) (b + n + 1) (n + 2) hζ',
    hΓ]
  rw [show (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b /
      ((n + 1)! : ℂ) * ζ ^ (n + 1) *
      (((n + 1)! : ℂ) * regularizedGaussHGFun (a + n + 1) (b + n + 1) (n + 2) ζ) =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b * ζ ^ (n + 1) *
        regularizedGaussHGFun (a + n + 1) (b + n + 1) (n + 2) ζ by
    have hfac : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp]
  rw [regularizedGaussHGFun_eq_tsum_coeff_mul_pow,
    regularizedGaussHGFun_eq_tsum_coeff_mul_pow, ← tsum_mul_left]
  have hs := summable_coeff_regularizedGaussHGFunSeries_mul_pow a b (-n) hζ'
  rw [← hs.sum_add_tsum_nat_add (n + 1)]
  have hhead : ∑ k ∈ Finset.range (n + 1),
      (regularizedGaussHGFunSeries a b (-n)).coeff k * ζ ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc_eq : -(n : ℂ) + (k : ℂ) = -((n - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub hk_le]
      ring
    simp [coeff_regularizedGaussHGFunSeries, hc_eq, Gamma_neg_nat_eq_zero]
  rw [hhead, zero_add]
  refine tsum_congr fun j => ?_
  have hΓ₁ : Gamma (-(n : ℂ) + ((j + (n + 1) : ℕ) : ℂ)) = (j ! : ℂ) := by
    rw [show -(n : ℂ) + ((j + (n + 1) : ℕ) : ℂ) = (j : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  have hΓ₂ : Gamma ((n : ℂ) + 2 + (j : ℂ)) = ((j + (n + 1))! : ℂ) := by
    rw [show (n : ℂ) + 2 + (j : ℂ) = ((j + (n + 1) : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  have hpa : (ascPochhammer ℂ (j + (n + 1))).eval a =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ j).eval (a + n + 1) := by
    rw [add_comm j (n + 1), TauCeti.ascPochhammer_add_eval, Nat.cast_add, Nat.cast_one, add_assoc]
  have hpb : (ascPochhammer ℂ (j + (n + 1))).eval b =
      (ascPochhammer ℂ (n + 1)).eval b * (ascPochhammer ℂ j).eval (b + n + 1) := by
    rw [add_comm j (n + 1), TauCeti.ascPochhammer_add_eval, Nat.cast_add, Nat.cast_one, add_assoc]
  rw [coeff_regularizedGaussHGFunSeries, coeff_regularizedGaussHGFunSeries, hΓ₁, hΓ₂, hpa,
    hpb, pow_add, add_comm j (n + 1)]
  ring

/-- **DLMF 15.2.3_5** (limit form): `F(a, b; c; z) / Γ(c) → 𝐅(a, b; -n; z)` as
`c → -n` along `𝓝[≠] (-n)`. -/
theorem tendsto_gaussHypergeometric_div_Gamma_neg_nat (a b : ℂ) (n : ℕ) (z : ℂ) :
    Tendsto (fun c => gaussHypergeometric a b c z / Gamma c) (𝓝[≠] (-(n : ℂ)))
      (𝓝 (𝐅 a b (-n) z)) := by
  have hcont : ContinuousAt (fun c => 𝐅 a b c z) (-(n : ℂ)) := by
    by_cases hz : 1 - z ∈ slitPlane
    · exact ((analyticOnNhd_regularizedGaussHypergeometric (a, b, -n, z)
        ⟨trivial, trivial, trivial, hz⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)))
        rfl).continuousAt
    · simp only [regularizedGaussHypergeometric_of_notMem_slitPlane hz]
      exact continuousAt_const
  refine hcont.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
  have hball : Metric.ball (-(n : ℂ)) 1 ∈ 𝓝 (-(n : ℂ)) := Metric.ball_mem_nhds _ one_pos
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with c hc_ball hne
  have hc_ne : ∀ k : ℕ, c ≠ -k := by
    intro k hk
    subst hk
    rcases eq_or_ne k n with rfl | hkn
    · exact hne rfl
    · have hsub : (n : ℤ) - (k : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℝ) ≤ |(((n : ℤ) - (k : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hsub
      have hdist : (1 : ℝ) ≤ dist (-(k : ℂ)) (-(n : ℂ)) := by
        rw [dist_eq_norm,
          show -(k : ℂ) - -(n : ℂ) = (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) by
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            ring,
          Complex.norm_intCast]
        exact h1
      exact hdist.not_gt (by simpa using hc_ball)
  exact (gaussHypergeometric_div_Gamma_eq a b hc_ne z).symm

end Complex

end
