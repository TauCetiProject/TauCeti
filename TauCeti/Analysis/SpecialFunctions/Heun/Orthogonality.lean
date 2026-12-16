/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Lagrange identity for Heun's equation and orthogonality on `[0, 1]`

With `ε = α + β + 1 - γ - δ`, Heun's equation with accessory parameter `q` is the eigenvalue
equation `D w = q w` of the operator

`D w = z (z - 1) (z - a) w'' + (γ (z - 1) (z - a) + δ z (z - a) + ε z (z - 1)) w' + αβ z w`.

On `(0, 1)`, with `p(t) = t ^ γ (1 - t) ^ δ (a - t) ^ ε` and
`ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`, it satisfies the Lagrange identity
`(p (g f' - f g'))' = ρ (g D f - f D g)`. If `f` and `g` solve the equation for `q ≠ q'` and are
analytic on `[0, 1]`, including the singular points `0` and `1`, then for `Re γ > 0` and `Re δ > 0`
the function `p (g f' - f g')` vanishes at both endpoints, and integration gives
`(q - q') ∫₀¹ ρ f g = 0`.

For `1 < ‖a‖` this applies to the local solutions `Hl(a, q; α, β, γ, δ; ·)` at `0` that are also
analytic at `1`, the Heun functions relative to `{0, 1}`.

## Main definitions

* `TauCeti.IsHeunEigenvalue01 a α β γ δ q`: the local solution at `0` with accessory parameter `q`
  continues analytically to the disc `‖z‖ < ‖a‖`.

## Main results

* `TauCeti.isHeunSolutionOn_iff_eq_mul`: Heun's equation in the form `D w = q w`.
* `TauCeti.hasDerivAt_heunWeight_mul_wronskian`: the Lagrange identity.
* `TauCeti.integral_heunWeight_mul_mul_eq_zero`: solutions analytic on `[0, 1]` with distinct
  accessory parameters are orthogonal.
* `TauCeti.IsHeunSolutionOn.of_analyticOnNhd`: the analytic continuation of a solution is a
  solution.
* `TauCeti.IsHeunEigenvalue01.exists_isHeunSolutionOn`: the continuation of the local solution
  solves Heun's equation.
* `TauCeti.heun_orthogonal_Icc`: Heun functions relative to `{0, 1}` with distinct eigenvalues are
  orthogonal on `[0, 1]`.

## Implementation notes

The weight has the factor `(a - t) ^ (ε - 1)` with the principal power, where DLMF 31.9.2 has
`(t - a) ^ (ε - 1)`. For `a ∉ [0, 1]` the branch does not matter for the orthogonality: for real
`a < 0` the base `a - t` lies on the branch cut for all `t ∈ [0, 1]`, and the power is still smooth
in the real variable `t`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §5.2, (5.2.1)–(5.2.12), pp. 60–61.
* *NIST Digital Library of Mathematical Functions*, §31.4 and 31.9.1–31.9.2.

The definition `IsHeunEigenvalue01` is adapted from `DLMF/Heun/HeunFunctions.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Complex Metric MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {a q q' α β γ δ : ℂ}

/-! ### The Lagrange identity -/

/-- Off the points `0`, `1` and `a`, Heun's equation is the eigenvalue equation `D w = q w` of the
operator
`D w = z (z - 1) (z - a) w'' + (γ (z - 1) (z - a) + δ z (z - a) + ε z (z - 1)) w' + αβ z w`
(DLMF 31.10.4). -/
theorem isHeunSolutionOn_iff_eq_mul {w : ℂ → ℂ} {U : Set ℂ} (hU : U ⊆ {0, 1, a}ᶜ) :
    IsHeunSolutionOn a q α β γ δ w U ↔ DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
      z * (z - 1) * (z - a) * deriv (deriv w) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) * deriv w z +
        α * β * z * w z = q * w z := by
  rw [isHeunSolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  have h := hU hz
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h.2.1
  have ha : z - a ≠ 0 := sub_ne_zero.mpr h.2.2
  have h0 := h.1
  rw [← mul_right_inj' (mul_ne_zero (mul_ne_zero h0 h1) ha), mul_zero, ← sub_eq_zero (a := _ + _)]
  refine Eq.congr_left ?_
  field_simp
  ring

/-- With `p(t) = t ^ γ (1 - t) ^ δ (a - t) ^ ε` and
`ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`, one has `p(t) = ρ(t) t (1 - t) (a - t)`
for real `t` different from `0`, `1` and `a`. -/
private theorem heunWeight_eq {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) (hat : a ≠ t) (ε : ℂ) :
    (t : ℂ) ^ γ * (1 - t) ^ δ * (a - t) ^ ε =
      (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (ε - 1) * (t * (1 - t) * (a - t)) := by
  rw [← mul_cpow_sub_one (ofReal_ne_zero.mpr h0) γ,
    ← mul_cpow_sub_one (sub_ne_zero.mpr (by exact_mod_cast h1.symm : (1 : ℂ) ≠ t)) δ,
    ← mul_cpow_sub_one (sub_ne_zero.mpr hat) ε]
  ring

/-- The derivative of `p(t) = t ^ γ (1 - t) ^ δ (a - t) ^ ε` at a real `t` different from `0`, `1`
and `a` is `ρ(t) (γ (t - 1) (t - a) + δ t (t - a) + ε t (t - 1))`, where
`ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`. -/
private theorem hasDerivAt_heunWeight {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) (hat : a ≠ t) (ε : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - x) ^ δ * (a - x) ^ ε)
      ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (ε - 1) *
        (γ * (t - 1) * (t - a) + δ * t * (t - a) + ε * t * (t - 1))) t := by
  have h1' : (1 : ℂ) ≠ t := by exact_mod_cast h1.symm
  have hγ : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ γ) (γ * (t : ℂ) ^ (γ - 1)) t := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · simpa using hasDerivAt_const t (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const h0 hγ
  refine ((hγ.fun_mul (hasDerivAt_const_sub_ofReal_cpow_const h1' δ)).fun_mul
    (hasDerivAt_const_sub_ofReal_cpow_const hat ε)).congr_deriv ?_
  rw [← mul_cpow_sub_one (ofReal_ne_zero.mpr h0) γ,
    ← mul_cpow_sub_one (sub_ne_zero.mpr h1') δ, ← mul_cpow_sub_one (sub_ne_zero.mpr hat) ε]
  ring

/-- **The Lagrange identity** for Heun's equation. Let
`D w = t (t - 1) (t - a) w'' + (γ (t - 1) (t - a) + δ t (t - a) + ε t (t - 1)) w' + αβ t w`,
`p(t) = t ^ γ (1 - t) ^ δ (a - t) ^ ε` and
`ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`. At a real `t` different from `0`, `1`
and `a` at which the complex-valued functions `f` and `g` of a real variable are twice
differentiable, `(p (g f' - f g'))' = ρ (g D f - f D g)`. The functions `f'` and `g'` need to be the
derivatives of `f` and `g` only at `t`. -/
theorem hasDerivAt_heunWeight_mul_wronskian {f g f' g' : ℝ → ℂ} {f'' g'' : ℂ} {t : ℝ}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (hat : a ≠ t) (hf : HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' t)
    (hg : HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g'' t) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - x) ^ δ * (a - x) ^ heunEps α β γ δ *
        (g x * f' x - f x * g' x))
      ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) *
        (g t * (t * (t - 1) * (t - a) * f'' +
            (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) * f' t +
            α * β * t * f t) -
          f t * (t * (t - 1) * (t - a) * g'' +
            (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) * g' t +
            α * β * t * g t))) t := by
  refine ((hasDerivAt_heunWeight h0 h1 hat _).fun_mul
    ((hg.fun_mul hf').fun_sub (hf.fun_mul hg'))).congr_deriv ?_
  rw [heunWeight_eq (γ := γ) (δ := δ) h0 h1 hat]
  ring

/-! ### Orthogonality -/

/-- The weight `t ^ γ (1 - t) ^ δ (a - t) ^ ε` is continuous on `[0, 1]` for `Re γ > 0`, `Re δ > 0`
and `a ∉ [0, 1]`. -/
private theorem continuousOn_heunWeight (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) (ε : ℂ) :
    ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - x) ^ δ * (a - x) ^ ε) (Icc 0 1) := by
  have h (s : ℂ) (hs : 0 < s.re) : Continuous fun x : ℝ ↦ (x : ℂ) ^ s :=
    continuous_ofReal_cpow_const hs
  refine ((h γ hγ).mul ?_).continuousOn.mul fun t ht ↦
    (hasDerivAt_const_sub_ofReal_cpow_const (ha t ht) ε).continuousAt.continuousWithinAt
  simpa [Function.comp_def] using (h δ hδ).comp (continuous_sub_left (1 : ℝ))

/-- The integrand `t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1) f(t)` is integrable on `[0, 1]`
for `f` continuous, `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`. -/
private theorem intervalIntegrable_heunWeight_mul (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) (ε : ℂ) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (ε - 1) * f t) volume 0 1 := by
  have h : ContinuousOn (fun t : ℝ ↦ (a - t) ^ (ε - 1) * f t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (fun t ht ↦ (hasDerivAt_const_sub_ofReal_cpow_const (ha t ht)
      (ε - 1)).continuousAt.continuousWithinAt) hf
  simpa only [mul_assoc] using (betaIntegral_convergent hγ hδ).mul_continuousOn h

/-- **Orthogonality of solutions analytic on `[0, 1]`.** Let `Re γ > 0`, `Re δ > 0` and
`a ∉ [0, 1]`, and let `f` and `g` be analytic on a neighbourhood of `[0, 1]` and solve Heun's
equation on `(0, 1)` with the same `a, α, β, γ, δ` and with accessory parameters `q ≠ q'`. Then `f`
and `g` are orthogonal on `[0, 1]` for the weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`. -/
theorem integral_heunWeight_mul_mul_eq_zero (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q α β γ δ f (ofReal '' Ioo 0 1))
    (hg : IsHeunSolutionOn a q' α β γ δ g (ofReal '' Ioo 0 1)) (hne : q ≠ q') :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) *
      f t * g t = 0 := by
  have hU : ofReal '' Ioo 0 1 ⊆ ({0, 1, a}ᶜ : Set ℂ) := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨by exact_mod_cast ht.1.ne', by exact_mod_cast ht.2.ne,
      (ha t (Ioo_subset_Icc_self ht)).symm⟩
  rw [isHeunSolutionOn_iff_eq_mul hU] at hf hg
  have hcont {h : ℂ → ℂ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ h t) :
      ContinuousOn (fun t : ℝ ↦ h t) (Icc 0 1) := fun t ht ↦
    ((hh t ht).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  -- `P = p (g f' - f g')` vanishes at `0` and at `1` and has the derivative `(q - q') ρ f g`.
  set P : ℝ → ℂ := fun x ↦ (x : ℂ) ^ γ * (1 - x) ^ δ * (a - x) ^ heunEps α β γ δ *
    (g x * deriv f x - f x * deriv g x)
  have hP : ContinuousOn P (Icc 0 1) := (continuousOn_heunWeight hγ hδ ha _).mul
    (((hcont hga).mul (hcont fun t ht ↦ (hfa t ht).deriv)).sub
      ((hcont hfa).mul (hcont fun t ht ↦ (hga t ht).deriv)))
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt P ((q - q') * ((t : ℂ) ^ (γ - 1) *
      (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) * (f t * g t))) t := by
    have ht' := Ioo_subset_Icc_self ht
    refine (hasDerivAt_heunWeight_mul_wronskian ht.1.ne' ht.2.ne (ha t ht')
      (hfa t ht').differentiableAt.hasDerivAt.comp_ofReal
      (hfa t ht').deriv.differentiableAt.hasDerivAt.comp_ofReal
      (hga t ht').differentiableAt.hasDerivAt.comp_ofReal
      (hga t ht').deriv.differentiableAt.hasDerivAt.comp_ofReal).congr_deriv ?_
    rw [hf.2 t (mem_image_of_mem _ ht), hg.2 t (mem_image_of_mem _ ht)]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hP hderiv
    ((intervalIntegrable_heunWeight_mul hγ hδ ha _ ((hcont hfa).mul (hcont hga))).const_mul _)
  have hne0 {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
    rintro rfl
    simp at hs
  have h0 : P 0 = 0 := by simp [P, zero_cpow (hne0 hγ)]
  have h1 : P 1 = 0 := by simp [P, zero_cpow (hne0 hδ)]
  rw [h0, h1, sub_zero, intervalIntegral.integral_const_mul] at hint
  simpa only [mul_assoc] using (mul_eq_zero.mp hint).resolve_left (sub_ne_zero.mpr hne)

/-! ### Heun functions relative to `0` and `1` -/

/-- `q` is an eigenvalue of the Heun-function problem relative to `{0, 1}` (DLMF 31.4): the local
solution `Hl(a, q; α, β, γ, δ; ·)` continues analytically from the unit disc to the disc
`‖z‖ < ‖a‖`. The condition is meant for `1 < ‖a‖`, when it says that the local solution at `0` is
also analytic at the singular point `1`; for `‖a‖ ≤ 1` it always holds. -/
def IsHeunEigenvalue01 (a α β γ δ q : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 ‖a‖) ∧
    ∀ z ∈ ball (0 : ℂ) 1, f z = heunLocal a q α β γ δ z

/-- The defining condition of `IsHeunEigenvalue01`. -/
theorem isHeunEigenvalue01_iff : IsHeunEigenvalue01 a α β γ δ q ↔ ∃ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f (ball 0 ‖a‖) ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = heunLocal a q α β γ δ z :=
  Iff.rfl

/-- For `‖a‖ ≤ 1` the condition `IsHeunEigenvalue01` is void: the local solution is analytic on
`‖z‖ < ‖a‖`. -/
theorem isHeunEigenvalue01_of_norm_le_one (ha : ‖a‖ ≤ 1) : IsHeunEigenvalue01 a α β γ δ q :=
  isHeunEigenvalue01_iff.mpr
    ⟨heunLocal a q α β γ δ, min_eq_right ha ▸ analyticOnNhd_heunLocal, fun _ _ ↦ rfl⟩

/-- A function that is analytic on a preconnected open set `U` and solves Heun's equation on a
nonempty open subset `V ⊆ U` solves it on `U` without the singular points `0`, `1` and `a`. -/
theorem IsHeunSolutionOn.of_analyticOnNhd {w : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHeunSolutionOn a q α β γ δ w V) (hU : IsPreconnected U) (hw : AnalyticOnNhd ℂ w U)
    (hV : IsOpen V) (hVU : V ⊆ U) (hne : V.Nonempty) :
    IsHeunSolutionOn a q α β γ δ w (U \ {0, 1, a}) := by
  -- The equation, cleared of denominators, is the vanishing of a function analytic on `U`.
  set E : ℂ → ℂ := fun z ↦ z * (z - 1) * (z - a) * deriv (deriv w) z +
    (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) * deriv w z +
    α * β * z * w z - q * w z
  have hE : AnalyticOnNhd ℂ E U := fun z hz ↦ by
    have h0 := hw z hz
    have h1 := h0.deriv
    have _ := h1.deriv
    fun_prop
  have hfin : ({0, 1, a} : Set ℂ).Finite := toFinite _
  obtain ⟨z₀, hz₀V, hz₀⟩ := (hfin.countable.dense_compl ℂ).inter_open_nonempty V hV hne
  have h₀ : E =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hV.sdiff hfin.isClosed).mem_nhds ⟨hz₀V, hz₀⟩] with z hz
    exact sub_eq_zero.mpr
      (((isHeunSolutionOn_iff_eq_mul fun _ ↦ And.right).mp (h.mono sdiff_subset)).2 z hz)
  have hE0 := hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (hVU hz₀V) h₀
  exact (isHeunSolutionOn_iff_eq_mul fun _ ↦ And.right).mpr
    ⟨hw.differentiableOn.mono sdiff_subset, fun z hz ↦ sub_eq_zero.mp (hE0 hz.1)⟩

/-- **Heun functions.** For `γ ∉ {0, -1, -2, …}`, if `q` is an eigenvalue relative to `{0, 1}` then
the local solution at `0` has an analytic continuation `f` to the disc `‖z‖ < ‖a‖`, which solves
Heun's equation there off `0` and `1`. -/
theorem IsHeunEigenvalue01.exists_isHeunSolutionOn (h : IsHeunEigenvalue01 a α β γ δ q)
    (hγ : ∀ n : ℕ, γ ≠ -n) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 ‖a‖) ∧ EqOn f (heunLocal a q α β γ δ) (ball 0 1) ∧
      IsHeunSolutionOn a q α β γ δ f (ball 0 ‖a‖ \ {0, 1}) := by
  obtain ⟨f, hfa, hfe⟩ := isHeunEigenvalue01_iff.mp h
  refine ⟨f, hfa, hfe, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [isHeunSolutionOn_iff, differentiableOn_empty]
  have hr : 0 < min 1 ‖a‖ := lt_min one_pos (norm_pos_iff.mpr ha)
  have hopen : IsOpen (ball (0 : ℂ) (min 1 ‖a‖) \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine (((isHeunSolutionOn_heunLocal hγ).congr hopen fun z hz ↦
      (hfe z (ball_subset_ball (min_le_left _ _) hz.1)).symm).of_analyticOnNhd
    (convex_ball 0 ‖a‖).isPreconnected hfa hopen
    (sdiff_subset.trans (ball_subset_ball (min_le_right _ _)))
    ⟨((min 1 ‖a‖ / 2 : ℝ) : ℂ), ?_⟩).mono fun z hz ↦ ⟨hz.1, ?_⟩
  · refine ⟨?_, by simpa using hr.ne'⟩
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  · have : z ≠ a := by
      rintro rfl
      simpa using hz.1
    simpa [this] using hz.2

/-- **Orthogonality of Heun functions on `[0, 1]`** (DLMF 31.9.1–31.9.2). For `1 < ‖a‖`,
`Re γ > 0` and `Re δ > 0`, the local solutions `Hl(a, q; α, β, γ, δ; t)` of two distinct eigenvalues
relative to `{0, 1}` are orthogonal on `[0, 1]` with the weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`. -/
theorem heun_orthogonal_Icc (ha : 1 < ‖a‖) (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (hq : IsHeunEigenvalue01 a α β γ δ q) (hq' : IsHeunEigenvalue01 a α β γ δ q') (hne : q ≠ q') :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - (t : ℂ)) ^ (δ - 1) *
      (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * heunLocal a q' α β γ δ t = 0 := by
  have hγ' (n : ℕ) : γ ≠ -n := by
    rintro rfl
    simp only [neg_re, natCast_re, Left.neg_pos_iff] at hγ
    exact hγ.not_ge n.cast_nonneg
  obtain ⟨f, hfa, hfe, hf⟩ := hq.exists_isHeunSolutionOn hγ'
  obtain ⟨g, hga, hge, hg⟩ := hq'.exists_isHeunSolutionOn hγ'
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) ∈ ball 0 ‖a‖ := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1]
    exact ht.2.trans_lt ha
  have hsub : ofReal '' Ioo 0 1 ⊆ ball (0 : ℂ) ‖a‖ \ {0, 1} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hmem (Ioo_subset_Icc_self ht), ?_⟩
    simp [ht.1.ne', ht.2.ne]
  rw [← integral_heunWeight_mul_mul_eq_zero hγ hδ (fun t ht hat ↦ by simpa [← hat] using hmem ht)
    (fun t ht ↦ hfa t (hmem ht)) (fun t ht ↦ hga t (hmem ht)) (hf.mono hsub) (hg.mono hsub) hne]
  -- The continuations agree with the local solutions on `[0, 1)`.
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  have hball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]
    exact lt_of_le_of_ne ht.2 ht1
  rw [hfe hball, hge hball]

end TauCeti
