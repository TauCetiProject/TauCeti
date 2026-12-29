/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Robin.Eigenbasis
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The Robin heat kernel on an interval

For a Robin eigenbasis `φ n`, `eig n` of `[0, L]`, the Robin heat kernel is the eigenfunction series

`p_t(x, y) = ∑ₙ exp (-(eig n t / 2)) φ n(x) φ n(y)`,

the spectral form of the heat kernel of `∂_t = ½ ∂²_x` on `[0, L]` with the boundary conditions
`u'(0) = μ u(0)` and `u'(L) = ν u(L)`. This file proves that the series converges uniformly on
`[t₁, ∞) × [0, L]²` for every `t₁ > 0`, that the kernel is continuous on `(0, ∞) × [0, L]²`, and
that it has the Chapman–Kolmogorov property. The heat equation and the behaviour as `t → 0` are not
treated.

The kernel multiplies every Robin eigensolution `v` with eigenvalue `lam` by `exp (-(lam t / 2))`,
whether or not `v` belongs to the chosen eigenbasis
(`TauCeti.IsRobinEigenbasis.integral_robinHeatKernel_mul_of_isRobinEigensolution`), because the
eigenvalues are simple. For `μ = ν = c` this applies to `exp (c x)`, which the flow multiplies by
`exp (c² t / 2)`; for `c = 0` this is conservation of mass for the Neumann kernel. The kernel does
not depend on the eigenbasis, since two of them for the same data differ on `[0, L]` only by the
order and the signs of their functions.

## Main declarations

* `TauCeti.robinHeatKernel`, `TauCeti.robinHeatKernel_comm`: the kernel and its symmetry.
* `TauCeti.IsRobinEigenbasis.tendstoUniformlyOn_robinHeatKernel`,
  `TauCeti.IsRobinEigenbasis.hasSum_robinHeatKernel`: convergence of the series.
* `TauCeti.IsRobinEigenbasis.continuousOn_robinHeatKernel`: joint continuity.
* `TauCeti.IsRobinEigenbasis.hasSum_integral_robinHeatKernel_mul`: the action on an
  integrable function, term by term.
* `TauCeti.IsRobinEigenbasis.integral_robinHeatKernel_mul_of_isRobinEigensolution`,
  `TauCeti.IsRobinEigenbasis.integral_robinHeatKernel_mul_exp`: the action on eigensolutions.
* `TauCeti.IsRobinEigenbasis.robinHeatKernel_eq`: independence of the eigenbasis.
* `TauCeti.IsRobinEigenbasis.integral_robinHeatKernel_mul`: the Chapman–Kolmogorov identity.
* `TauCeti.IsRobinEigenbasis.hasSum_integral_robinHeatKernel_sq`: the spectral expansion
  of the spatial square integral.

## References

* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, Definition 4.1 and (100)–(101).
* I. Corwin, H. Shen, *Open ASEP in the weakly asymmetric regime*, Comm. Pure Appl. Math. 71 (2018),
  arXiv:1610.04931, Definition 2.5 (the kernel on `[0, 1]`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {L μ ν lam : ℝ} {φ φ' : ℕ → ℝ → ℝ} {eig eig' : ℕ → ℝ} {t t₁ r x y : ℝ} {v : ℝ → ℝ}

/-- The **Robin heat kernel** of `∂_t = ½ ∂²_x` as the eigenfunction series
`p_t(x, y) = ∑ₙ exp (-(eig n t / 2)) φ n(x) φ n(y)`. It is meant for a Robin eigenbasis `φ`, `eig`,
`t > 0` and `x, y ∈ [0, L]`, where the series converges
(`IsRobinEigenbasis.hasSum_robinHeatKernel`). -/
def robinHeatKernel (φ : ℕ → ℝ → ℝ) (eig : ℕ → ℝ) (t x y : ℝ) : ℝ :=
  ∑' n, Real.exp (-(eig n * t / 2)) * (φ n x * φ n y)

/-- The Robin heat kernel is the sum of its eigenfunction series. -/
theorem robinHeatKernel_def (φ : ℕ → ℝ → ℝ) (eig : ℕ → ℝ) (t x y : ℝ) :
    robinHeatKernel φ eig t x y = ∑' n, Real.exp (-(eig n * t / 2)) * (φ n x * φ n y) := (rfl)

/-- The Robin heat kernel is symmetric in its two space variables. -/
theorem robinHeatKernel_comm (φ : ℕ → ℝ → ℝ) (eig : ℕ → ℝ) (t x y : ℝ) :
    robinHeatKernel φ eig t x y = robinHeatKernel φ eig t y x := by
  simp only [robinHeatKernel_def, mul_comm (φ _ x)]

namespace IsRobinEigenbasis

/-- For fixed `t > 0` the terms of the series are bounded on `[0, L]²` by a summable sequence: with
`s = eig n + c`, the exponential is at most `exp (c t / 2) · 8 / (s t)²` and `|φ n(x) φ n(y)|` is at
most `C s`, and `1 / s` is summable over `n`. -/
private theorem exists_summable_bound (h : IsRobinEigenbasis L μ ν φ eig) (ht : 0 < t) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      ‖Real.exp (-(eig n * t / 2)) * (φ n x * φ n y)‖ ≤ u n := by
  obtain ⟨c, C, hpos, hsum, hC⟩ := h.exists_summable_inv_and_sq_le
  refine ⟨fun n ↦ Real.exp (c * t / 2) * (8 / t ^ 2) * C * (eig n + c)⁻¹, hsum.mul_left _,
    fun n x hx y hy ↦ ?_⟩
  set s := eig n + c with hs
  have hs0 : 0 < s := hpos n
  have hφ : |φ n x * φ n y| ≤ C * s := by
    have h1 := hC n x hx
    have h2 := hC n y hy
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (φ n x + φ n y)],
      by nlinarith [sq_nonneg (φ n x - φ n y)]⟩
  have hz : 0 < s * t / 2 := by positivity
  have hexp : Real.exp (-(eig n * t / 2)) ≤ Real.exp (c * t / 2) * (8 / (s ^ 2 * t ^ 2)) := by
    have e1 : -(eig n * t / 2) = c * t / 2 + -(s * t / 2) := by rw [hs]; ring
    rw [e1, Real.exp_add]
    gcongr
    refine (exp_neg_le_factorial_div_pow hz 2).trans_eq ?_
    rw [Nat.factorial_two]
    push_cast
    field_simp
    norm_num
  rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
  calc Real.exp (-(eig n * t / 2)) * |φ n x * φ n y|
      ≤ Real.exp (c * t / 2) * (8 / (s ^ 2 * t ^ 2)) * (C * s) := by gcongr
    _ = Real.exp (c * t / 2) * (8 / t ^ 2) * C * s⁻¹ := by field_simp

/-- For `t > 0` the eigenfunction series of the Robin heat kernel converges on `[0, L]²`. -/
theorem hasSum_robinHeatKernel (h : IsRobinEigenbasis L μ ν φ eig) (ht : 0 < t)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    HasSum (fun n ↦ Real.exp (-(eig n * t / 2)) * (φ n x * φ n y))
      (robinHeatKernel φ eig t x y) := by
  obtain ⟨u, hu, hle⟩ := h.exists_summable_bound ht
  exact (Summable.of_norm_bounded hu fun n ↦ hle n x hx y hy).hasSum

/-- **Uniform convergence of the eigenfunction series** of the Robin heat kernel on
`[t₁, ∞) × [0, L]²`, for every `t₁ > 0`. -/
theorem tendstoUniformlyOn_robinHeatKernel (h : IsRobinEigenbasis L μ ν φ eig) (ht₁ : 0 < t₁) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ × ℝ) ↦ ∑ n ∈ Finset.range N,
        Real.exp (-(eig n * p.1 / 2)) * (φ n p.2.1 * φ n p.2.2))
      (fun p ↦ robinHeatKernel φ eig p.1 p.2.1 p.2.2) atTop
      (Ici t₁ ×ˢ (Icc 0 L ×ˢ Icc 0 L)) := by
  obtain ⟨u, hu, hle⟩ := h.exists_summable_bound ht₁
  refine tendstoUniformlyOn_tsum_nat_eventually hu ?_
  -- For a nonnegative eigenvalue the exponential is largest at `t = t₁`.
  filter_upwards [h.tendsto_eig.eventually_ge_atTop 0] with n hn p hp
  refine le_trans ?_ (hle n p.2.1 hp.2.1 p.2.2 hp.2.2)
  rw [norm_mul, norm_mul _ (φ n p.2.1 * φ n p.2.2), Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have : t₁ ≤ p.1 := hp.1
  gcongr

/-- The Robin heat kernel is jointly continuous on `(0, ∞) × [0, L]²`. -/
theorem continuousOn_robinHeatKernel (h : IsRobinEigenbasis L μ ν φ eig) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ robinHeatKernel φ eig p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Icc 0 L ×ˢ Icc 0 L)) := by
  intro p hp
  have hp0 : 0 < p.1 := hp.1
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ robinHeatKernel φ eig p.1 p.2.1 p.2.2)
      (Ici (p.1 / 2) ×ˢ (Icc 0 L ×ˢ Icc 0 L)) := by
    refine (h.tendstoUniformlyOn_robinHeatKernel (half_pos hp0)).continuousOn
      (Frequently.of_forall fun N ↦ Continuous.continuousOn ?_)
    have := h.continuous
    fun_prop
  refine (hcont p ⟨(half_lt_self hp0).le, hp.2⟩).mono_of_mem_nhdsWithin ?_
  have h1 : (Ici (p.1 / 2) ×ˢ (univ : Set (ℝ × ℝ))) ∈ 𝓝 p :=
    prod_mem_nhds (Ici_mem_nhds (half_lt_self hp0)) univ_mem
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq hq'
  exact ⟨hq.1, hq'.2⟩

/-- **The Robin heat flow in the eigenbasis.** For `t > 0`, `x ∈ [0, L]` and `g` integrable on
`(0, L)`, the integral `∫₀ᴸ p_t(x, y) g(y) dy` is the sum of
`exp (-(eig n t / 2)) φ n(x) ∫₀ᴸ φ n(y) g(y) dy`. -/
theorem hasSum_integral_robinHeatKernel_mul (h : IsRobinEigenbasis L μ ν φ eig) (ht : 0 < t)
    (hx : x ∈ Icc 0 L) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 L) :
    HasSum (fun n ↦ Real.exp (-(eig n * t / 2)) * (φ n x * ∫ y in (0 : ℝ)..L, φ n y * g y))
      (∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y * g y) := by
  obtain ⟨u, hu, hle⟩ := h.exists_summable_bound ht
  have hIcc : uIoc 0 L ⊆ Icc 0 L := by
    rw [uIoc_of_le h.pos.le]
    exact Ioc_subset_Icc_self
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun y ↦ Real.exp (-(eig n * t / 2)) * (φ n x * φ n y) * g y)
      (volume.restrict (uIoc 0 L)) :=
    (((h.continuous n).const_mul _).const_mul _).aestronglyMeasurable.mul
      hg.def'.aestronglyMeasurable
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n y ↦ u n * ‖g y‖) hmeas
    (fun n ↦ .of_forall fun y hy ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hle n x hx y (hIcc hy)) (norm_nonneg _))
    (.of_forall fun y _ ↦ hu.mul_right ‖g y‖)
    (by simpa only [tsum_mul_right] using hg.norm.const_mul (∑' n, u n))
    (.of_forall fun y hy ↦ (h.hasSum_robinHeatKernel ht hx (hIcc hy)).mul_right (g y))
  refine hsum.congr_fun fun n ↦ ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- The Robin heat flow multiplies `φ n` by `exp (-(eig n t / 2))`. -/
private theorem integral_robinHeatKernel_mul_self (h : IsRobinEigenbasis L μ ν φ eig) (ht : 0 < t)
    (hx : x ∈ Icc 0 L) (n : ℕ) :
    ∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y * φ n y =
      Real.exp (-(eig n * t / 2)) * φ n x := by
  refine (h.hasSum_integral_robinHeatKernel_mul ht hx
    ((h.continuous n).intervalIntegrable _ _)).unique ?_
  simp only [h.integral_mul]
  convert hasSum_ite_eq n (Real.exp (-(eig n * t / 2)) * φ n x) using 2 with m
  split_ifs with hm
  · rw [hm, mul_one]
  · rw [mul_zero, mul_zero]

/-- **The Robin heat flow of an eigensolution.** If `v` is a Robin eigensolution with eigenvalue
`lam` for the same boundary data, then `∫₀ᴸ p_t(x, y) v(y) dy = exp (-(lam t / 2)) v(x)` for `t > 0`
and `x ∈ [0, L]`. -/
theorem integral_robinHeatKernel_mul_of_isRobinEigensolution (h : IsRobinEigenbasis L μ ν φ eig)
    (hv : IsRobinEigensolution L μ ν lam v) (ht : 0 < t) (hx : x ∈ Icc 0 L) :
    ∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y * v y = Real.exp (-(lam * t / 2)) * v x := by
  by_cases h0 : v 0 = 0
  · have hz := hv.eqOn_zero h0
    rw [hz hx, Pi.zero_apply, mul_zero]
    refine intervalIntegral.integral_zero_ae (.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le h.pos.le] at hy
    rw [hz (Ioc_subset_Icc_self hy), Pi.zero_apply, mul_zero]
  -- Otherwise `v` is on `[0, L]` a multiple of the function with the same eigenvalue.
  obtain ⟨n, rfl⟩ := h.exists_eig_eq hv h0
  have hprop {y : ℝ} (hy : y ∈ Icc 0 L) := (h.isRobinEigensolution n).apply_zero_mul_eq hv hy
  refine mul_left_cancel₀ (h.apply_zero_ne_zero n) ?_
  calc φ n 0 * ∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y * v y
      = v 0 * ∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y * φ n y := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le h.pos.le] at hy
        linear_combination robinHeatKernel φ eig t x y * hprop hy
    _ = φ n 0 * (Real.exp (-(eig n * t / 2)) * v x) := by
        rw [h.integral_robinHeatKernel_mul_self ht hx]
        linear_combination -Real.exp (-(eig n * t / 2)) * hprop hx

/-- **The exponential eigenfunction.** For `μ = ν = c` the Robin heat flow multiplies `exp (c x)` by
`exp (c² t / 2)`. For `c = 0` this is conservation of mass for the Neumann heat kernel. -/
theorem integral_robinHeatKernel_mul_exp {c : ℝ} (h : IsRobinEigenbasis L c c φ eig) (ht : 0 < t)
    (hx : x ∈ Icc 0 L) :
    ∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y * Real.exp (c * y) =
      Real.exp (c ^ 2 * t / 2) * Real.exp (c * x) := by
  rw [h.integral_robinHeatKernel_mul_of_isRobinEigensolution (isRobinEigensolution_exp L c) ht hx]
  ring_nf

/-- **The Robin heat kernel does not depend on the eigenbasis**: two Robin eigenbases for the same
boundary data have the same kernel on `[0, L]²`, because they differ there only by the order and the
signs of their functions. -/
theorem robinHeatKernel_eq (h : IsRobinEigenbasis L μ ν φ eig)
    (h' : IsRobinEigenbasis L μ ν φ' eig') (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    robinHeatKernel φ eig t x y = robinHeatKernel φ' eig' t x y := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv_eig_eq h'
  rw [robinHeatKernel_def, robinHeatKernel_def, ← σ.tsum_eq]
  exact tsum_congr fun n ↦ by rw [hσ, h.apply_mul_apply_eq h' (hσ n).symm hx hy]

/-- **The Chapman–Kolmogorov identity** `∫₀ᴸ p_r(x, z) p_t(z, y) dz = p_(r+t)(x, y)` for
`r, t > 0`. -/
theorem integral_robinHeatKernel_mul (h : IsRobinEigenbasis L μ ν φ eig) (hr : 0 < r) (ht : 0 < t)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    ∫ z in (0 : ℝ)..L, robinHeatKernel φ eig r x z * robinHeatKernel φ eig t z y =
      robinHeatKernel φ eig (r + t) x y := by
  have hcont : ContinuousOn (robinHeatKernel φ eig t y) (Icc 0 L) :=
    h.continuousOn_robinHeatKernel.comp (f := fun z ↦ (t, y, z)) (by fun_prop)
      fun _ hz ↦ ⟨ht, hy, hz⟩
  have h1 := h.hasSum_integral_robinHeatKernel_mul hr hx
    (hcont.intervalIntegrable_of_Icc h.pos.le)
  simp only [robinHeatKernel_comm φ eig t _ y]
  refine h1.unique ((h.hasSum_robinHeatKernel (add_pos hr ht) hx hy).congr_fun fun n ↦ ?_)
  simp only [mul_comm (φ n _) (robinHeatKernel φ eig t y _)]
  rw [h.integral_robinHeatKernel_mul_of_isRobinEigensolution (h.isRobinEigensolution n) ht hy,
    show -(eig n * (r + t) / 2) = -(eig n * r / 2) + -(eig n * t / 2) by ring, Real.exp_add]
  ring

/-- Spectral expansion of the spatial square integral at positive time. -/
theorem hasSum_integral_robinHeatKernel_sq (h : IsRobinEigenbasis L μ ν φ eig)
    (ht : 0 < t) (hx : x ∈ Icc 0 L) :
    HasSum (fun n ↦ Real.exp (-(eig n * t)) * φ n x ^ 2)
      (∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y ^ 2) := by
  have heq := h.integral_robinHeatKernel_mul ht ht hx hx
  simp only [robinHeatKernel_comm φ eig t _ x, ← sq] at heq
  rw [heq]
  refine (h.hasSum_robinHeatKernel (add_pos ht ht) hx hx).congr_fun fun n ↦ ?_
  rw [sq, mul_add, add_self_div_two]

end IsRobinEigenbasis

end TauCeti
