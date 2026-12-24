/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.QCalculus.FormalProduct
public import TauCeti.RingTheory.QCalculus.FormalProgression
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Taylor series of q-Pochhammer products

The finite q-Pochhammer product `(a; q)_n` of analytic functions is analytic, and its Taylor series
is the finite q-Pochhammer product of their Taylor series. On the unit disc the infinite products
`(z^r; z^d)_∞` are locally uniform limits of their finite products, so their Taylor series at `0`
are the coefficientwise limits of those of `(z^r; z^d)_N`: the formal residue products. In the same
way the Taylor series at `0` of `(a z; z)_∞ = ∏_{n ≥ 1} (1 - a zⁿ)`, for a constant `a`, is the
formal product `TauCeti.formalQPochhammerTail a`.

## Main results

* `AnalyticAt.qPochhammer`: `(a; q)_n` is analytic where `a` and `q` are.
* `TauCeti.taylorSeries_qPochhammer`: the Taylor series of `(a; q)_n` for analytic `a` and `q`.
* `TauCeti.differentiableOn_prod_tprod_one_sub_pow_mul_pow`: `∏_{r ∈ s} (z^r; z^d)_∞` is
  holomorphic on the unit disc.
* `TauCeti.taylorSeries_prod_tprod_one_sub_pow_mul_pow`: the Taylor series at `0` of
  `∏_{r ∈ s} (z^r; z^d)_∞` is the formal residue product.
* `TauCeti.taylorSeries_tprod_one_sub_mul_pow_succ`: the Taylor series at `0` of `(a z; z)_∞` is
  the formal product `∏_{n ≥ 1} (1 - a Xⁿ)`.
-/

public section

open Filter Finset Metric PowerSeries

namespace TauCeti

section Analytic

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing B] [NormedAlgebra 𝕜 B]
  {a q : 𝕜 → B} {z₀ : 𝕜}

/-- A finite q-Pochhammer product of analytic functions is analytic. -/
@[fun_prop]
theorem _root_.AnalyticAt.qPochhammer (ha : AnalyticAt 𝕜 a z₀) (hq : AnalyticAt 𝕜 q z₀) (n : ℕ) :
    AnalyticAt 𝕜 (fun z ↦ TauCeti.qPochhammer (a z) (q z) n) z₀ := by
  induction n with
  | zero => simpa using analyticAt_const
  | succ n ih =>
    simp only [qPochhammer_succ]
    exact ih.mul (analyticAt_const.sub (ha.mul (hq.pow n)))

/-- The Taylor series of the finite q-Pochhammer product `(a; q)_n` of analytic functions is the
finite q-Pochhammer product of their Taylor series. -/
@[simp]
theorem taylorSeries_qPochhammer (ha : AnalyticAt 𝕜 a z₀) (hq : AnalyticAt 𝕜 q z₀) (n : ℕ) :
    taylorSeries (fun z ↦ qPochhammer (a z) (q z) n) z₀ =
      qPochhammer (taylorSeries a z₀) (taylorSeries q z₀) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hP := ha.qPochhammer hq n
    have hf := ha.mul (hq.pow n)
    have h₁ : AnalyticAt 𝕜 (fun _ : 𝕜 ↦ (1 : B)) z₀ := analyticAt_const
    have h := taylorSeries_mul hP (h₁.sub hf)
    have h₂ := taylorSeries_sub h₁ hf
    have h₃ := taylorSeries_mul ha (hq.pow n)
    have h₄ := taylorSeries_pow hq n
    simp only [Pi.mul_def, Pi.sub_def, Pi.pow_def] at h h₂ h₃ h₄
    simp only [qPochhammer_succ]
    rw [h, h₂, h₃, h₄, ih, taylorSeries_const, map_one]

end Analytic

section Disc

/-- The single-progression product `(z^r; z^d)_∞` is holomorphic on the unit disc. -/
private theorem differentiableOn_tprod_one_sub_pow_mul_pow (r : ℕ) (d : ℕ+) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n)) (ball 0 1) :=
  differentiableOn_tprod_one_sub_mul_pow isOpen_ball (by fun_prop) (by fun_prop)
    fun _ hz ↦ norm_pow_lt_one (mem_ball_zero_iff.mp hz) d.ne_zero

private theorem taylorSeries_tprod_one_sub_pow_mul_pow (r : ℕ) (d : ℕ+) :
    taylorSeries (fun z : ℂ ↦ ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n)) 0 =
      formalQPochhammerResidueProduct ℂ {r} d := by
  refine (tendstoLocallyUniformlyOn_qPochhammer isOpen_ball (by fun_prop) (by fun_prop)
    fun _ hz ↦ norm_pow_lt_one (mem_ball_zero_iff.mp hz) d.ne_zero)
    |>.taylorSeries_eq_of_eventually_coeff_eq
    (.of_forall fun N ↦ fun z _ ↦ ((analyticAt_id.pow r).qPochhammer (analyticAt_id.pow _)
      N).differentiableAt.differentiableWithinAt) isOpen_ball (mem_ball_self one_pos) fun k ↦ ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  rw [taylorSeries_qPochhammer (analyticAt_id.pow r) (analyticAt_id.pow _), taylorSeries_pow_id,
    taylorSeries_pow_id, coeff_formalQPochhammerResidueProduct_eq_prod_qPochhammer {r} d
      (hN.trans_le (Nat.le_mul_of_pos_left N d.pos)), prod_singleton]

/-- The product `∏_{r ∈ s} (z^r; z^d)_∞` is holomorphic on the unit disc. -/
theorem differentiableOn_prod_tprod_one_sub_pow_mul_pow (s : Finset ℕ) (d : ℕ+) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏ r ∈ s, ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n))
      (ball 0 1) :=
  DifferentiableOn.fun_finsetProd fun r _ ↦ differentiableOn_tprod_one_sub_pow_mul_pow r d

/-- **Taylor series of a residue product.** The Taylor series at `0` of the holomorphic function
`∏_{r ∈ s} (z^r; z^d)_∞ = ∏_{r ∈ s} ∏_{n ≥ 0} (1 - z^(r + d n))` on the unit disc is the formal
residue product `∏_{r ∈ s} ∏_{n ≥ 0} (1 - X^(r + d n))`. -/
theorem taylorSeries_prod_tprod_one_sub_pow_mul_pow (s : Finset ℕ) (d : ℕ+) :
    taylorSeries (fun z : ℂ ↦ ∏ r ∈ s, ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n)) 0 =
      formalQPochhammerResidueProduct ℂ s d := by
  have h := taylorSeries_prod s (f := fun r (z : ℂ) ↦ ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n))
    (a := 0) fun r _ ↦ (differentiableOn_tprod_one_sub_pow_mul_pow r d).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  simp only [Finset.prod_fn] at h
  rw [h, ← prod_formalQPochhammerResidueProduct_singleton]
  exact prod_congr rfl fun r _ ↦ taylorSeries_tprod_one_sub_pow_mul_pow r d

/-- The product `(a z; z)_∞ = ∏_{n ≥ 1} (1 - a zⁿ)` is holomorphic on the unit disc. -/
theorem differentiableOn_tprod_one_sub_mul_pow_succ (a : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏' n : ℕ, (1 - a * z ^ (n + 1))) (ball 0 1) := by
  simpa only [pow_succ', mul_assoc] using
    differentiableOn_tprod_one_sub_mul_pow (a := fun z ↦ a * z) (q := fun z ↦ z) isOpen_ball
      (by fun_prop) (by fun_prop) fun _ hz ↦ mem_ball_zero_iff.mp hz

/-- The Taylor series at `0` of the holomorphic function `(a z; z)_∞ = ∏_{n ≥ 1} (1 - a zⁿ)` on the
unit disc is the formal product `∏_{n ≥ 1} (1 - a Xⁿ)`. -/
theorem taylorSeries_tprod_one_sub_mul_pow_succ (a : ℂ) :
    taylorSeries (fun z : ℂ ↦ ∏' n : ℕ, (1 - a * z ^ (n + 1))) 0 = formalQPochhammerTail a := by
  have ha : AnalyticAt ℂ (fun z ↦ a * z) 0 := by fun_prop
  have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hT : taylorSeries (fun z ↦ a * z) 0 = C a * X := by
    simpa [Pi.mul_def] using
      taylorSeries_mul (analyticAt_const (v := a)) hid
  have h := tendstoLocallyUniformlyOn_qPochhammer (a := fun z ↦ a * z) (q := fun z ↦ z)
    isOpen_ball (by fun_prop) (by fun_prop) fun _ hz ↦ mem_ball_zero_iff.mp hz
  simp only [mul_assoc, ← pow_succ'] at h
  refine h.taylorSeries_eq_of_eventually_coeff_eq
    (.of_forall fun N z _ ↦ (AnalyticAt.qPochhammer (by fun_prop) (by fun_prop)
      N).differentiableAt.differentiableWithinAt) isOpen_ball (mem_ball_self one_pos) fun k ↦ ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  rw [taylorSeries_qPochhammer ha hid, hT, taylorSeries_id,
    coeff_formalQPochhammerTail_of_le a hN]

end Disc

end TauCeti
