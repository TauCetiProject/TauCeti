/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Schrödinger system for a bounded kernel

Let `μ` and `ν` be finite measures of equal mass on `X` and `Y`, and let `g : X × Y → ℝ` be a
bounded measurable function. The *Schrödinger system* asks for potentials `φ` on `X` and `ψ` on `Y`
such that `exp (φ(x) + ψ(y) + g(x, y))` is the density, against `μ.prod ν`, of a coupling of `μ` and
`ν`; that is,

`φ x = -log ∫ exp (g (x, y) + ψ y) dν(y)` and `ψ y = -log ∫ exp (g (x, y) + φ x) dμ(x)`

for `μ`-almost every `x` and `ν`-almost every `y`.

This file proves that the system has a solution by bounded measurable potentials
(`TauCeti.exists_isCoupling_withDensity_exp_add`), and that the Sinkhorn iteration converges to
one at a geometric rate (`TauCeti.exists_sinkhornSweep_eq_self_and_abs_iterate_sub_le`). The two
equations are the two half-steps of the iteration, so a fixed point of a full sweep is a solution.

A half-step contracts the oscillation `sup (u - v) - inf (u - v)` of the difference of two
potentials by the factor `tanh (Δ / 4)`, where `Δ` bounds the cross differences
`g (x, y) + g (x', y') - g (x, y') - g (x', y)` of the kernel. This is Birkhoff's contraction
theorem for the positive kernel `exp g`, in the logarithmic coordinates of Hilbert's projective
metric; it reduces to the same scalar estimate `TauCeti.log_cross_ratio_le_tanh_mul_log` as its
version for matrices in `TauCeti/Data/Matrix/BirkhoffContraction.lean`. If `g` takes values in
`[a, b]`, then `Δ ≤ 2 * (b - a)` and the factor is `tanh ((b - a) / 2)`.

Oscillations do not see additive constants. When `μ` and `ν` have the same mass, the density
produced by a sweep has that mass, so the change of the potential under a sweep takes values of
both signs and is bounded by its oscillation. The iterates themselves, with no normalisation, are
therefore a Cauchy sequence for the uniform distance.

The solution identifies the minimizers of the two entropic transport problems of
`TauCeti/MeasureTheory/OptimalTransport/Entropic/Basic.lean` when the log-density of the reference
measure is bounded.

* For a reference measure `R` with density `exp g` against `μ.prod ν`, the Schrödinger minimizer has
  density `exp (φ(x) + ψ(y))` against `R`
  (`TauCeti.IsCoupling.exists_eq_withDensity_exp_add_of_klDiv_eq_schroedingerValue`).
* For a bounded measurable cost `c` and a positive temperature `ε`, the entropically regularised
  transport cost is attained by a coupling with density `exp ((φ(x) + ψ(y) - c(x, y)) / ε)` against
  `μ.prod ν` (`TauCeti.exists_isCoupling_lintegral_add_mul_klDiv_eq_entropicTransportCost`).

Boundedness of `g` is what makes the Sinkhorn sweep a contraction. The general theorem, for a
reference measure equivalent to `μ.prod ν` that admits a coupling of finite relative entropy, needs
a different argument and is not proved here.

## Main statements

* `TauCeti.logIntegralExp`: the log-partition transform `log ∫ exp (h (a, b) + ψ b) dν(b)` of a
  Sinkhorn half-step, together with `TauCeti.measurable_logIntegralExp`,
  `TauCeti.integrable_exp_add_of_le`, `TauCeti.integrable_exp_add_of_integrable_exp`,
  `TauCeti.abs_logIntegralExp_le`, and `TauCeti.abs_logIntegralExp_sub_sub_le`.
* `TauCeti.logIntegralExp_sub_sub_sub_le`: Birkhoff's contraction theorem for the half-step, with
  the factor `tanh (Δ / 4)`.
* `TauCeti.sinkhornSweep`: one sweep of the iteration, acting on the potential on `Y`.
* `TauCeti.exists_sinkhornSweep_eq_self_and_abs_iterate_sub_le`: for marginals of equal mass and a
  kernel with values in `[a, b]`, the iterates started at `0` converge uniformly to a fixed point,
  with explicit bounds of order `tanh ((b - a) / 2) ^ (2 * n)`.
* `TauCeti.measurable_logIntegralExp_of_mem_Icc`, `TauCeti.exists_abs_logIntegralExp_le_of_mem_Icc`,
  `TauCeti.measurable_sinkhornSweep_of_mem_Icc`, `TauCeti.exists_abs_sinkhornSweep_le` and
  `TauCeti.lintegral_ofReal_exp_neg_logIntegralExp_add_eq`: for a bounded kernel, a half-step and a
  sweep give bounded measurable potentials, and integrating `exp (-logIntegralExp g ν ψ + ψ + g)`
  along the first coordinate gives `exp (ψ - sinkhornSweep g μ ν ψ)`, whatever `ν` and `ψ` are.
* `TauCeti.sinkhornSweep_sub_le`, `TauCeti.abs_sinkhornSweep_sub_sub_le` and
  `TauCeti.sinkhornSweep_iterate_sub_sub_sub_le`: for a kernel with values in `[a, b]`, a sweep has
  oscillation at most `b - a`, is `1`-Lipschitz modulo constants, and its iterates contract
  oscillations by the factor `tanh ((b - a) / 2) ^ (2 * n)`, for potentials `ψ` with `exp ψ`
  integrable.
* `TauCeti.isCoupling_withDensity_exp_of_sinkhornSweep_eq_self`: a fixed point of the sweep solves
  the Schrödinger system.
* `TauCeti.exists_isCoupling_withDensity_exp_add`: the Schrödinger system for a bounded measurable
  kernel has a solution by bounded measurable potentials.
* `TauCeti.exists_isCoupling_withDensity_exp_add_of_eq_withDensity`: the same system written
  against a reference measure `R` with density `exp g` against `μ.prod ν`.
* `TauCeti.IsCoupling.exists_eq_withDensity_exp_add_of_klDiv_eq_schroedingerValue`: the Schrödinger
  minimizer for a reference measure with bounded log-density against `μ.prod ν` has a product
  density.
* `TauCeti.exists_isCoupling_lintegral_add_mul_klDiv_eq_entropicTransportCost`: for a bounded cost
  the entropic optimal plan exists and has a Gibbs density with bounded potentials.

## References

* R. Fortet, *Résolution d'un système d'équations de M. Schrödinger*, J. Math. Pures Appl. 19
  (1940), 83–105, for the existence of solutions of the Schrödinger system for bounded kernels.
* G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957), 219–227, for
  the contraction factor `tanh (Δ / 4)`.
* J. M. Borwein, A. S. Lewis and R. D. Nussbaum, *Entropy minimization, DAD problems, and doubly
  stochastic kernels*, J. Funct. Anal. 123 (1994), 264–307, and Y. Chen, T. T. Georgiou and M.
  Pavon, *Entropic and displacement interpolation: a computational approach using the Hilbert
  metric*, SIAM J. Appl. Math. 76 (2016), 2375–2396, for the Sinkhorn iteration as a contraction for
  positive kernels bounded above and below.
* M. Nutz, *Introduction to Entropic Optimal Transport*, lecture notes, Columbia University, 2021,
  Theorem 2.1, for the product form of the density of the Schrödinger minimizer.
* G. Chazareix, SexionDasso/VarOpt, revision `dd5d4749c632019a8bff5e66bbb515b32917aba6`,
  `VarOpt/Entropic/BoundedCost.lean` and `VarOpt/Entropic/SinkhornRate.lean`, for an earlier
  formalization of convergence of the normalized Sinkhorn iterates for bounded costs.
-/

public section

noncomputable section

open MeasureTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

section HalfStep

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {ν : Measure B}
  {h : A × B → ℝ} {M : ℝ} {ψ ψ₁ ψ₂ : B → ℝ}

/-- `log ∫ exp (h (a, b) + ψ b) dν(b)`, the logarithm of the partition function of the kernel
`exp h` tilted by `exp ψ`. A Sinkhorn half-step replaces the potential on `A` by its negative. -/
def logIntegralExp (h : A × B → ℝ) (ν : Measure B) (ψ : B → ℝ) (a : A) : ℝ :=
  Real.log (∫ b, Real.exp (h (a, b) + ψ b) ∂ν)

omit [MeasurableSpace A] in
theorem logIntegralExp_def (h : A × B → ℝ) (ν : Measure B) (ψ : B → ℝ) (a : A) :
    logIntegralExp h ν ψ a = Real.log (∫ b, Real.exp (h (a, b) + ψ b) ∂ν) := by
  rfl

/-- `logIntegralExp h ν ψ` is measurable whenever `h` and `ψ` are measurable and `ν` is
`SFinite`. -/
theorem measurable_logIntegralExp [SFinite ν] (hh : Measurable h) (hψ : Measurable ψ) :
    Measurable (logIntegralExp h ν ψ) := by
  have : StronglyMeasurable fun z : A × B ↦ Real.exp (h z + ψ z.2) :=
    (by fun_prop : Measurable fun z : A × B ↦ Real.exp (h z + ψ z.2)).stronglyMeasurable
  exact this.integral_prod_right'.measurable.log

omit [MeasurableSpace A] in
/-- The kernel `exp (h (a, b) + ψ b)` is integrable in `b` against a finite measure `ν` when the
`a`-slice `h (a, ·)` and `ψ` are measurable and bounded above. -/
theorem integrable_exp_add_of_le [IsFiniteMeasure ν] {a : A}
    (hh : Measurable fun b ↦ h (a, b)) (hM : ∀ b, h (a, b) ≤ M) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ b, ψ b ≤ C) :
    Integrable (fun b ↦ Real.exp (h (a, b) + ψ b)) ν := by
  simpa only [one_mul, Pi.add_apply] using ProbabilityTheory.integrable_exp_mul_of_le (μ := ν) 1
    (M + C) zero_le_one (hh.add hψ).aemeasurable (ae_of_all _ fun b ↦ add_le_add (hM b) (hC b))

omit [MeasurableSpace A] in
/-- The kernel `exp (h (a, b) + ψ b)` is integrable in `b` when `exp ψ` is, if the `a`-slice
`h (a, ·)` is measurable and bounded above. The measure `ν` need not be finite. -/
theorem integrable_exp_add_of_integrable_exp {a : A} (hh : Measurable fun b ↦ h (a, b))
    (hM : ∀ b, h (a, b) ≤ M) (hψ : Integrable (fun b ↦ Real.exp (ψ b)) ν) :
    Integrable (fun b ↦ Real.exp (h (a, b) + ψ b)) ν := by
  simp_rw [Real.exp_add]
  refine hψ.bdd_mul (c := Real.exp M) hh.exp.aestronglyMeasurable (ae_of_all _ fun b ↦ ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (hM b)

omit [MeasurableSpace A] in
/-- Integrating `exp (h (a, b) + ψ b + t)` against `ν` gives `exp (t + logIntegralExp h ν ψ a)`. -/
theorem lintegral_ofReal_exp_add_eq (hν : ν ≠ 0) {a : A}
    (ha : Integrable (fun b ↦ Real.exp (h (a, b) + ψ b)) ν) (t : ℝ) :
    ∫⁻ b, ENNReal.ofReal (Real.exp (h (a, b) + ψ b + t)) ∂ν =
      ENNReal.ofReal (Real.exp (t + logIntegralExp h ν ψ a)) := by
  have := NeZero.mk hν
  have hsplit : (fun b ↦ Real.exp (h (a, b) + ψ b + t)) =
      fun b ↦ Real.exp (h (a, b) + ψ b) * Real.exp t := funext fun b ↦ Real.exp_add _ _
  rw [← ofReal_integral_eq_lintegral_ofReal (hsplit ▸ ha.mul_const _)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hsplit, integral_mul_const, logIntegralExp,
    Real.exp_add, Real.exp_log (integral_exp_pos ha), mul_comm]

omit [MeasurableSpace A] in
/-- Pointwise bound on `logIntegralExp h ν ψ a` when `|h (a, ·)| ≤ M` and `|ψ| ≤ C`. -/
theorem abs_logIntegralExp_le [IsFiniteMeasure ν] (hν : ν ≠ 0) {a : A}
    (hh : Measurable fun b ↦ h (a, b)) (hM : ∀ b, |h (a, b)| ≤ M) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ b, |ψ b| ≤ C) :
    |logIntegralExp h ν ψ a| ≤ M + C + |Real.log (ν.real univ)| := by
  have hν' : 0 < ν.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hν) (measure_ne_top _ _)
  have hint := integrable_exp_add_of_le (ν := ν) (a := a) hh (fun b ↦ le_of_abs_le (hM b)) hψ
    (fun b ↦ le_of_abs_le (hC b))
  have hlo : Real.exp (-(M + C)) * ν.real univ ≤ ∫ b, Real.exp (h (a, b) + ψ b) ∂ν := by
    rw [mul_comm, ← smul_eq_mul, ← integral_const]
    refine integral_mono (integrable_const _) hint fun b ↦ Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 (hM b)).1, (abs_le.1 (hC b)).1]
  have hhi : ∫ b, Real.exp (h (a, b) + ψ b) ∂ν ≤ Real.exp (M + C) * ν.real univ := by
    rw [mul_comm, ← smul_eq_mul, ← integral_const]
    refine integral_mono hint (integrable_const _) fun b ↦ Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 (hM b)).2, (abs_le.1 (hC b)).2]
  have hpos : 0 < Real.exp (-(M + C)) * ν.real univ := by positivity
  have h₁ := Real.log_le_log hpos hlo
  have h₂ := Real.log_le_log (hpos.trans_le hlo) hhi
  rw [Real.log_mul (Real.exp_pos _).ne' hν'.ne', Real.log_exp] at h₁
  rw [Real.log_mul (Real.exp_pos _).ne' hν'.ne', Real.log_exp] at h₂
  unfold logIntegralExp
  rw [abs_le]
  constructor <;>
    linarith [neg_abs_le (Real.log (ν.real univ)), le_abs_self (Real.log (ν.real univ))]

omit [MeasurableSpace A] in
/-- If the exponents `h (a₁, ·) + ψ₁` and `h (a₂, ·) + ψ₂` differ by a constant `c` up to an error
`δ`, then so do the values `logIntegralExp h ν ψ₁ a₁` and `logIntegralExp h ν ψ₂ a₂`, whatever the
nonzero measure `ν`. For `ψ₁ = ψ₂` and `c = 0` the transform inherits the oscillation of `h` in its
first variable; for `a₁ = a₂` it is `1`-Lipschitz in the potential. -/
theorem abs_logIntegralExp_sub_sub_le (hν : ν ≠ 0) {a₁ a₂ : A}
    (ha₁ : Integrable (fun b ↦ Real.exp (h (a₁, b) + ψ₁ b)) ν)
    (ha₂ : Integrable (fun b ↦ Real.exp (h (a₂, b) + ψ₂ b)) ν) {c δ : ℝ}
    (hosc : ∀ b, |h (a₁, b) + ψ₁ b - (h (a₂, b) + ψ₂ b) - c| ≤ δ) :
    |logIntegralExp h ν ψ₁ a₁ - logIntegralExp h ν ψ₂ a₂ - c| ≤ δ := by
  have := NeZero.mk hν
  have one_side {u v : B → ℝ} {t : ℝ} (hu : Integrable (fun b ↦ Real.exp (u b)) ν)
      (hv : Integrable (fun b ↦ Real.exp (v b)) ν) (huv : ∀ b, u b - v b ≤ t) :
      Real.log (∫ b, Real.exp (u b) ∂ν) - Real.log (∫ b, Real.exp (v b) ∂ν) ≤ t := by
    have hle : ∫ b, Real.exp (u b) ∂ν ≤ Real.exp t * ∫ b, Real.exp (v b) ∂ν := by
      rw [← integral_const_mul]
      exact integral_mono hu (hv.const_mul _) fun b ↦ by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith [huv b]
    have hlog := (Real.log_le_log (integral_exp_pos hu) hle).trans_eq <| by
      rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hv).ne', Real.log_exp]
    linarith
  have h₁ := one_side (t := c + δ) ha₁ ha₂ fun b ↦ by linarith [(abs_le.1 (hosc b)).2]
  have h₂ := one_side (t := δ - c) ha₂ ha₁ fun b ↦ by linarith [(abs_le.1 (hosc b)).1]
  unfold logIntegralExp
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [MeasurableSpace A] in
/-- Integrating a combination of `exp ψ₁` and `exp ψ₂` against the kernel `exp h` gives the same
combination of the partition functions. -/
private theorem integrable_exp_mul_add_and_integral_eq {a : A}
    (h₁ : Integrable (fun b ↦ Real.exp (h (a, b) + ψ₁ b)) ν)
    (h₂ : Integrable (fun b ↦ Real.exp (h (a, b) + ψ₂ b)) ν) (s t : ℝ) :
    Integrable (fun b ↦ Real.exp (h (a, b)) * (s * Real.exp (ψ₁ b) + t * Real.exp (ψ₂ b))) ν ∧
      ∫ b, Real.exp (h (a, b)) * (s * Real.exp (ψ₁ b) + t * Real.exp (ψ₂ b)) ∂ν =
        s * ∫ b, Real.exp (h (a, b) + ψ₁ b) ∂ν + t * ∫ b, Real.exp (h (a, b) + ψ₂ b) ∂ν := by
  have hsplit : (fun b ↦ Real.exp (h (a, b)) * (s * Real.exp (ψ₁ b) + t * Real.exp (ψ₂ b))) =
      fun b ↦ s * Real.exp (h (a, b) + ψ₁ b) + t * Real.exp (h (a, b) + ψ₂ b) := by
    funext b
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [hsplit, integral_add (h₁.const_mul s) (h₂.const_mul t), integral_const_mul,
    integral_const_mul]
  exact ⟨(h₁.const_mul s).add (h₂.const_mul t), rfl⟩

omit [MeasurableSpace A] in
/-- The bracket form of `TauCeti.logIntegralExp_sub_sub_sub_le`, where `m ≤ ψ₁ - ψ₂ ≤ m + ω`. -/
private theorem logIntegralExp_sub_sub_sub_le_of_le (hν : ν ≠ 0) {a a' : A} {Δ m ω : ℝ}
    (h₁ : Integrable (fun b ↦ Real.exp (h (a, b) + ψ₁ b)) ν)
    (h₂ : Integrable (fun b ↦ Real.exp (h (a, b) + ψ₂ b)) ν)
    (h₁' : Integrable (fun b ↦ Real.exp (h (a', b) + ψ₁ b)) ν)
    (h₂' : Integrable (fun b ↦ Real.exp (h (a', b) + ψ₂ b)) ν) (hΔ0 : 0 ≤ Δ) (hω0 : 0 ≤ ω)
    (hΔ : ∀ b b', h (a, b) + h (a', b') - h (a, b') - h (a', b) ≤ Δ)
    (hm : ∀ b, m ≤ ψ₁ b - ψ₂ b) (hmω : ∀ b, ψ₁ b - ψ₂ b ≤ m + ω) :
    (logIntegralExp h ν ψ₁ a - logIntegralExp h ν ψ₂ a) -
      (logIntegralExp h ν ψ₁ a' - logIntegralExp h ν ψ₂ a') ≤ Real.tanh (Δ / 4) * ω := by
  have := NeZero.mk hν
  -- The weights `exp ψ₁ - exp m * exp ψ₂` and `exp (m + ω) * exp ψ₂ - exp ψ₁` are nonnegative.
  have hp (b : B) : 0 ≤ 1 * Real.exp (ψ₁ b) + -Real.exp m * Real.exp (ψ₂ b) := by
    rw [one_mul, neg_mul, ← sub_eq_add_neg, sub_nonneg, ← Real.exp_add, Real.exp_le_exp]
    linarith [hm b]
  have hq (b : B) : 0 ≤ -1 * Real.exp (ψ₁ b) + Real.exp (m + ω) * Real.exp (ψ₂ b) := by
    rw [neg_one_mul, neg_add_eq_sub, sub_nonneg, ← Real.exp_add, Real.exp_le_exp]
    linarith [hmω b]
  have hZ := integrable_exp_mul_add_and_integral_eq h₁ h₂
  have hZ' := integrable_exp_mul_add_and_integral_eq h₁' h₂'
  -- Their integrals against the kernel at `a` and `a'` have cross ratio at most `exp Δ`.
  have hcross := integral_mul_integral_le_integral_mul_integral (hZ 1 (-Real.exp m)).1
    (hZ' (-1) (Real.exp (m + ω))).1 ((hZ' 1 (-Real.exp m)).1.const_mul (Real.exp Δ))
    (hZ (-1) (Real.exp (m + ω))).1 fun b b' ↦ by
      have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hΔ b b'] :
        h (a, b) + h (a', b') ≤ Δ + (h (a', b) + h (a, b')))) (mul_nonneg (hp b) (hq b'))
      rw [Real.exp_add (h (a, b)), Real.exp_add Δ, Real.exp_add (h (a', b))] at this
      linear_combination this
  have hnonneg (c : A) {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) :
      0 ≤ ∫ b, Real.exp (h (c, b)) * w b ∂ν :=
    integral_nonneg fun b ↦ mul_nonneg (Real.exp_pos _).le (hw b)
  have hpa := (hZ _ _).2 ▸ hnonneg a hp
  have hqa := (hZ _ _).2 ▸ hnonneg a hq
  have hpa' := (hZ' _ _).2 ▸ hnonneg a' hp
  have hqa' := (hZ' _ _).2 ▸ hnonneg a' hq
  rw [integral_const_mul, (hZ _ _).2, (hZ _ _).2, (hZ' _ _).2, (hZ' _ _).2] at hcross
  have hx := integral_exp_pos h₁
  have hy := integral_exp_pos h₂
  have hx' := integral_exp_pos h₁'
  have hy' := integral_exp_pos h₂'
  unfold logIntegralExp
  set x := ∫ b, Real.exp (h (a, b) + ψ₁ b) ∂ν
  set y := ∫ b, Real.exp (h (a, b) + ψ₂ b) ∂ν
  set x' := ∫ b, Real.exp (h (a', b) + ψ₁ b) ∂ν
  set y' := ∫ b, Real.exp (h (a', b) + ψ₂ b) ∂ν
  have key := log_cross_ratio_le_tanh_mul_log (x := x) (y := y) (x' := x') (y' := y')
    (Real.exp_pos m) (Real.exp_le_exp.2 (by linarith : m ≤ m + ω)) hΔ0 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linear_combination hcross)
  rw [← Real.exp_sub, Real.log_exp, add_sub_cancel_left, Real.log_div (by positivity)
    (by positivity), Real.log_mul hx.ne' hy'.ne', Real.log_mul hy.ne' hx'.ne'] at key
  linarith

omit [MeasurableSpace A] in
/-- **The half-step contracts oscillations**: Birkhoff's contraction theorem for a positive kernel
`exp h` between arbitrary measurable spaces. If the cross differences
`h (a, b) + h (a', b') - h (a, b') - h (a', b)` of the kernel at two points `a` and `a'` are at most
`Δ`, and the difference of the potentials `ψ₁` and `ψ₂` has oscillation at most `ω`, then the
difference of their log-partition functions changes by at most `tanh (Δ / 4) * ω` between `a` and
`a'`. For a kernel `h` with values in `[α, β]` one may take `Δ = 2 * (β - α)`. -/
theorem logIntegralExp_sub_sub_sub_le (hν : ν ≠ 0) {a a' : A} {Δ ω : ℝ}
    (h₁ : Integrable (fun b ↦ Real.exp (h (a, b) + ψ₁ b)) ν)
    (h₂ : Integrable (fun b ↦ Real.exp (h (a, b) + ψ₂ b)) ν)
    (h₁' : Integrable (fun b ↦ Real.exp (h (a', b) + ψ₁ b)) ν)
    (h₂' : Integrable (fun b ↦ Real.exp (h (a', b) + ψ₂ b)) ν)
    (hΔ : ∀ b b', h (a, b) + h (a', b') - h (a, b') - h (a', b) ≤ Δ)
    (hω : ∀ b b', (ψ₁ b - ψ₂ b) - (ψ₁ b' - ψ₂ b') ≤ ω) :
    (logIntegralExp h ν ψ₁ a - logIntegralExp h ν ψ₂ a) -
      (logIntegralExp h ν ψ₁ a' - logIntegralExp h ν ψ₂ a') ≤ Real.tanh (Δ / 4) * ω := by
  obtain ⟨b₀, -⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.2 hν)
  have : Nonempty B := ⟨b₀⟩
  -- Bracket `ψ₁ - ψ₂` between its infimum `m` and `m + ω`.
  have hbdd : BddBelow (range fun b ↦ ψ₁ b - ψ₂ b) :=
    ⟨ψ₁ b₀ - ψ₂ b₀ - ω, by rintro _ ⟨b, rfl⟩; linarith [hω b₀ b]⟩
  refine logIntegralExp_sub_sub_sub_le_of_le hν h₁ h₂ h₁' h₂' (by simpa using hΔ b₀ b₀)
    (by simpa using hω b₀ b₀) hΔ (m := ⨅ b, (ψ₁ b - ψ₂ b)) (fun b ↦ ciInf_le hbdd b) fun b ↦ ?_
  have : ψ₁ b - ψ₂ b - ω ≤ ⨅ b, (ψ₁ b - ψ₂ b) := le_ciInf fun b' ↦ by linarith [hω b b']
  linarith

end HalfStep

section Sweep

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {g : X × Y → ℝ} {a b : ℝ} {ψ ψ₁ ψ₂ : Y → ℝ}

/-- One sweep of the Sinkhorn iteration on the potential `ψ` on `Y`: first the row potential
`φ x = -log ∫ exp (g (x, y) + ψ y) dν(y)`, then the column potential
`y ↦ -log ∫ exp (g (x, y) + φ x) dμ(x)`. -/
def sinkhornSweep (g : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (ψ : Y → ℝ) : Y → ℝ :=
  -logIntegralExp (g ∘ Prod.swap) μ (-logIntegralExp g ν ψ)

theorem sinkhornSweep_def (g : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (ψ : Y → ℝ) :
    sinkhornSweep g μ ν ψ = -logIntegralExp (g ∘ Prod.swap) μ (-logIntegralExp g ν ψ) :=
  (rfl)

/-- A Sinkhorn sweep maps measurable potentials to measurable potentials. For a bounded kernel the
potential need not be measurable: see `TauCeti.measurable_sinkhornSweep_of_mem_Icc`. -/
@[fun_prop]
theorem measurable_sinkhornSweep [SFinite μ] [SFinite ν] (hg : Measurable g) (hψ : Measurable ψ) :
    Measurable (sinkhornSweep g μ ν ψ) :=
  (measurable_logIntegralExp (hg.comp measurable_swap) (measurable_logIntegralExp hg hψ).neg).neg

/-- The iterates of the Sinkhorn sweep started at a measurable potential are measurable. -/
@[fun_prop]
theorem measurable_sinkhornSweep_iterate [SFinite μ] [SFinite ν] (hg : Measurable g)
    (hψ : Measurable ψ) (n : ℕ) : Measurable ((sinkhornSweep g μ ν)^[n] ψ) := by
  induction n with
  | zero => exact hψ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact measurable_sinkhornSweep hg ih

section Bounded

/- In this section `g` takes values in `[a, b]`. A potential `ψ` enters the estimates only through
the integrability of `exp ψ`, which every half-step produces. -/

/-- For a bounded kernel, a potential `ψ` with `exp ψ` not integrable has log-partition transform
`log 0 = 0`. -/
theorem logIntegralExp_eq_zero_of_not_integrable (hg : Measurable g)
    (hgab : ∀ z, g z ∈ Icc a b) (hψ : ¬Integrable (fun y ↦ Real.exp (ψ y)) ν) :
    logIntegralExp g ν ψ = 0 := by
  funext x
  have hi : ¬Integrable (fun y ↦ Real.exp (g (x, y) + ψ y)) ν := fun hi ↦ hψ <| by
    simpa only [neg_add_cancel_left] using integrable_exp_add_of_integrable_exp
      (h := fun z ↦ -g z) (a := x) (by fun_prop) (fun y ↦ neg_le_neg (hgab (x, y)).1) hi
  rw [logIntegralExp, integral_undef hi, Real.log_zero, Pi.zero_apply]

/-- Against the zero measure or an infinite measure, the log-partition transform of the potential
`0` for a bounded kernel is `log 0 = 0`. -/
private theorem logIntegralExp_zero_eq_zero (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (hν : ν = 0 ∨ ¬IsFiniteMeasure ν) : logIntegralExp g ν 0 = 0 := by
  rcases hν with rfl | hν
  · funext x
    simp [logIntegralExp]
  · exact logIntegralExp_eq_zero_of_not_integrable hg hgab (by simpa [integrable_const_iff])

/- Where `exp ψ` is integrable, the potential can be absorbed in a finite measure, and otherwise the
transform vanishes. -/
private theorem bounded_logIntegralExp (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (ν : Measure Y) (ψ : Y → ℝ) :
    Measurable (logIntegralExp g ν ψ) ∧ ∃ C, ∀ x, |logIntegralExp g ν ψ x| ≤ C := by
  by_cases hψ : Integrable (fun y ↦ Real.exp (ψ y)) ν
  swap
  · rw [logIntegralExp_eq_zero_of_not_integrable hg hgab hψ]
    exact ⟨measurable_const, 0, fun x ↦ by simp⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ν.withDensity fun y ↦ ENNReal.ofReal (Real.exp (ψ y)) := ⟨_, rfl⟩
  have : IsFiniteMeasure ρ := hρ ▸ isFiniteMeasure_withDensity_ofReal hψ.2
  have hL : logIntegralExp g ν ψ = logIntegralExp g ρ 0 := by
    funext x
    rw [logIntegralExp, logIntegralExp, hρ, integral_withDensity_eq_integral_toReal_smul₀
      hψ.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Pi.zero_apply, add_zero, smul_eq_mul,
      ← Real.exp_add, add_comm (ψ _)]
  rw [hL]
  refine ⟨measurable_logIntegralExp hg measurable_const, ?_⟩
  rcases eq_or_ne ρ 0 with h0 | h0
  · exact ⟨0, fun x ↦ by simp [h0, logIntegralExp]⟩
  exact ⟨_, fun x ↦ abs_logIntegralExp_le h0 (by fun_prop)
    (fun y ↦ abs_le_max_abs_abs (hgab (x, y)).1 (hgab (x, y)).2) measurable_const
    (C := 0) fun _ ↦ abs_zero.le⟩

/-- For a bounded kernel, the log-partition transform is measurable, whatever the potential and the
measure. -/
theorem measurable_logIntegralExp_of_mem_Icc (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (ν : Measure Y) (ψ : Y → ℝ) : Measurable (logIntegralExp g ν ψ) :=
  (bounded_logIntegralExp hg hgab ν ψ).1

/-- For a bounded kernel, the log-partition transform is bounded, whatever the potential and the
measure. -/
theorem exists_abs_logIntegralExp_le_of_mem_Icc (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (ν : Measure Y) (ψ : Y → ℝ) : ∃ C, ∀ x, |logIntegralExp g ν ψ x| ≤ C :=
  (bounded_logIntegralExp hg hgab ν ψ).2

/-- For a bounded kernel, the potential `-logIntegralExp g ν ψ` given by a half-step has an
integrable exponential against every finite measure, whatever the potential `ψ`. -/
theorem integrable_exp_neg_logIntegralExp [IsFiniteMeasure μ] (hg : Measurable g)
    (hgab : ∀ z, g z ∈ Icc a b) (ν : Measure Y) (ψ : Y → ℝ) :
    Integrable (fun x ↦ Real.exp ((-logIntegralExp g ν ψ) x)) μ := by
  obtain ⟨C, hC⟩ := exists_abs_logIntegralExp_le_of_mem_Icc hg hgab ν ψ
  simpa only [one_mul] using ProbabilityTheory.integrable_exp_mul_of_le (μ := μ) 1 C zero_le_one
    (measurable_logIntegralExp_of_mem_Icc hg hgab ν ψ).neg.aemeasurable
    (ae_of_all _ fun x ↦ (neg_le_abs _).trans (hC x))

/-- A Sinkhorn sweep for a bounded kernel gives a measurable potential, whatever the potential it is
applied to. In particular every fixed point of the sweep is measurable. -/
theorem measurable_sinkhornSweep_of_mem_Icc (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (μ : Measure X) (ν : Measure Y) (ψ : Y → ℝ) : Measurable (sinkhornSweep g μ ν ψ) :=
  (measurable_logIntegralExp_of_mem_Icc (hg.comp measurable_swap) (fun z ↦ hgab z.swap) μ _).neg

/-- A Sinkhorn sweep for a bounded kernel gives a bounded potential, whatever the potential it is
applied to. In particular every fixed point of the sweep is bounded. -/
theorem exists_abs_sinkhornSweep_le (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (μ : Measure X) (ν : Measure Y) (ψ : Y → ℝ) : ∃ C, ∀ y, |sinkhornSweep g μ ν ψ y| ≤ C := by
  simpa only [sinkhornSweep, Pi.neg_apply, abs_neg] using exists_abs_logIntegralExp_le_of_mem_Icc
    (hg.comp measurable_swap) (fun z ↦ hgab z.swap) μ (-logIntegralExp g ν ψ)

/-- A Sinkhorn sweep for a bounded kernel gives a potential with integrable exponential against
every finite measure, whatever the potential it is applied to. -/
theorem integrable_exp_sinkhornSweep [IsFiniteMeasure ν] (hg : Measurable g)
    (hgab : ∀ z, g z ∈ Icc a b) (μ : Measure X) (ν' : Measure Y) (ψ : Y → ℝ) :
    Integrable (fun y ↦ Real.exp (sinkhornSweep g μ ν' ψ y)) ν :=
  integrable_exp_neg_logIntegralExp (hg.comp measurable_swap) (fun z ↦ hgab z.swap) μ _

/-- The iterates of the Sinkhorn sweep for a bounded kernel, started at a potential with integrable
exponential, have integrable exponentials. -/
theorem integrable_exp_sinkhornSweep_iterate [IsFiniteMeasure ν] (hg : Measurable g)
    (hgab : ∀ z, g z ∈ Icc a b) (hψ : Integrable (fun y ↦ Real.exp (ψ y)) ν) (n : ℕ) :
    Integrable (fun y ↦ Real.exp ((sinkhornSweep g μ ν)^[n] ψ y)) ν := by
  cases n with
  | zero => exact hψ
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact integrable_exp_sinkhornSweep hg hgab μ ν _

/-- The half-step on a kernel with values in `[a, b]` contracts oscillations by the factor
`tanh ((b - a) / 2)`. -/
private theorem neg_logIntegralExp_sub_sub_sub_le (hν : ν ≠ 0) (hg : Measurable g)
    (hgab : ∀ z, g z ∈ Icc a b) (hψ₁ : Integrable (fun y ↦ Real.exp (ψ₁ y)) ν)
    (hψ₂ : Integrable (fun y ↦ Real.exp (ψ₂ y)) ν) {ω : ℝ}
    (hω : ∀ y y', (ψ₁ y - ψ₂ y) - (ψ₁ y' - ψ₂ y') ≤ ω) (x x' : X) :
    ((-logIntegralExp g ν ψ₁) x - (-logIntegralExp g ν ψ₂) x) -
      ((-logIntegralExp g ν ψ₁) x' - (-logIntegralExp g ν ψ₂) x') ≤
        Real.tanh ((b - a) / 2) * ω := by
  have hi {ψ : Y → ℝ} (hψ : Integrable (fun y ↦ Real.exp (ψ y)) ν) (x : X) :=
    integrable_exp_add_of_integrable_exp (h := g) (a := x) (by fun_prop)
      (fun y ↦ (hgab (x, y)).2) hψ
  have := logIntegralExp_sub_sub_sub_le hν (hi hψ₁ x') (hi hψ₂ x') (hi hψ₁ x) (hi hψ₂ x)
    (Δ := 2 * (b - a)) (fun y y' ↦ by linarith [(hgab (x', y)).2, (hgab (x, y')).2,
      (hgab (x', y')).1, (hgab (x, y)).1]) hω
  rw [show 2 * (b - a) / 4 = (b - a) / 2 by ring] at this
  simp only [Pi.neg_apply]
  linarith

/-- The half-step is `1`-Lipschitz, also modulo constants. -/
private theorem abs_neg_logIntegralExp_sub_add_le (hν : ν ≠ 0) (hg : Measurable g)
    (hgab : ∀ z, g z ∈ Icc a b) (hψ₁ : Integrable (fun y ↦ Real.exp (ψ₁ y)) ν)
    (hψ₂ : Integrable (fun y ↦ Real.exp (ψ₂ y)) ν) {c ω : ℝ}
    (hω : ∀ y, |ψ₁ y - ψ₂ y - c| ≤ ω) (x : X) :
    |(-logIntegralExp g ν ψ₁) x - (-logIntegralExp g ν ψ₂) x - -c| ≤ ω := by
  have hi {ψ : Y → ℝ} (hψ : Integrable (fun y ↦ Real.exp (ψ y)) ν) :=
    integrable_exp_add_of_integrable_exp (h := g) (a := x) (by fun_prop)
      (fun y ↦ (hgab (x, y)).2) hψ
  have := abs_logIntegralExp_sub_sub_le hν (c := c) (δ := ω) (hi hψ₁) (hi hψ₂) fun y ↦ by
    rw [add_sub_add_left_eq_sub]
    exact hω y
  rw [← abs_neg]
  convert this using 2
  simp only [Pi.neg_apply]
  ring

end Bounded

/-- Integrating `exp ((-logIntegralExp g ν ψ) x + ψ y + g (x, y))` over `x` against a finite
nonzero measure `μ` gives `exp (ψ y - sinkhornSweep g μ ν ψ y)`, for a bounded measurable kernel
`g` and arbitrary `ν` and `ψ`. -/
theorem lintegral_ofReal_exp_neg_logIntegralExp_add_eq [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b) (ν : Measure Y) (ψ : Y → ℝ) (y : Y) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((-logIntegralExp g ν ψ) x + ψ y + g (x, y))) ∂μ =
      ENNReal.ofReal (Real.exp (ψ y - sinkhornSweep g μ ν ψ y)) := by
  have := lintegral_ofReal_exp_add_eq hμ (integrable_exp_add_of_integrable_exp
    (h := g ∘ Prod.swap) (a := y) ((hg.comp measurable_swap).comp measurable_prodMk_left)
    (fun x ↦ (hgab (x, y)).2) (integrable_exp_neg_logIntegralExp hg hgab ν ψ)) (ψ y)
  rw [sinkhornSweep, Pi.neg_apply, sub_neg_eq_add, ← this]
  exact lintegral_congr fun x ↦ by simp only [Function.comp_apply, Prod.swap_prod_mk]; ring_nf

/-- The mass identity behind the normalisation of the Sinkhorn sweep: the density
`exp (φ(x) + ψ(y) + g(x, y))` with the row potential `φ` of `ψ` has rows of integral `1`, and its
column over `y` has integral `exp (ψ y - ψ' y)`, where `ψ'` is the sweep of `ψ`. -/
private theorem lintegral_rows_and_columns [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (hψ : Integrable (fun y ↦ Real.exp (ψ y)) ν) :
    (∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp ((-logIntegralExp g ν ψ) x + ψ y + g (x, y))) ∂ν = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (Real.exp ((-logIntegralExp g ν ψ) x + ψ y + g (x, y))) ∂μ =
        ENNReal.ofReal (Real.exp (ψ y - sinkhornSweep g μ ν ψ y)) := by
  refine ⟨fun x ↦ ?_, lintegral_ofReal_exp_neg_logIntegralExp_add_eq hμ hg hgab ν ψ⟩
  have := lintegral_ofReal_exp_add_eq hν (integrable_exp_add_of_integrable_exp (h := g) (a := x)
    (by fun_prop) (fun y ↦ (hgab (x, y)).2) hψ) ((-logIntegralExp g ν ψ) x)
  rw [Pi.neg_apply, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one] at this
  rw [← this]
  exact lintegral_congr fun y ↦ by rw [Pi.neg_apply]; ring_nf

/-- When `μ` and `ν` have the same mass, the change `u` of a potential under a sweep is bounded by
its oscillation: by the mass identity `exp (-u)` has mean `1`, so `u` takes values of both signs. -/
private theorem abs_sinkhornSweep_sub_le [IsFiniteMeasure μ] (hμν : μ univ = ν univ) (hν : ν ≠ 0)
    (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b) (hψm : Measurable ψ)
    (hψ : Integrable (fun y ↦ Real.exp (ψ y)) ν) {ω : ℝ}
    (hω : ∀ y y', (sinkhornSweep g μ ν ψ y - ψ y) - (sinkhornSweep g μ ν ψ y' - ψ y') ≤ ω)
    (y : Y) : |sinkhornSweep g μ ν ψ y - ψ y| ≤ ω := by
  have : IsFiniteMeasure ν := ⟨hμν ▸ measure_lt_top μ univ⟩
  have hν' := Measure.measure_univ_ne_zero.2 hν
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.1 (hμν ▸ hν')
  have hφ := measurable_logIntegralExp_of_mem_Icc hg hgab ν ψ
  obtain ⟨hrow, hcol⟩ := lintegral_rows_and_columns hμ hν hg hgab hψ
  have hmass : ∫⁻ y, ENNReal.ofReal (Real.exp (ψ y - sinkhornSweep g μ ν ψ y)) ∂ν = ν univ := by
    simp_rw [← hcol]
    rw [lintegral_lintegral_swap (by fun_prop)]
    simp_rw [hrow, lintegral_one, hμν]
  have havg : ⨍⁻ y, ENNReal.ofReal (Real.exp (ψ y - sinkhornSweep g μ ν ψ y)) ∂ν = 1 := by
    rw [laverage_eq, hmass, ENNReal.div_self hν' (measure_ne_top ν univ)]
  obtain ⟨y₁, hy₁⟩ := exists_le_laverage hν (f := fun y ↦
    ENNReal.ofReal (Real.exp (ψ y - sinkhornSweep g μ ν ψ y)))
    (by fun_prop)
  obtain ⟨y₂, hy₂⟩ := exists_laverage_le hν (f := fun y ↦
    ENNReal.ofReal (Real.exp (ψ y - sinkhornSweep g μ ν ψ y))) (hmass ▸ measure_ne_top ν univ)
  rw [havg, ENNReal.ofReal_le_one, Real.exp_le_one_iff] at hy₁
  rw [havg, ENNReal.one_le_ofReal, Real.one_le_exp_iff] at hy₂
  exact abs_le.2 ⟨by linarith [hω y₁ y], by linarith [hω y y₂]⟩

/-- A sweep has oscillation at most `b - a`, whatever the potential it is applied to. -/
theorem sinkhornSweep_sub_le (hμ : μ ≠ 0) (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (ν : Measure Y) (ψ : Y → ℝ) (y y' : Y) :
    sinkhornSweep g μ ν ψ y - sinkhornSweep g μ ν ψ y' ≤ b - a := by
  by_cases hφ : Integrable (fun x ↦ Real.exp ((-logIntegralExp g ν ψ) x)) μ
  swap
  · obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.2 hμ)
    rw [sinkhornSweep, logIntegralExp_eq_zero_of_not_integrable (hg.comp measurable_swap)
      (fun z ↦ hgab z.swap) hφ]
    simpa using (hgab (x, y)).1.trans (hgab (x, y)).2
  have hi (y : Y) := integrable_exp_add_of_integrable_exp (h := g ∘ Prod.swap) (a := y)
    ((hg.comp measurable_swap).comp measurable_prodMk_left) (fun x ↦ (hgab (x, y)).2) hφ
  have := abs_logIntegralExp_sub_sub_le hμ (hi y') (hi y) (c := 0) (δ := b - a) fun x ↦ by
    rw [sub_zero, add_sub_add_right_eq_sub]
    exact Real.dist_le_of_mem_Icc (hgab (x, y')) (hgab (x, y))
  simp only [sinkhornSweep, Pi.neg_apply]
  linarith [le_abs_self (logIntegralExp (g ∘ Prod.swap) μ (-logIntegralExp g ν ψ) y' -
    logIntegralExp (g ∘ Prod.swap) μ (-logIntegralExp g ν ψ) y - 0)]

/-- **The Sinkhorn iteration contracts oscillations.** For a kernel with values in `[a, b]`, the
difference of the `n`-th iterates of the sweep started at two potentials has oscillation at most
`tanh ((b - a) / 2) ^ (2 * n)` times that of the difference of the potentials. -/
theorem sinkhornSweep_iterate_sub_sub_sub_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (hψ₁ : Integrable (fun y ↦ Real.exp (ψ₁ y)) ν) (hψ₂ : Integrable (fun y ↦ Real.exp (ψ₂ y)) ν)
    {ω : ℝ} (hω : ∀ y y', (ψ₁ y - ψ₂ y) - (ψ₁ y' - ψ₂ y') ≤ ω) (n : ℕ) (y y' : Y) :
    ((sinkhornSweep g μ ν)^[n] ψ₁ y - (sinkhornSweep g μ ν)^[n] ψ₂ y) -
      ((sinkhornSweep g μ ν)^[n] ψ₁ y' - (sinkhornSweep g μ ν)^[n] ψ₂ y') ≤
        ω * Real.tanh ((b - a) / 2) ^ (2 * n) := by
  by_cases h0 : μ = 0 ∨ ν = 0
  · -- Then a sweep does not depend on the potential it is applied to.
    have hS : sinkhornSweep g μ ν ψ₁ = sinkhornSweep g μ ν ψ₂ := by
      rcases h0 with rfl | rfl <;> ext <;> simp [sinkhornSweep, logIntegralExp]
    have hω0 : 0 ≤ ω := by simpa using hω y y
    cases n with
    | zero => simpa using hω y y'
    | succ n =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hS, sub_self, sub_self,
        sub_self, pow_mul]
      positivity
  obtain ⟨hμ, hν⟩ := not_or.1 h0
  induction n generalizing ψ₁ ψ₂ ω with
  | zero => simpa using hω y y'
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine (ih (integrable_exp_sinkhornSweep hg hgab μ ν ψ₁)
      (integrable_exp_sinkhornSweep hg hgab μ ν ψ₂)
      (neg_logIntegralExp_sub_sub_sub_le hμ (hg.comp measurable_swap) (fun z ↦ hgab z.swap)
        (integrable_exp_neg_logIntegralExp hg hgab ν ψ₁)
        (integrable_exp_neg_logIntegralExp hg hgab ν ψ₂)
        (neg_logIntegralExp_sub_sub_sub_le hν hg hgab hψ₁ hψ₂ hω))).trans_eq ?_
    ring

/-- The sweep is `1`-Lipschitz for the uniform distance, also modulo constants: if `ψ₁ - ψ₂` is
within `ω` of a constant `c`, then so is the difference of their sweeps. -/
theorem abs_sinkhornSweep_sub_sub_le [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (hψ₁ : Integrable (fun y ↦ Real.exp (ψ₁ y)) ν) (hψ₂ : Integrable (fun y ↦ Real.exp (ψ₂ y)) ν)
    {c ω : ℝ} (hω : ∀ y, |ψ₁ y - ψ₂ y - c| ≤ ω) (y : Y) :
    |sinkhornSweep g μ ν ψ₁ y - sinkhornSweep g μ ν ψ₂ y - c| ≤ ω := by
  have := abs_neg_logIntegralExp_sub_add_le hμ (hg.comp measurable_swap) (fun z ↦ hgab z.swap)
    (integrable_exp_neg_logIntegralExp hg hgab ν ψ₁)
    (integrable_exp_neg_logIntegralExp hg hgab ν ψ₂)
    (abs_neg_logIntegralExp_sub_add_le hν hg hgab hψ₁ hψ₂ hω) y
  rwa [neg_neg] at this

/-- **The Sinkhorn iteration started at `0` converges** to a fixed point of the sweep, when `μ` and
`ν` have the same nonzero mass. -/
private theorem exists_tendsto_sinkhornSweep_iterate [IsFiniteMeasure μ] (hμν : μ univ = ν univ)
    (hν : ν ≠ 0) (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b) :
    ∃ ψ : Y → ℝ, sinkhornSweep g μ ν ψ = ψ ∧
      ∀ y, Tendsto (fun n ↦ (sinkhornSweep g μ ν)^[n] 0 y) atTop (𝓝 (ψ y)) := by
  have : IsFiniteMeasure ν := ⟨hμν ▸ measure_lt_top μ univ⟩
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.1 (hμν ▸ Measure.measure_univ_ne_zero.2 hν)
  have h0 : Integrable (fun y ↦ Real.exp ((0 : Y → ℝ) y)) ν := by simp
  have hm (n : ℕ) : Measurable ((sinkhornSweep g μ ν)^[n] 0) :=
    measurable_sinkhornSweep_iterate hg measurable_const n
  have hi (n : ℕ) := integrable_exp_sinkhornSweep_iterate (μ := μ) hg hgab h0 n
  -- Consecutive iterates are at uniform distance at most `(b - a) * r ^ n`.
  set r := Real.tanh ((b - a) / 2) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := Real.tanh_sq_lt_one _
  have hdist (y : Y) (n : ℕ) : dist ((sinkhornSweep g μ ν)^[n] 0 y)
      ((sinkhornSweep g μ ν)^[n + 1] 0 y) ≤ (b - a) * r ^ n := by
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', ← pow_mul]
    refine abs_sinkhornSweep_sub_le hμν hν hg hgab (hm n) (hi n) (fun y y' ↦ ?_) y
    rw [← Function.iterate_succ_apply' (sinkhornSweep g μ ν) n 0, Function.iterate_succ_apply]
    exact sinkhornSweep_iterate_sub_sub_sub_le hg hgab
      (integrable_exp_sinkhornSweep hg hgab μ ν 0) h0
      (fun y y' ↦ by simpa using sinkhornSweep_sub_le hμ hg hgab ν 0 y y') n y y'
  choose ψ hψ using fun y ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (b - a) hr1 (hdist y))
  have hest (n : ℕ) (y : Y) : |(sinkhornSweep g μ ν)^[n] 0 y - ψ y - 0| ≤
      (b - a) * r ^ n / (1 - r) := by
    rw [sub_zero]
    exact dist_le_of_le_geometric_of_tendsto r (b - a) hr1 (hdist y) (hψ y) n
  have hψi : Integrable (fun y ↦ Real.exp (ψ y)) ν := by
    simpa only [one_mul] using ProbabilityTheory.integrable_exp_mul_of_le (μ := ν) 1 _ zero_le_one
      (measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 hψ)).aemeasurable
      (ae_of_all _ fun y ↦ le_of_abs_le (by simpa using hest 0 y))
  refine ⟨ψ, funext fun y ↦ ?_, hψ⟩
  -- The sweep is `1`-Lipschitz, so it maps the uniform limit `ψ` to the same limit.
  have hlim : Tendsto (fun n : ℕ ↦ (b - a) * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (b - a)).div_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim) ((tendsto_add_atTop_iff_nat 1).2 (hψ y))
  rw [Function.iterate_succ_apply', Real.dist_eq, ← sub_zero (_ - _)]
  exact abs_sinkhornSweep_sub_sub_le hμ hν hg hgab (hi n) hψi (hest n) y

/-- If the iteration started at `ψ₁` converges to the fixed point `ψ`, then the oscillation of
`ψ₁ - ψ` bounds its size: no additive constant is lost. -/
private theorem abs_sub_le_of_tendsto_sinkhornSweep_iterate [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hν : ν ≠ 0) (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b)
    (hψ₁ : Integrable (fun y ↦ Real.exp (ψ₁ y)) ν) (hfix : sinkhornSweep g μ ν ψ = ψ) {ω : ℝ}
    (hω : ∀ y y', (ψ₁ y - ψ y) - (ψ₁ y' - ψ y') ≤ ω)
    {y : Y} (hlim : Tendsto (fun n ↦ (sinkhornSweep g μ ν)^[n] ψ₁ y) atTop (𝓝 (ψ y))) :
    |ψ₁ y - ψ y| ≤ ω := by
  have hψ := hfix ▸ integrable_exp_sinkhornSweep (ν := ν) hg hgab μ ν ψ
  -- Every iterate is as close to `ψ + c` as `ψ₁`, where `c = ψ₁(y) - ψ(y)`; let them converge.
  have hk (k : ℕ) (y' : Y) :
      |(sinkhornSweep g μ ν)^[k] ψ₁ y' - ψ y' - (ψ₁ y - ψ y)| ≤ ω := by
    induction k generalizing y' with
    | zero => exact abs_sub_le_iff.2 ⟨hω y' y, hω y y'⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← congrFun hfix y']
      exact abs_sinkhornSweep_sub_sub_le hμ hν hg hgab
        (integrable_exp_sinkhornSweep_iterate hg hgab hψ₁ k) hψ ih y'
  have := le_of_tendsto (((hlim.sub_const (ψ y)).sub_const (ψ₁ y - ψ y)).abs)
    (Eventually.of_forall fun k ↦ hk k y)
  rwa [sub_self, zero_sub, abs_neg] at this

/-- **Geometric convergence of the Schrödinger potentials.** Let `μ` and `ν` be measures of the
same mass and `g` a measurable function on `X × Y` with values in `[a, b]`. Let
`ψₙ` be the `n`-th iterate of the Sinkhorn sweep started at `0`, and `φₙ = -logIntegralExp g ν ψₙ`
its row potential. Then the sweep has a measurable fixed point `ψ`, and with
`t = tanh ((b - a) / 2) < 1` and `φ = -logIntegralExp g ν ψ`:

* `ψₙ` is within `(b - a) * t ^ (2 * n)` of `ψ`, and `φₙ` within the same distance of `φ`;
* `φₙ(x) + ψₙ₊₁(y)`, the log-density of an iterate of proportional fitting, is within
  `(b - a) * t ^ (2 * n + 1)` of `φ(x) + ψ(y)`.

All bounds are uniform, and no additive constant has to be subtracted. For `n = 0` the first bound
reads `|ψ| ≤ b - a`. -/
theorem exists_sinkhornSweep_eq_self_and_abs_iterate_sub_le (hμν : μ univ = ν univ)
    (hg : Measurable g) (hab : a ≤ b) (hgab : ∀ z, g z ∈ Icc a b) :
    ∃ ψ : Y → ℝ, Measurable ψ ∧ sinkhornSweep g μ ν ψ = ψ ∧
      (∀ n y, |(sinkhornSweep g μ ν)^[n] 0 y - ψ y| ≤
        (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n)) ∧
      (∀ n x, |(-logIntegralExp g ν ((sinkhornSweep g μ ν)^[n] 0)) x -
        (-logIntegralExp g ν ψ) x| ≤ (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n)) ∧
      ∀ n x y, |((-logIntegralExp g ν ((sinkhornSweep g μ ν)^[n] 0)) x +
        (sinkhornSweep g μ ν)^[n + 1] 0 y) - ((-logIntegralExp g ν ψ) x + ψ y)| ≤
          (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n + 1) := by
  have ht : 0 ≤ Real.tanh ((b - a) / 2) := Real.tanh_nonneg_iff.2 (by linarith)
  by_cases hν : ν = 0 ∨ ¬IsFiniteMeasure ν
  · -- If the common mass is `0` or `∞`, all potentials vanish.
    have hμ : μ = 0 ∨ ¬IsFiniteMeasure μ := by
      simpa only [← Measure.measure_univ_eq_zero, not_isFiniteMeasure_iff, hμν] using hν
    have hS : sinkhornSweep g μ ν 0 = 0 := by
      rw [sinkhornSweep, logIntegralExp_zero_eq_zero hg hgab hν, neg_zero,
        logIntegralExp_zero_eq_zero (hg.comp measurable_swap) (fun z ↦ hgab z.swap) hμ, neg_zero]
    have := sub_nonneg.2 hab
    refine ⟨0, measurable_const, hS, fun n y ↦ ?_, fun n x ↦ ?_, fun n x y ↦ ?_⟩ <;>
      simp only [Function.iterate_fixed hS, sub_self, abs_zero] <;> positivity
  rw [not_or, not_not] at hν
  obtain ⟨hν, _⟩ := hν
  have : IsFiniteMeasure μ := ⟨hμν ▸ measure_lt_top ν univ⟩
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.1 (hμν ▸ Measure.measure_univ_ne_zero.2 hν)
  obtain ⟨ψ, hfix, hlim⟩ := exists_tendsto_sinkhornSweep_iterate hμν hν hg hgab
  have hψ := hfix ▸ integrable_exp_sinkhornSweep (ν := ν) hg hgab μ ν ψ
  have hi (n : ℕ) := integrable_exp_sinkhornSweep_iterate (μ := μ) (ν := ν) (ψ := 0) hg hgab
    (by simp) n
  -- The oscillation of `ψₙ - ψ`.
  have hosc (n : ℕ) (y y' : Y) : ((sinkhornSweep g μ ν)^[n] 0 y - ψ y) -
      ((sinkhornSweep g μ ν)^[n] 0 y' - ψ y') ≤
        (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n) := by
    have := sinkhornSweep_iterate_sub_sub_sub_le (μ := μ) hg hgab (hi 0) hψ (ω := b - a)
      (fun y y' ↦ by
        have := sinkhornSweep_sub_le hμ hg hgab ν ψ y' y
        rw [hfix] at this
        simpa [neg_add_eq_sub] using this) n y y'
    rwa [Function.iterate_fixed hfix] at this
  have hψn (n : ℕ) (y : Y) : |(sinkhornSweep g μ ν)^[n] 0 y - ψ y| ≤
      (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n) := by
    refine abs_sub_le_of_tendsto_sinkhornSweep_iterate hμ hν hg hgab (hi n) hfix (hosc n) ?_
    simpa only [Function.iterate_add_apply] using (tendsto_add_atTop_iff_nat n).2 (hlim y)
  refine ⟨ψ, hfix ▸ measurable_sinkhornSweep_of_mem_Icc hg hgab μ ν ψ, hfix, hψn, fun n x ↦ ?_,
    fun n x y ↦ ?_⟩
  · simpa using abs_neg_logIntegralExp_sub_add_le hν hg hgab (hi n) hψ (c := 0)
      (by simpa using hψn n) x
  · -- The column step cancels the value at `x` of the change of the row potential.
    have hφ := neg_logIntegralExp_sub_sub_sub_le hν hg hgab (hi n) hψ (hosc n)
    have := abs_neg_logIntegralExp_sub_add_le hμ (hg.comp measurable_swap) (fun z ↦ hgab z.swap)
      (integrable_exp_neg_logIntegralExp hg hgab ν _)
      (integrable_exp_neg_logIntegralExp hg hgab ν ψ)
      (fun x' ↦ abs_sub_le_iff.2 ⟨hφ x' x, hφ x x'⟩) y
    rw [← sinkhornSweep, ← sinkhornSweep, hfix,
      ← Function.iterate_succ_apply' (sinkhornSweep g μ ν) n 0] at this
    convert this using 1
    · congr 1; ring
    · ring

end Sweep

section Existence

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {g : X × Y → ℝ} {M : ℝ}

/-- **A fixed point of the Sinkhorn sweep solves the Schrödinger system.** Let `μ` be a finite
measure, `ν` a measure of the same mass, and `g` a bounded measurable function on `X × Y`. If `ψ`
is a fixed point of the sweep and `φ = -logIntegralExp g ν ψ` is its row potential, then
`exp (φ(x) + ψ(y) + g(x, y))` is the density, against `μ.prod ν`, of a coupling of `μ` and `ν`. No
regularity of `ψ` is assumed: a fixed point is bounded and measurable
(`TauCeti.exists_abs_sinkhornSweep_le`, `TauCeti.measurable_sinkhornSweep_of_mem_Icc`). -/
theorem isCoupling_withDensity_exp_of_sinkhornSweep_eq_self [IsFiniteMeasure μ]
    (hμν : μ univ = ν univ) (hg : Measurable g) (hgM : ∀ z, |g z| ≤ M) {ψ : Y → ℝ}
    (hfix : sinkhornSweep g μ ν ψ = ψ) :
    IsCoupling ((μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((-logIntegralExp g ν ψ) z.1 + ψ z.2 + g z))) μ ν := by
  have : IsFiniteMeasure ν := ⟨hμν ▸ measure_lt_top μ univ⟩
  rcases eq_or_ne ν 0 with rfl | hν
  · obtain rfl : μ = 0 := Measure.measure_univ_eq_zero.1 (by simp [hμν])
    simp
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.1 (hμν ▸ Measure.measure_univ_ne_zero.2 hν)
  have hgab (z : X × Y) := abs_le.1 (hgM z)
  obtain ⟨hrow, hcol⟩ := lintegral_rows_and_columns hμ hν hg hgab
    (hfix ▸ integrable_exp_sinkhornSweep (ν := ν) hg hgab μ ν ψ)
  have hψ : Measurable ψ := hfix ▸ measurable_sinkhornSweep_of_mem_Icc hg hgab μ ν ψ
  have hφ := measurable_logIntegralExp_of_mem_Icc hg hgab ν ψ
  exact isCoupling_withDensity_of_lintegral_eq hμν (by fun_prop) (ae_of_all _ hrow) (κ := 1)
    (ae_of_all _ fun y ↦ (hcol y).trans (by simp [hfix]))

/-- **The Schrödinger system for a bounded kernel.** Let `μ` be a finite measure, `ν` a measure of
the same mass, and `g` a bounded measurable function on `X × Y`. Then there are bounded measurable
potentials `φ` and `ψ` such that `exp (φ(x) + ψ(y) + g(x, y))` is the density, against
`μ.prod ν`, of a coupling of `μ` and `ν`. -/
theorem exists_isCoupling_withDensity_exp_add [IsFiniteMeasure μ]
    (hμν : μ univ = ν univ) (hg : Measurable g) (hgM : ∀ z, |g z| ≤ M) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ) (C : ℝ), Measurable φ ∧ Measurable ψ ∧ (∀ x, |φ x| ≤ C) ∧
      (∀ y, |ψ y| ≤ C) ∧ IsCoupling ((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 + g z))) μ ν := by
  have hgM' (z : X × Y) : |g z| ≤ |M| := (hgM z).trans (le_abs_self M)
  obtain ⟨ψ, hψ, hfix, hψn, -⟩ := exists_sinkhornSweep_eq_self_and_abs_iterate_sub_le
    (a := -|M|) (b := |M|) hμν hg (by linarith [abs_nonneg M]) fun z ↦ abs_le.1 (hgM' z)
  have hψC (y : Y) : |ψ y| ≤ |M| - -|M| := by simpa using hψn 0 y
  have hgab (z : X × Y) := abs_le.1 (hgM z)
  obtain ⟨C, hC⟩ := exists_abs_logIntegralExp_le_of_mem_Icc hg hgab ν ψ
  exact ⟨-logIntegralExp g ν ψ, ψ, max C (|M| - -|M|),
    (measurable_logIntegralExp_of_mem_Icc hg hgab ν ψ).neg, hψ,
    fun x ↦ (abs_neg _).trans_le ((hC x).trans (le_max_left _ _)),
    fun y ↦ (hψC y).trans (le_max_right _ _),
    isCoupling_withDensity_exp_of_sinkhornSweep_eq_self hμν hg hgM hfix⟩

/-- **The Schrödinger system against a reference measure with bounded log-density.** Let `μ` be a
finite measure, `ν` a measure of the same mass, and let the reference measure `R` have density
`exp g` against `μ.prod ν`, for a bounded measurable `g`. Then there are bounded measurable
potentials `φ` and `ψ` such that `exp (φ(x) + ψ(y))` is the density, against `R`, of a coupling of
`μ` and `ν`. -/
theorem exists_isCoupling_withDensity_exp_add_of_eq_withDensity [IsFiniteMeasure μ]
    {R : Measure (X × Y)} (hμν : μ univ = ν univ) (hg : Measurable g)
    (hgM : ∀ z, |g z| ≤ M)
    (hR : R = (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (Real.exp (g z))) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ) (C : ℝ), Measurable φ ∧ Measurable ψ ∧ (∀ x, |φ x| ≤ C) ∧
      (∀ y, |ψ y| ≤ C) ∧
      IsCoupling (R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) μ ν := by
  obtain ⟨φ, ψ, C, hφ, hψ, hφC, hψC, hσ⟩ := exists_isCoupling_withDensity_exp_add hμν hg hgM
  refine ⟨φ, ψ, C, hφ, hψ, hφC, hψC, ?_⟩
  rw [hR, ← withDensity_ofReal_exp_add (by fun_prop)]
  simpa only [add_comm (g _)] using hσ

/-- **The Schrödinger minimizer has a product density.** Let the reference measure `R` have density
`exp g` against `μ.prod ν`, for a bounded measurable `g`, and let `μ` be finite. Then a coupling of
`μ` and `ν` attaining the Schrödinger value has density `exp (φ(x) + ψ(y))` against `R`, for bounded
measurable potentials `φ` and `ψ`. Such a coupling exists whenever `μ` and `ν` have equal mass, by
`TauCeti.exists_isCoupling_withDensity_exp_add` and
`TauCeti.IsCoupling.klDiv_eq_schroedingerValue_of_eq_withDensity`. -/
theorem IsCoupling.exists_eq_withDensity_exp_add_of_klDiv_eq_schroedingerValue
    [IsFiniteMeasure μ] {π R : Measure (X × Y)} (hπ : IsCoupling π μ ν) (hg : Measurable g)
    (hgM : ∀ z, |g z| ≤ M)
    (hR : R = (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (Real.exp (g z)))
    (hπR : klDiv π R = schroedingerValue R μ ν) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ) (C : ℝ), Measurable φ ∧ Measurable ψ ∧ (∀ x, |φ x| ≤ C) ∧
      (∀ y, |ψ y| ≤ C) ∧ π = R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)) := by
  have := hπ.isFiniteMeasure
  have : IsFiniteMeasure ν := hπ.snd_eq ▸ inferInstance
  obtain ⟨φ, ψ, C, hφ, hψ, hφC, hψC, hσ⟩ :=
    exists_isCoupling_withDensity_exp_add_of_eq_withDensity hπ.measure_univ_eq hg hgM hR
  have : IsFiniteMeasure R := hR ▸ isFiniteMeasure_withDensity_ofReal_exp
    (ae_of_all _ fun z ↦ (abs_le.1 (hgM z)).2)
  have hφi : Integrable φ μ :=
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun x ↦ hφC x)
  have hψi : Integrable ψ ν :=
    Integrable.of_bound hψ.aestronglyMeasurable C (ae_of_all _ fun y ↦ hψC y)
  exact ⟨φ, ψ, C, hφ, hψ, hφC, hψC,
    hπ.eq_of_klDiv_eq_schroedingerValue_of_eq_withDensity hπR hσ rfl hφ hψ hφi hψi⟩

/-- **The entropic optimal plan for a bounded cost.** For probability measures `μ` and `ν`, a
bounded measurable cost `c` and a positive temperature `ε`, the regularised transport cost
`TauCeti.entropicTransportCost c ε μ ν` is attained by a coupling whose density against
`μ.prod ν` is `exp ((φ(x) + ψ(y) - c(x, y)) / ε)`, for bounded measurable potentials `φ` and
`ψ`. -/
theorem exists_isCoupling_lintegral_add_mul_klDiv_eq_entropicTransportCost
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    {B : ℝ≥0} (hcB : ∀ z, c z ≤ B) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ π, IsCoupling π μ ν ∧ ∫⁻ z, c z ∂π + ε * klDiv π (μ.prod ν) = entropicTransportCost c ε μ ν ∧
      ∃ (φ : X → ℝ) (ψ : Y → ℝ) (C : ℝ), Measurable φ ∧ Measurable ψ ∧ (∀ x, |φ x| ≤ C) ∧
        (∀ y, |ψ y| ≤ C) ∧ π = (μ.prod ν).withDensity fun z ↦
          ENNReal.ofReal (Real.exp ((φ z.1 + ψ z.2 - (c z).toReal) / ε)) := by
  have hε' : (0 : ℝ) < ε := by positivity
  have hcB' (z : X × Y) : (c z).toReal ≤ B :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top (hcB z)).trans_eq (ENNReal.coe_toReal B)
  obtain ⟨φ, ψ, C, hφ, hψ, hφC, hψC, hσ⟩ := exists_isCoupling_withDensity_exp_add
    (μ := μ) (ν := ν) (g := fun z ↦ -((c z).toReal / ε)) (M := B / ε) (by simp)
    (hc.ennreal_toReal.div_const _).neg fun z ↦ by
      rw [abs_neg, abs_div, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_pos hε']
      exact div_le_div_of_nonneg_right (hcB' z) hε'.le
  have hGibbs : ((μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 + -((c z).toReal / ε)))) =
      (μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((ε * φ z.1 + ε * ψ z.2 - (c z).toReal) / ε)) := by
    congr 1
    funext z
    congr 2
    field_simp
    ring
  rw [hGibbs] at hσ
  have hφi : Integrable (fun x ↦ ε * φ x) μ :=
    (Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun x ↦ hφC x)).const_mul _
  have hψi : Integrable (fun y ↦ ε * ψ y) ν :=
    (Integrable.of_bound hψ.aestronglyMeasurable C (ae_of_all _ fun y ↦ hψC y)).const_mul _
  have hopt := hσ.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    (φ := fun x ↦ ε * φ x) (ψ := fun y ↦ ε * ψ y) hc.aemeasurable
    (ae_of_all _ fun z ↦ ((hcB z).trans_lt ENNReal.coe_lt_top).ne) hε rfl hφi hψi
  refine ⟨_, hσ, hopt, fun x ↦ ε * φ x, fun y ↦ ε * ψ y, ε * C, hφ.const_mul _, hψ.const_mul _,
    fun x ↦ ?_, fun y ↦ ?_, rfl⟩
  · rw [abs_mul, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_left (hφC x) ε.coe_nonneg
  · rw [abs_mul, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_left (hψC y) ε.coe_nonneg

end Existence

end TauCeti
