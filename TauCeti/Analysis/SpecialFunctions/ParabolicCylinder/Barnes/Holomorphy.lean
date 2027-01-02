/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Barnes.Kernel
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Holomorphy of the Barnes integrals of the parabolic cylinder functions

The Barnes integrals DLMF 12.5.8–12.5.9 of `U(a, z)` and `V(a, z)` are, up to the factor
`1/Γ(A)` and elementary factors, the integrals over a vertical line `t = c + iy` of the kernels

  `Γ(t) Γ(A - 2t) 2^t z^(2t)` and `Γ(t) Γ(A - 2t) 2^t z^(2t) cos (π t)`,

with `A = 1/2 + a` for `U` and `A = 1/2 - a` for `V`. For a fixed line, these integrals are
holomorphic in the pair `(A, z)`, on the open set where the line avoids the poles `t = (A + n) / 2`
of `Γ(A - 2t)` and `z ≠ 0` lies in the sector `|arg z| < 3π/4`, respectively `|arg z| < π/4`. The
admissible `A` form the half-plane `Re A > 2c` and vertical strips of width `1` to its left. When
`c > 0`, the line separates the poles of `Γ(t)` from those of `Γ(A - 2t)` for `A` in the
half-plane. In the strips, finitely many poles of `Γ(A - 2t)` lie to the left of the line.

Holomorphy in `(A, z)` jointly is what the identity theorem needs to continue an identity between
such an integral and a parabolic cylinder function in the parameter as well as in the variable.
Holomorphy in `z` for a fixed `A` is stated separately. Holomorphy in `A` for a fixed `z` is
`AnalyticOnNhd.along_fst`.

## Main results

* `Complex.analyticOnNhd_uncurry_integral_barnes_kernel`: the integral of the kernel of `U` is
  holomorphic in `(A, z)`.
* `Complex.analyticOnNhd_uncurry_integral_barnes_kernel_mul_cos`: the same for the kernel of `V`.
* `Complex.analyticOnNhd_integral_barnes_kernel`,
  `Complex.analyticOnNhd_integral_barnes_kernel_mul_cos`: for a fixed `A`, the integrals are
  holomorphic in `z` on the sectors `|arg z| < 3π/4` and `|arg z| < π/4`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(iii)](https://dlmf.nist.gov/12.5.iii),
  equations 12.5.8 and 12.5.9.
-/

public section

open Complex Filter Set MeasureTheory TauCeti
open scoped Real Topology

namespace Complex

/-- For `α ≤ π`, the pairs `(A, z)` for which the line `Re t = c` avoids the poles of `Γ(A - 2t)`
and `z ≠ 0` lies in the sector `|arg z| < α` form an open set. -/
private theorem isOpen_barnes_domain (c : ℝ) {α : ℝ} (hα : α ≤ π) :
    IsOpen {p : ℂ × ℂ | (∀ n : ℕ, 2 * c ≠ p.1.re + n) ∧ |arg p.2| < α ∧ p.2 ≠ 0} := by
  have h₁ : IsOpen {A : ℂ | ∀ n : ℕ, 2 * c ≠ A.re + n} := Metric.isOpen_iff.mpr fun A hA ↦ by
    obtain ⟨δ, hδ, h⟩ := exists_ball_re_add_ne_neg_natCast_and_lt_iff A (σ := -(2 * c))
      fun n hn ↦ hA n (by linarith)
    exact ⟨δ, hδ, fun w hw n hn ↦ (h w hw).1 n (by linarith)⟩
  have h₂ : {z : ℂ | |arg z| < α ∧ z ≠ 0} = {z : ℂ | z ∈ slitPlane ∧ |arg z| < α} :=
    Set.ext fun z ↦ ⟨fun hz ↦ ⟨mem_slitPlane_of_abs_arg_lt (hz.1.trans_le hα) hz.2, hz.1⟩,
      fun hz ↦ ⟨hz.2, slitPlane_ne_zero hz.1⟩⟩
  exact (h₁.preimage continuous_fst).inter
    ((h₂ ▸ isOpen_slitPlane_inter_abs_arg_lt α).preimage continuous_snd)

/-- At a point `t` that is not a pole of `Γ(A - 2t)`, the Barnes kernel is differentiable in the
pair `(A, z)`, for `z` in the slit plane. -/
private theorem differentiableAt_barnes_kernel_uncurry (t : ℂ) {p : ℂ × ℂ}
    (hA : ∀ n : ℕ, p.1 - 2 * t ≠ -n) (hz : p.2 ∈ slitPlane) :
    DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Gamma t * Gamma (p.1 - 2 * t) * 2 ^ t * p.2 ^ (2 * t)) p := by
  have h₁ : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ Gamma (p.1 - 2 * t)) p :=
    (differentiableAt_Gamma _ hA).comp p (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2 ^ (2 * t)) p :=
    differentiableAt_snd.cpow_const hz
  exact ((h₁.const_mul _).mul_const _).mul h₂

/-- An integral over the line `t = c + iy` of the Barnes kernel times a continuous factor `h` is
holomorphic in `(A, z)`, if on compact sets of parameters the integrand has a common exponential
bound. -/
private theorem analyticOnNhd_integral_barnes_kernel_mul {c α : ℝ} (hα : α ≤ π)
    (hc : ∀ n : ℕ, c ≠ -n) {h : ℝ → ℂ} (hh : Continuous h)
    (hbound : ∀ S ⊆ {p : ℂ × ℂ | (∀ n : ℕ, 2 * c ≠ p.1.re + n) ∧ |arg p.2| < α ∧ p.2 ≠ 0},
      IsCompact S → ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ p ∈ S, ∀ y : ℝ,
        ‖Gamma ((c : ℂ) + y * I) * Gamma (p.1 - 2 * ((c : ℂ) + y * I)) * 2 ^ ((c : ℂ) + y * I) *
          p.2 ^ (2 * ((c : ℂ) + y * I)) * h y‖ ≤ C * Real.exp (-κ * |y|)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ ∫ y : ℝ, Gamma ((c : ℂ) + y * I) *
      Gamma (p.1 - 2 * ((c : ℂ) + y * I)) * 2 ^ ((c : ℂ) + y * I) *
        p.2 ^ (2 * ((c : ℂ) + y * I)) * h y)
      {p | (∀ n : ℕ, 2 * c ≠ p.1.re + n) ∧ |arg p.2| < α ∧ p.2 ≠ 0} := by
  have hopen := isOpen_barnes_domain c hα
  refine analyticOnNhd_integral_of_dominated hopen
    (fun p hp ↦ ((continuous_barnes_kernel p.1 p.2 hc hp.1).mul hh).aestronglyMeasurable)
    (fun p hp ↦ ?_) (.of_forall fun y p hp ↦ ?_)
  · obtain ⟨S, hS, hpS, hSD⟩ := exists_compact_subset hopen hp
    obtain ⟨C, -, κ, hκ, hC⟩ := hbound S hSD hS
    exact ⟨S, mem_interior_iff_mem_nhds.mp hpS, fun y ↦ C * Real.exp (-κ * |y|),
      by simpa only [neg_mul] using (integrable_exp_neg_mul_abs hκ).const_mul C,
      .of_forall fun y q hq ↦ hC q hq y⟩
  · refine ((differentiableAt_barnes_kernel_uncurry _ (fun n hn ↦ hp.1 n ?_)
      (mem_slitPlane_of_abs_arg_lt (hp.2.1.trans_le hα) hp.2.2)).mul_const
        (h y)).differentiableWithinAt
    have := congrArg re hn
    simp at this
    linarith

/-- **The Barnes integral of `U` is holomorphic in both parameters.** On a line `Re t = c` that
avoids the poles of `Γ(t)`, the integral of `Γ(t) Γ(A - 2t) 2^t z^(2t)`, `t = c + iy`, is
holomorphic in `(A, z)` where `2c ∉ Re A + ℕ`, `|arg z| < 3π/4` and `z ≠ 0`. -/
theorem analyticOnNhd_uncurry_integral_barnes_kernel {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ ∫ y : ℝ, Gamma ((c : ℂ) + y * I) *
      Gamma (p.1 - 2 * ((c : ℂ) + y * I)) * 2 ^ ((c : ℂ) + y * I) *
        p.2 ^ (2 * ((c : ℂ) + y * I)))
      {p | (∀ n : ℕ, 2 * c ≠ p.1.re + n) ∧ |arg p.2| < 3 * π / 4 ∧ p.2 ≠ 0} := by
  simpa using analyticOnNhd_integral_barnes_kernel_mul (α := 3 * π / 4) (h := fun _ ↦ 1)
    (by linarith [Real.pi_pos]) hc continuous_const fun S hSD hS ↦ by
      simpa using exists_norm_barnes_kernel_le_exp_of_isCompact hS hc (fun p hp ↦ (hSD hp).1)
        (fun p hp ↦ (hSD hp).2.1) fun p hp ↦ (hSD hp).2.2

/-- **The Barnes integral of `V` is holomorphic in both parameters.** On a line `Re t = c` that
avoids the poles of `Γ(t)`, the integral of `Γ(t) Γ(A - 2t) 2^t z^(2t) cos (π t)`, `t = c + iy`,
is holomorphic in `(A, z)` where `2c ∉ Re A + ℕ`, `|arg z| < π/4` and `z ≠ 0`. -/
theorem analyticOnNhd_uncurry_integral_barnes_kernel_mul_cos {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ ∫ y : ℝ, Gamma ((c : ℂ) + y * I) *
      Gamma (p.1 - 2 * ((c : ℂ) + y * I)) * 2 ^ ((c : ℂ) + y * I) *
        p.2 ^ (2 * ((c : ℂ) + y * I)) * cos (π * ((c : ℂ) + y * I)))
      {p | (∀ n : ℕ, 2 * c ≠ p.1.re + n) ∧ |arg p.2| < π / 4 ∧ p.2 ≠ 0} :=
  analyticOnNhd_integral_barnes_kernel_mul (by linarith [Real.pi_pos]) hc (by fun_prop)
    fun _ hSD hS ↦ exists_norm_barnes_kernel_mul_cos_le_exp_of_isCompact hS hc
      (fun _ hp ↦ (hSD hp).1) (fun _ hp ↦ (hSD hp).2.1) fun _ hp ↦ (hSD hp).2.2

/-- On a line `Re t = c` that avoids the poles of `Γ(t)` and of `Γ(A - 2t)`, the integral of the
Barnes kernel of `U` is holomorphic in `z` on the sector `|arg z| < 3π/4`, `z ≠ 0`. -/
theorem analyticOnNhd_integral_barnes_kernel (A : ℂ) {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n)
    (havoid : ∀ n : ℕ, 2 * c ≠ A.re + n) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ y : ℝ, Gamma ((c : ℂ) + y * I) *
      Gamma (A - 2 * ((c : ℂ) + y * I)) * 2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I)))
      {z : ℂ | |arg z| < 3 * π / 4 ∧ 0 < ‖z‖} :=
  (analyticOnNhd_uncurry_integral_barnes_kernel hc).along_snd.mono
    fun _ hz ↦ ⟨havoid, hz.1, norm_pos_iff.mp hz.2⟩

/-- On a line `Re t = c` that avoids the poles of `Γ(t)` and of `Γ(A - 2t)`, the integral of the
Barnes kernel of `V` (with the factor `cos (π t)`) is holomorphic in `z` on the sector
`|arg z| < π/4`, `z ≠ 0`. -/
theorem analyticOnNhd_integral_barnes_kernel_mul_cos (A : ℂ) {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n)
    (havoid : ∀ n : ℕ, 2 * c ≠ A.re + n) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ y : ℝ, Gamma ((c : ℂ) + y * I) *
      Gamma (A - 2 * ((c : ℂ) + y * I)) * 2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I)) *
        cos (π * ((c : ℂ) + y * I))) {z : ℂ | |arg z| < π / 4 ∧ 0 < ‖z‖} :=
  (analyticOnNhd_uncurry_integral_barnes_kernel_mul_cos hc).along_snd.mono
    fun _ hz ↦ ⟨havoid, hz.1, norm_pos_iff.mp hz.2⟩

end Complex
