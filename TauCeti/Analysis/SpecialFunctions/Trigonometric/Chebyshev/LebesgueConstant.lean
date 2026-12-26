/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Sinc

/-!
# The Lebesgue constant of the Chebyshev projection

The Lebesgue constant of the Chebyshev projection of degree `n` is
`Λ_n = (1/2π) ∫_{-π}^{π} |D_n(t)| dt`, the `L¹` norm of the Dirichlet kernel
`D_n(t) = 1 + 2 (cos t + ⋯ + cos nt)` (`TauCeti.chebyshevProjLebesgue`). Through `x = cos φ`, the
Chebyshev projection `f_n = ∑_{k ≤ n} a_k T_k` is the convolution of `θ ↦ f(cos θ)` with the
Dirichlet kernel (`TauCeti.chebyshevProj_cos_eq_integral`). Hence `‖f_n(x)‖ ≤ Λ_n M` on
`[-1, 1]` whenever `‖f‖ ≤ M` there and `θ ↦ f(cos θ)` is integrable on `[0, π]`, and continuous
`f` bounded by `1` bring `|f_n(1)|` arbitrarily close to `Λ_n`. The constant grows logarithmically:
`(4/π²) log(n + 1) ≤ Λ_n ≤ (4/π²) log(n + 1) + 3`.

## Main definitions

* `TauCeti.chebyshevProjLebesgue n`: the Lebesgue constant `Λ_n` of the Chebyshev projection.

## Main results

* `TauCeti.chebyshevProj_cos_eq_integral`: the integral form
  `f_n(cos φ) = (1/π) ∫₀^π ((D_n(θ - φ) + D_n(θ + φ))/2) f(cos θ) dθ`.
* `TauCeti.norm_chebyshevProj_le_chebyshevProjLebesgue_mul`: `‖f_n(x)‖ ≤ Λ_n M` on `[-1, 1]`
  when `‖f‖ ≤ M` there.
* `TauCeti.exists_continuous_lt_abs_chebyshevProj_one`: the bound is approached at `x = 1`.
* `TauCeti.four_div_pi_sq_mul_harmonic_le_chebyshevProjLebesgue`,
  `TauCeti.four_div_pi_sq_mul_log_le_chebyshevProjLebesgue`: `(4/π²) log(n + 1) ≤ (4/π²) H_n ≤ Λ_n`.
* `TauCeti.chebyshevProjLebesgue_le`: `Λ_n ≤ (4/π²) log(n + 1) + 3`.

The two bounds compare `|D_n(t)|` on `[0, π]` with `(2n + 1) |sinc((n + 1/2) t)|`, whose
integral over `[0, π]` is `2 ∫₀^{(n + 1/2)π} |sinc|`, and estimate the latter period by period.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 15.3,
  (15.10)–(15.11), which cites T. J. Rivlin, *An Introduction to the Approximation of Functions*,
  for the upper bound.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 9, §5.
-/

public section

noncomputable section

open Polynomial Real MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lebesgue constant of the Chebyshev projection of degree `n`,
`Λ_n = (1/2π) ∫_{-π}^{π} |1 + 2 ∑_{k=1}^{n} cos kt| dt`, the `L¹` norm of the Dirichlet kernel. -/
def chebyshevProjLebesgue (n : ℕ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in (-π)..π, |dirichletKernel n t|

/-- The defining formula of `TauCeti.chebyshevProjLebesgue`. -/
theorem chebyshevProjLebesgue_def (n : ℕ) :
    chebyshevProjLebesgue n = (2 * π)⁻¹ * ∫ t in (-π)..π, |dirichletKernel n t| :=
  (rfl)

/-- Since the Dirichlet kernel is even, `Λ_n = (1/π) ∫₀^π |D_n(t)| dt`. -/
theorem chebyshevProjLebesgue_eq_integral_zero_pi (n : ℕ) :
    chebyshevProjLebesgue n = π⁻¹ * ∫ t in 0..π, |dirichletKernel n t| := by
  have hint (a b : ℝ) : IntervalIntegrable (fun t ↦ |dirichletKernel n t|) volume a b :=
    (continuous_dirichletKernel n).abs.intervalIntegrable a b
  have hneg : ∫ t in (-π)..0, |dirichletKernel n t| = ∫ t in 0..π, |dirichletKernel n t| := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) fun t ↦ |dirichletKernel n t|
    simp only [dirichletKernel_neg, neg_zero] at this
    exact this.symm
  rw [chebyshevProjLebesgue_def, ← intervalIntegral.integral_add_adjacent_intervals (hint _ 0)
    (hint 0 _), hneg]
  field_simp
  ring

/-- `Λ₀ = 1`. -/
@[simp]
theorem chebyshevProjLebesgue_zero : chebyshevProjLebesgue 0 = 1 := by
  simp only [chebyshevProjLebesgue_def, dirichletKernel_zero, abs_one,
    intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one]
  field_simp
  ring

/-- The Lebesgue constant of the Chebyshev projection is nonnegative. -/
theorem chebyshevProjLebesgue_nonneg (n : ℕ) : 0 ≤ chebyshevProjLebesgue n := by
  rw [chebyshevProjLebesgue_def]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ ↦ abs_nonneg _)

/-- The integrals of `|D_n(θ - φ)|` and `|D_n(θ + φ)|` over `θ ∈ [0, π]` add up to
`∫_{-π}^{π} |D_n| = 2π Λ_n`, by evenness and periodicity. -/
private theorem integral_abs_dirichletKernel_sub_add (n : ℕ) (φ : ℝ) :
    (∫ θ in 0..π, |dirichletKernel n (θ - φ)|) + ∫ θ in 0..π, |dirichletKernel n (θ + φ)| =
      2 * π * chebyshevProjLebesgue n := by
  have hcont : Continuous fun t ↦ |dirichletKernel n (t - φ)| := by fun_prop
  have h₁ : ∫ θ in 0..π, |dirichletKernel n (θ + φ)| =
      ∫ θ in (-π)..0, |dirichletKernel n (θ - φ)| := by
    have := intervalIntegral.integral_comp_neg (a := -π) (b := 0)
      fun θ ↦ |dirichletKernel n (θ + φ)|
    simp only [neg_zero, neg_neg] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← dirichletKernel_neg n (θ - φ), neg_sub, sub_eq_neg_add]
  have hper : Function.Periodic (fun t ↦ |dirichletKernel n t|) (2 * π) := fun t ↦ by
    simp only [dirichletKernel_periodic n t]
  rw [h₁, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right (fun t ↦ |dirichletKernel n t|) φ,
    show π - φ = -π - φ + 2 * π by ring, hper.intervalIntegral_add_eq (-π - φ) (-π),
    show -π + 2 * π = π by ring, chebyshevProjLebesgue_def]
  field_simp

/-- **The integral form of the Chebyshev projection.** If `θ ↦ f(cos θ)` is interval integrable
on `[0, π]`, then `f_n(cos φ) = (1/π) ∫₀^π ((D_n(θ - φ) + D_n(θ + φ))/2) f(cos θ) dθ`, with
`D_n` the Dirichlet kernel. -/
theorem chebyshevProj_cos_eq_integral {f : ℝ → E}
    (hf : IntervalIntegrable (fun θ ↦ f (cos θ)) volume 0 π) (n : ℕ) (φ : ℝ) :
    chebyshevProj f n (cos φ) = π⁻¹ • ∫ θ in 0..π,
      ((dirichletKernel n (θ - φ) + dirichletKernel n (θ + φ)) / 2) • f (cos θ) := by
  -- The kernel weights: `c₀ = 1` and `c_k = 2` for `k ≥ 1`.
  have hker (θ : ℝ) :
      ∑ k ∈ Finset.range (n + 1), (if k = 0 then 1 else 2) * cos (k * φ) * cos (k * θ) =
        (dirichletKernel n (θ - φ) + dirichletKernel n (θ + φ)) / 2 := by
    -- Split off the `k = 0` term; the remaining terms, indexed by `Icc 1 n`, have weight `2`.
    have h (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
        (if k = 0 then 1 else 2) * cos (k * φ) * cos (k * θ) =
          2 * (cos (k * θ) * cos (k * φ)) := by
      have hk₀ : k ≠ 0 := by grind
      simp only [hk₀, ↓reduceIte]
      ring
    rw [dirichletKernel_sub_add_dirichletKernel_add, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), zero_add, Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_congr rfl h, ← Finset.mul_sum]
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, cos_zero]
    ring
  simp_rw [← hker, Finset.sum_smul]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hf.continuousOn_smul (by fun_prop),
    Finset.smul_sum, chebyshevProj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Chebyshev.T_real_cos, chebyshevCoeff_def, mul_smul, intervalIntegral.integral_smul,
    smul_smul]
  congr 1
  push_cast
  ring

/-- **The Chebyshev projection is bounded by its Lebesgue constant.** If `‖f‖ ≤ M` on `[-1, 1]`
and `θ ↦ f(cos θ)` is interval integrable on `[0, π]`, then `‖f_n(x)‖ ≤ Λ_n M` on `[-1, 1]`. -/
theorem norm_chebyshevProj_le_chebyshevProjLebesgue_mul {f : ℝ → E}
    (hf : IntervalIntegrable (fun θ ↦ f (cos θ)) volume 0 π) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖f y‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖chebyshevProj f n x‖ ≤ chebyshevProjLebesgue n * M := by
  set φ := arccos x
  have hcont (s : ℝ) : Continuous fun θ ↦ |dirichletKernel n (θ + s)| := by fun_prop
  have hcont' : Continuous fun θ ↦ |dirichletKernel n (θ - φ)| := by fun_prop
  rw [← cos_arccos hx.1 hx.2, chebyshevProj_cos_eq_integral hf, norm_smul, norm_inv,
    Real.norm_of_nonneg pi_pos.le]
  have hle : ‖∫ θ in 0..π,
      ((dirichletKernel n (θ - φ) + dirichletKernel n (θ + φ)) / 2) • f (cos θ)‖ ≤
      ∫ θ in 0..π, (|dirichletKernel n (θ - φ)| + |dirichletKernel n (θ + φ)|) / 2 * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le pi_pos.le
      (Filter.Eventually.of_forall fun θ _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hfθ := hM (cos θ) ⟨neg_one_le_cos θ, cos_le_one θ⟩
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
    exact mul_le_mul (by gcongr; exact abs_add_le _ _) hfθ (norm_nonneg _) (by positivity)
  calc π⁻¹ * ‖∫ θ in 0..π,
        ((dirichletKernel n (θ - φ) + dirichletKernel n (θ + φ)) / 2) • f (cos θ)‖
      ≤ π⁻¹ * ∫ θ in 0..π, (|dirichletKernel n (θ - φ)| + |dirichletKernel n (θ + φ)|) / 2 * M :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = chebyshevProjLebesgue n * M := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
          intervalIntegral.integral_add (hcont'.intervalIntegrable _ _)
            ((hcont φ).intervalIntegrable _ _),
          integral_abs_dirichletKernel_sub_add]
        field_simp

/-- **The Lebesgue constant is attained in the limit at `x = 1`.** For every `ε > 0` some
continuous `f` with `|f| ≤ 1` has `Λ_n - ε < |f_n(1)|`. Together with
`TauCeti.norm_chebyshevProj_le_chebyshevProjLebesgue_mul`, this says that `Λ_n` is the norm of the
Chebyshev projection on the continuous functions on `[-1, 1]`. Such an `f` is
`D_n(θ) / (|D_n(θ)| + ε/2)` at `x = cos θ`, a continuous approximation of the sign of the kernel. -/
theorem exists_continuous_lt_abs_chebyshevProj_one (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ y, |f y| ≤ 1) ∧
      chebyshevProjLebesgue n - ε < |chebyshevProj f n 1| := by
  set δ := ε / 2 with hδ
  have hδ₀ : 0 < δ := by positivity
  set g : ℝ → ℝ := fun t ↦ dirichletKernel n t / (|dirichletKernel n t| + δ) with hg
  have hden (t : ℝ) : |dirichletKernel n t| + δ ≠ 0 := by positivity
  have hgcont : Continuous g :=
    (continuous_dirichletKernel n).div (by fun_prop) hden
  refine ⟨fun y ↦ g (arccos y), hgcont.comp continuous_arccos, fun y ↦ ?_, ?_⟩
  · rw [hg, abs_div, abs_of_pos (by positivity : 0 < |dirichletKernel n (arccos y)| + δ),
      div_le_one (by positivity)]
    linarith
  have hproj : chebyshevProj (fun y ↦ g (arccos y)) n 1 =
      π⁻¹ * ∫ θ in 0..π, dirichletKernel n θ * g θ := by
    have := chebyshevProj_cos_eq_integral (f := fun y ↦ g (arccos y))
      (((hgcont.comp continuous_arccos).comp continuous_cos).intervalIntegrable 0 π) n 0
    rw [cos_zero] at this
    rw [this, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    simp only [sub_zero, add_zero, smul_eq_mul, arccos_cos hθ.1 hθ.2]
    ring
  have hint : ∫ θ in 0..π, (|dirichletKernel n θ| - δ) ≤
      ∫ θ in 0..π, dirichletKernel n θ * g θ := by
    refine intervalIntegral.integral_mono_on pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
    rw [hg, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (dirichletKernel n θ), abs_nonneg (dirichletKernel n θ)]
  have hsub : ∫ θ in 0..π, (|dirichletKernel n θ| - δ) = π * chebyshevProjLebesgue n - π * δ := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
      chebyshevProjLebesgue_eq_integral_zero_pi, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [hproj]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  calc chebyshevProjLebesgue n - ε < π⁻¹ * (π * chebyshevProjLebesgue n - π * δ) := by
        field_simp
        linarith
    _ ≤ π⁻¹ * ∫ θ in 0..π, dirichletKernel n θ * g θ := by
        rw [← hsub]
        exact mul_le_mul_of_nonneg_left hint (by positivity)

/-- The scaled sinc function integrates over `[0, π]` to `2 ∫₀^{(n + 1/2)π} |sinc|`. -/
private theorem integral_mul_abs_sinc (n : ℕ) :
    ∫ t in 0..π, (2 * n + 1) * |sinc ((n + 1 / 2) * t)| =
      2 * ∫ u in 0..(n + 1 / 2) * π, |sinc u| := by
  have hN : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u ↦ |sinc u|) hN, mul_zero, smul_eq_mul,
    ← mul_assoc]
  congr 1
  field_simp

/-- **Harmonic lower bound for the Lebesgue constant**: `(4/π²) H_n ≤ Λ_n`, with `H_n` the `n`-th
harmonic number. -/
theorem four_div_pi_sq_mul_harmonic_le_chebyshevProjLebesgue (n : ℕ) :
    4 / π ^ 2 * harmonic n ≤ chebyshevProjLebesgue n := by
  have hπ := pi_pos
  have hmono : ∫ u in 0..n * π, |sinc u| ≤ ∫ u in 0..(n + 1 / 2) * π, |sinc u| :=
    intervalIntegral.integral_mono_interval le_rfl (by positivity) (by nlinarith)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (continuous_sinc.abs.intervalIntegrable _ _)
  have hD : ∫ t in 0..π, (2 * n + 1) * |sinc ((n + 1 / 2) * t)| ≤
      ∫ t in 0..π, |dirichletKernel n t| :=
    intervalIntegral.integral_mono_on hπ.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun t ht ↦ mul_abs_sinc_le_abs_dirichletKernel n ht.1 ht.2
  rw [integral_mul_abs_sinc] at hD
  have h := two_div_pi_mul_harmonic_le_integral_abs_sinc n
  rw [chebyshevProjLebesgue_eq_integral_zero_pi]
  calc 4 / π ^ 2 * harmonic n = π⁻¹ * (2 * (2 / π * harmonic n)) := by field_simp; ring
    _ ≤ π⁻¹ * ∫ t in 0..π, |dirichletKernel n t| := by
        gcongr
        linarith

/-- **Logarithmic lower bound for the Lebesgue constant**: `(4/π²) log(n + 1) ≤ Λ_n`. -/
theorem four_div_pi_sq_mul_log_le_chebyshevProjLebesgue (n : ℕ) :
    4 / π ^ 2 * Real.log (n + 1) ≤ chebyshevProjLebesgue n := by
  refine le_trans ?_ (four_div_pi_sq_mul_harmonic_le_chebyshevProjLebesgue n)
  gcongr
  exact_mod_cast log_add_one_le_harmonic n

/-- **Logarithmic upper bound for the Lebesgue constant**: `Λ_n ≤ (4/π²) log(n + 1) + 3`. -/
theorem chebyshevProjLebesgue_le (n : ℕ) :
    chebyshevProjLebesgue n ≤ 4 / π ^ 2 * Real.log (n + 1) + 3 := by
  have hπ := pi_pos
  have hmono : ∫ u in 0..(n + 1 / 2) * π, |sinc u| ≤ ∫ u in 0..(n + 1) * π, |sinc u| :=
    intervalIntegral.integral_mono_interval le_rfl (by positivity) (by nlinarith)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (continuous_sinc.abs.intervalIntegrable _ _)
  have hD : ∫ t in 0..π, |dirichletKernel n t| ≤
      ∫ t in 0..π, ((2 * n + 1) * |sinc ((n + 1 / 2) * t)| + π ^ 2 / 24) :=
    intervalIntegral.integral_mono_on hπ.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun t ht ↦ abs_dirichletKernel_le_mul_abs_sinc_add n ht.1 ht.2
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, integral_mul_abs_sinc,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hD
  have h := integral_abs_sinc_le_pi_add_two_div_pi_mul_harmonic n
  have hH : (harmonic n : ℝ) ≤ 1 + Real.log (n + 1) := by
    refine (harmonic_le_one_add_log n).trans ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · gcongr
      linarith
  -- `4/π² + π²/24 ≤ 1`, from `3 < π < 3.15`.
  have hconst : 4 / π ^ 2 + π ^ 2 / 24 ≤ 1 := by
    have h₃ := pi_gt_three
    have h₄ := pi_lt_d2
    rw [div_add_div _ _ (by positivity) (by norm_num), div_le_one (by positivity)]
    nlinarith [mul_pos (by nlinarith : (0 : ℝ) < π ^ 2 - 9) (by nlinarith : (0 : ℝ) < 15 - π ^ 2)]
  rw [chebyshevProjLebesgue_eq_integral_zero_pi]
  calc π⁻¹ * ∫ t in 0..π, |dirichletKernel n t|
      ≤ π⁻¹ * (2 * (π + 2 / π * harmonic n) + π * (π ^ 2 / 24)) := by
        gcongr
        linarith
    _ = 2 + 4 / π ^ 2 * harmonic n + π ^ 2 / 24 := by field_simp; ring
    _ ≤ 2 + 4 / π ^ 2 * (1 + Real.log (n + 1)) + π ^ 2 / 24 := by gcongr
    _ ≤ 4 / π ^ 2 * Real.log (n + 1) + 3 := by linarith

end TauCeti
