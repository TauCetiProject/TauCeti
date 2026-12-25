/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic

/-!
# Coefficients of series in `e^{-z}` as integrals, and the minor arcs

Let `F(z) = ∑ aₙ e^{-nz}` converge on the vertical line `Re z = t`. The function
`θ ↦ F(t + iθ)` is `2π`-periodic, and its Fourier coefficients recover the `aₙ`:
`aₙ = (2π)⁻¹ ∫_{-π}^{π} F(t + iθ) e^{n(t + iθ)} dθ`. This is Cauchy's coefficient formula on the
circle `‖q‖ = e^{-t}` written in the coordinate `q = e^{-z}`; for a series converging on the right
half-plane it holds on every line `Re z = t > 0`.

In the circle method the circle is split into the major arc `|θ| ≤ t` and the minor arcs
`t ≤ |θ| ≤ π`. A bound `‖F(t + iθ)‖ ≤ B` on the minor arcs bounds their contribution by
`B e^{nt}`. If `F` is smaller than `t^β e^{A/t}` on the minor arcs by a factor `e^{-c/t}`, then at
the saddle-point radius `t = √(A/n)` the minor arcs are negligible against
`e^{2√(An)} n^{-β/2-3/4}`, the order of the major-arc integral when `F(z)` behaves like
`z^β e^{A/z}` as `z → 0`. What remains of `aₙ` is the major-arc integral, which a Gaussian
approximation evaluates.

## Main results

* `TauCeti.integral_mul_cexp_eq_two_pi_mul`: if `F(t + iθ) = ∑ aₘ e^{-m(t + iθ)}` for every real
  `θ`, then `∫_{-π}^{π} F(t + iθ) e^{n(t + iθ)} dθ = 2π aₙ`.
* `TauCeti.differentiableOn_of_hasSum_mul_cexp_neg_pow`: a series converging on the right
  half-plane has a holomorphic sum there.
* `TauCeti.norm_sub_inv_two_pi_mul_integral_le`: for `0 ≤ t ≤ π`, the minor arcs contribute at
  most `B e^{nt}`.
* `TauCeti.isLittleO_sub_inv_two_pi_mul_integral`: for a series converging on the right
  half-plane, at `t = √(A/n)` the minor arcs are `o(e^{2√(An)} n^{-β/2-3/4})`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example VIII.8, pp. 574–578.
* B. Braams, `lean-COMB`, files `COMB/Asymptotics/HardyRamanujan/Coefficient.lean` and
  `COMB/Asymptotics/HardyRamanujan/Split.lean`, <https://github.com/bjbraams/lean-COMB>, which
  formalize the coefficient integral and the split into arcs for the partition generating function.
-/

public section

open Complex Filter Asymptotics MeasureTheory
open scoped Real Topology Interval

namespace TauCeti

/-- The term `aₘ e^{-m(t + iθ)} e^{n(t + iθ)}` is `aₘ e^{(n - m)t}` times the Fourier character
`e^{i(n - m)θ}`. -/
private lemma mul_cexp_neg_pow_mul_cexp (a : ℂ) (t θ : ℝ) (m n : ℕ) :
    a * cexp (-(t + θ * I)) ^ m * cexp (n * (t + θ * I)) =
      a * cexp (((n - m : ℤ) : ℂ) * t) * cexp (((n - m : ℤ) : ℂ) * θ * I) := by
  rw [← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- On the line `Re z = t` the terms of `∑ aₘ e^{-mz}` have the norms of the terms at `z = t`. -/
private lemma norm_mul_cexp_neg_pow (a : ℂ) (t θ : ℝ) (m : ℕ) :
    ‖a * cexp (-(t + θ * I)) ^ m‖ = ‖a * cexp (-t) ^ m‖ := by
  simp [norm_pow, Complex.norm_exp]

/-- On a line `Re z = t` of convergence, `∑ aₘ e^{-mz}` converges absolutely: a convergent
series of complex numbers is absolutely convergent. -/
private lemma summable_norm_mul_cexp_neg_pow {a : ℕ → ℂ} {F : ℂ → ℂ} {t : ℝ}
    (hF : ∀ θ : ℝ, HasSum (fun m ↦ a m * cexp (-(t + θ * I)) ^ m) (F (t + θ * I))) :
    Summable fun m ↦ ‖a m * cexp (-t) ^ m‖ :=
  summable_norm_iff.2 (by simpa using (hF 0).summable)

/-- **Coefficients as integrals** (Cauchy's formula on a circle in the coordinate `q = e^{-z}`).
If `F(t + iθ) = ∑ aₘ e^{-m(t + iθ)}` for every real `θ`, then for every `n`,
`∫_{-π}^{π} F(t + iθ) e^{n(t + iθ)} dθ = 2π aₙ`. This applies on every line `Re z = t > 0` when
the series converges on the right half-plane. -/
theorem integral_mul_cexp_eq_two_pi_mul {a : ℕ → ℂ} {F : ℂ → ℂ} {t : ℝ}
    (hF : ∀ θ : ℝ, HasSum (fun m ↦ a m * cexp (-(t + θ * I)) ^ m) (F (t + θ * I))) (n : ℕ) :
    ∫ θ in -π..π, F (t + θ * I) * cexp (n * (t + θ * I)) = 2 * π * a n := by
  have hint (m : ℕ) : ∫ θ in -π..π, a m * cexp (-(t + θ * I)) ^ m * cexp (n * (t + θ * I)) =
      if m = n then 2 * π * a n else 0 := by
    simp_rw [mul_cexp_neg_pow_mul_cexp]
    rw [intervalIntegral.integral_const_mul, integral_cexp_intCast_mul_mul_I]
    by_cases h : m = n
    · subst h
      simp [mul_comm]
    · have h' : (n - m : ℤ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Ne.symm h)
      simp [h, h']
  -- Integrate term by term, dominating the `m`-th term by `‖aₘ e^{-mt}‖ e^{nt}`.
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (a := -π) (b := π)
    (F := fun m θ ↦ a m * cexp (-(t + θ * I)) ^ m * cexp (n * (t + θ * I)))
    (fun m _ ↦ ‖a m * cexp (-t) ^ m‖ * Real.exp (n * t))
    (fun m ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun θ _ ↦ by simp [Complex.norm_exp])
    (ae_of_all _ fun _ _ ↦ (summable_norm_mul_cexp_neg_pow hF).mul_right _)
    (intervalIntegrable_const (μ := volume)) (ae_of_all _ fun θ _ ↦ (hF θ).mul_right _)
  simp_rw [hint] at hsum
  exact hsum.unique (hasSum_ite_eq n _)

/-- **Holomorphy on the right half-plane.** If `F(z) = ∑ aₙ e^{-nz}` for `Re z > 0`, then `F` is
holomorphic on the right half-plane: on each half-plane `Re z > t > 0` the series is dominated by
the absolutely convergent series `∑ ‖aₙ e^{-nt}‖`. -/
theorem differentiableOn_of_hasSum_mul_cexp_neg_pow {a : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.re → HasSum (fun n ↦ a n * cexp (-z) ^ n) (F z)) :
    DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
  rintro z (hz : 0 < z.re)
  have ht : 0 < z.re / 2 := half_pos hz
  set U : Set ℂ := {w : ℂ | z.re / 2 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hs : Summable fun n ↦ ‖a n * cexp (-((z.re / 2 : ℝ) : ℂ)) ^ n‖ :=
    summable_norm_iff.2 (hF _ (by simpa using ht)).summable
  have hd : DifferentiableOn ℂ (fun w ↦ ∑' n, a n * cexp (-w) ^ n) U :=
    differentiableOn_tsum_of_summable_norm hs (fun n ↦ by fun_prop) hU fun n w hw ↦ by
      simp only [norm_mul, norm_pow, Complex.norm_exp, neg_re, ofReal_re]
      gcongr
      exact hw.le
  have hFU : DifferentiableOn ℂ F U :=
    hd.congr fun w hw ↦ (hF w (ht.trans hw)).tsum_eq.symm
  have hzU : z ∈ U := by simpa [U] using half_lt_self hz
  exact (hFU.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- On a line `Re z = t` of convergence, the sum of `∑ aₘ e^{-mz}` is continuous. -/
private lemma continuous_of_hasSum {a : ℕ → ℂ} {F : ℂ → ℂ} {t : ℝ}
    (hF : ∀ θ : ℝ, HasSum (fun m ↦ a m * cexp (-(t + θ * I)) ^ m) (F (t + θ * I))) :
    Continuous fun θ : ℝ ↦ F (t + θ * I) := by
  have h : (fun θ : ℝ ↦ F (t + θ * I)) = fun θ : ℝ ↦ ∑' m, a m * cexp (-(t + θ * I)) ^ m :=
    funext fun θ ↦ (hF θ).tsum_eq.symm
  rw [h]
  exact continuous_tsum (fun m ↦ by fun_prop) (summable_norm_mul_cexp_neg_pow hF)
    fun m θ ↦ (norm_mul_cexp_neg_pow _ _ _ _).le

/-- **The minor arcs.** Let `0 ≤ t ≤ π` and `F(t + iθ) = ∑ aₘ e^{-m(t + iθ)}` for every real
`θ`. If `‖F(t + iθ)‖ ≤ B` on the minor arcs `t ≤ |θ| ≤ π`, then `aₙ` differs from the major-arc
integral `(2π)⁻¹ ∫_{-t}^{t} F(t + iθ) e^{n(t + iθ)} dθ` by at most `B e^{nt}`. -/
theorem norm_sub_inv_two_pi_mul_integral_le {a : ℕ → ℂ} {F : ℂ → ℂ} {t B : ℝ} (ht : 0 ≤ t)
    (htπ : t ≤ π)
    (hF : ∀ θ : ℝ, HasSum (fun m ↦ a m * cexp (-(t + θ * I)) ^ m) (F (t + θ * I)))
    (hB : ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π → ‖F (t + θ * I)‖ ≤ B) (n : ℕ) :
    ‖a n - (2 * π)⁻¹ * ∫ θ in -t..t, F (t + θ * I) * cexp (n * (t + θ * I))‖ ≤
      B * Real.exp (n * t) := by
  set f : ℝ → ℂ := fun θ ↦ F (t + θ * I) * cexp (n * (t + θ * I))
  have hf : Continuous f := (continuous_of_hasSum hF).mul (by fun_prop)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB π (by rwa [abs_of_pos Real.pi_pos])
    (abs_of_pos Real.pi_pos).le)
  -- Each of the two minor arcs has length at most `π`, and `‖f‖ ≤ B e^{nt}` on it.
  have hside (u v : ℝ) (huv : u ≤ v) (hlen : v - u ≤ π)
      (hθ : ∀ θ ∈ Set.Ioc u v, t ≤ |θ| ∧ |θ| ≤ π) :
      ‖∫ θ in u..v, f θ‖ ≤ B * Real.exp (n * t) * π := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * Real.exp (n * t))
      fun θ hθ' ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le huv] at hθ'
      simp only [f, norm_mul, Complex.norm_exp]
      gcongr
      · exact hB θ (hθ θ hθ').1 (hθ θ hθ').2
      · simp
    · rw [abs_of_nonneg (sub_nonneg.2 huv)]
      gcongr
  have hleft := hside (-π) (-t) (by linarith) (by linarith) fun θ hθ ↦
    ⟨by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2],
      by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]⟩
  have hright := hside t π htπ (by linarith) fun θ hθ ↦
    ⟨by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1.le,
      by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]⟩
  -- Split `[-π, π]` into `[-π, -t]`, the major arc `[-t, t]` and `[t, π]`.
  have hsplit : ∫ θ in -π..π, f θ =
      (∫ θ in -π..-t, f θ) + (∫ θ in -t..t, f θ) + ∫ θ in t..π, f θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
  have heq : a n - (2 * π)⁻¹ * ∫ θ in -t..t, f θ =
      (2 * π)⁻¹ * ((∫ θ in -π..-t, f θ) + ∫ θ in t..π, f θ) := by
    have hcore : ∫ θ in -π..π, f θ = 2 * π * a n := integral_mul_cexp_eq_two_pi_mul hF n
    rw [hsplit] at hcore
    push_cast
    field_simp
    linear_combination -hcore
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖(∫ θ in -π..-t, f θ) + ∫ θ in t..π, f θ‖
      ≤ (2 * π)⁻¹ * (B * Real.exp (n * t) * π + B * Real.exp (n * t) * π) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hleft hright)
    _ = B * Real.exp (n * t) := by
        field_simp
        ring

/-- At the saddle-point radius `t = √(A/n)` the bound `M t^β e^{(A - c)/t} e^{nt}` on the minor
arcs is `e^{2√(An)} n^{-β/2-3/4}` times `M (√A)^β (√n)^{3/2} e^{-(c/√A)√n}`. -/
private lemma mul_rpow_mul_exp_mul_exp_eq {A β c M : ℝ} (hA : 0 < A) {n : ℕ} (hn : 0 < n) :
    M * √(A / n) ^ β * Real.exp ((A - c) / √(A / n)) * Real.exp (n * √(A / n)) =
      Real.exp (2 * √(A * n)) / (n : ℝ) ^ (β / 2 + 3 / 4) *
        (M * √A ^ β * (√(n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(c / √A) * √(n : ℝ)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u := √A with hu_def
  set s := √(n : ℝ) with hs_def
  have hu : 0 < u := Real.sqrt_pos.2 hA
  have hs : 0 < s := Real.sqrt_pos.2 hn'
  have hA' : A = u ^ 2 := (Real.sq_sqrt hA.le).symm
  have hn'' : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hn'.le).symm
  have hpow : (n : ℝ) ^ (β / 2 + 3 / 4) = s ^ β * s ^ (3 / 2 : ℝ) := by
    rw [hn'', ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    norm_num
    ring_nf
  rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le, ← hu_def, ← hs_def, Real.div_rpow hu.le hs.le,
    hpow]
  have hexp : Real.exp ((A - c) / (u / s)) * Real.exp (n * (u / s)) =
      Real.exp (2 * (u * s)) * Real.exp (-(c / u) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hA', hn'']
    field_simp
    ring
  rw [mul_assoc (M * _), hexp]
  field_simp

/-- **The minor arcs are negligible.** Let `F(z) = ∑ aₙ e^{-nz}` for `Re z > 0` and `A > 0`, and
suppose that for some `c > 0` and all small `t > 0`, `‖F(t + iθ)‖ ≤ M t^β e^{(A - c)/t}` on the
minor arcs `t ≤ |θ| ≤ π`. Then at the saddle-point radius `t = √(A/n)`, `aₙ` differs from the
major-arc integral `(2π)⁻¹ ∫_{-t}^{t} F(t + iθ) e^{n(t + iθ)} dθ` by
`o(e^{2√(An)} n^{-β/2-3/4})`. -/
theorem isLittleO_sub_inv_two_pi_mul_integral {a : ℕ → ℂ} {F : ℂ → ℂ} {A β M : ℝ} (hA : 0 < A)
    (hF : ∀ z : ℂ, 0 < z.re → HasSum (fun n ↦ a n * cexp (-z) ^ n) (F z))
    (hminor : ∃ c > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π →
      ‖F (t + θ * I)‖ ≤ M * t ^ β * Real.exp ((A - c) / t)) :
    (fun n : ℕ ↦ a n - (2 * π)⁻¹ * ∫ θ in -√(A / n)..√(A / n),
        F ((√(A / n) : ℂ) + θ * I) * cexp (n * ((√(A / n) : ℂ) + θ * I))) =o[atTop]
      fun n : ℕ ↦ Real.exp (2 * √(A * n)) / (n : ℝ) ^ (β / 2 + 3 / 4) := by
  obtain ⟨c, hc, hev⟩ := hminor
  -- The radius `√(A/n)` tends to `0` from the right.
  have hT0 : Tendsto (fun n : ℕ ↦ √(A / n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat A)
    rwa [Real.sqrt_zero] at h
  have hTpos : ∀ᶠ n : ℕ in atTop, 0 < √(A / n) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ Real.sqrt_pos.2 (div_pos hA (by exact_mod_cast hn))
  have hT : Tendsto (fun n : ℕ ↦ √(A / n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hT0, hTpos⟩
  -- The factor by which the minor-arc bound is smaller than `e^{2√(An)} n^{-β/2-3/4}`.
  have hk : Tendsto (fun n : ℕ ↦ M * √A ^ β *
      (√(n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(c / √A) * √(n : ℝ)))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (c / √A)
      (div_pos hc (Real.sqrt_pos.2 hA))).comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (M * √A ^ β)
  refine isLittleO_iff.2 fun ε hε ↦ ?_
  filter_upwards [hT.eventually hev, hTpos, hT0.eventually_le_const Real.pi_pos,
    hk.eventually_le_const hε, eventually_gt_atTop 0] with n hbound hpos hπ hkε hn
  refine (norm_sub_inv_two_pi_mul_integral_le hpos.le hπ (fun θ ↦ hF _ (by simpa using hpos))
    hbound n).trans ?_
  rw [mul_rpow_mul_exp_mul_exp_eq hA hn, Real.norm_of_nonneg (by positivity), mul_comm ε]
  gcongr

end TauCeti
