/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Uniqueness of the Laplace transform

Lerch's theorem: a function on `(0, ∞)` is determined, up to a null set, by the values of its
Laplace transform at the points `σ + n b`, `n = 0, 1, 2, …`, of one arithmetic progression with
real step `b > 0`. Only absolute convergence of the Laplace integrals at these points is assumed,
which follows from absolute convergence at `σ`. The conclusion holds almost everywhere only, since
the transform does not see null sets, and everywhere on `(0, ∞)` for functions continuous there.

The theorem is stated for functions with values in a complex Banach space and for the transform
`TauCeti.HasLaplace f s z μ` with respect to any measure `μ` on `ℝ` carried by `[0, ∞)`; the
default measure is Lebesgue measure on `(0, ∞)`.

The substitution `x = e^{-bt}` turns the values of the transform into the moments of a function on
`(0, 1]`, which determine it by `TauCeti.ae_eq_zero_of_forall_moment_eq_zero`.

## Main results

* `TauCeti.ae_eq_zero_of_forall_integral_exp_smul_eq_zero`: an integrable function `h` with
  `∫ e^{-nbt} h(t) dμ(t) = 0` for every `n : ℕ` vanishes almost everywhere.
* `TauCeti.ae_eq_of_forall_hasLaplace_add_natCast_mul`: **Lerch's theorem** for
  `TauCeti.HasLaplace`.
* `TauCeti.ae_eq_of_integral_exp_mul_eq`: Lerch's theorem for complex-valued functions, in terms of
  the integrals `∫₀^∞ e^{-(σ+nb)t} f(t) dt`.
* `TauCeti.ae_eq_of_eventually_hasLaplace`, `TauCeti.eqOn_Ioi_of_eventually_hasLaplace`: functions
  whose transforms agree at all large real points are equal almost everywhere for `μ`.
  With Lebesgue measure on `(0, ∞)`, continuity there gives equality everywhere on that interval.

## References

* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser, 2011, Proposition 1.7.2 and Theorem 1.7.3, p. 40.
* A. M. Cohen, *Numerical Methods for Laplace Transform Inversion*, Springer, 2007, Theorem 2.1,
  p. 23.
* NIST *Digital Library of Mathematical Functions*, §1.14(iii), <https://dlmf.nist.gov/1.14.iii>.

The substitution `x = e^{-bt}` and the reduction to scalar functions by functionals are adapted
from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>),
`SFIT/Laplace/Uniqueness.lean` (`ae_eq_of_laplace_eq_arithmetic`), which treats conditionally
convergent Laplace integrals.
-/

public section

open MeasureTheory Set Filter Complex
open scoped Topology

namespace TauCeti

/-- The real-valued case of `ae_eq_zero_of_forall_integral_exp_smul_eq_zero`. -/
private theorem ae_eq_zero_of_forall_integral_exp_mul_eq_zero {μ : Measure ℝ}
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hh : Integrable h μ)
    (hz : ∀ n : ℕ, ∫ t, Real.exp (-(n * b * t)) * h t ∂μ = 0) : h =ᵐ[μ] 0 := by
  have he : MeasurableEmbedding fun t : ℝ ↦ Real.exp (-(b * t)) :=
    Continuous.measurableEmbedding (by fun_prop) fun x y hxy ↦
      mul_left_cancel₀ hb.ne' (neg_injective (Real.exp_injective hxy))
  have hinv (t : ℝ) : -Real.log (Real.exp (-(b * t))) / b = t := by
    rw [Real.log_exp, neg_neg, mul_div_cancel_left₀ _ hb.ne']
  have key := ae_eq_zero_of_forall_moment_eq_zero (ν := μ.map fun t ↦ Real.exp (-(b * t)))
    (fun x ↦ h (-Real.log x / b)) ⟨1, one_pos, ?_⟩ fun n ↦ ?_
  · filter_upwards [he.ae_map_iff.mp key] with t ht
    rwa [hinv] at ht
  · rw [he.integrable_map_iff]
    refine (hh.bdd_mul (f := fun t ↦ Real.exp (1 * |Real.exp (-(b * t))|)) (c := Real.exp 1)
      (by fun_prop) ?_).congr (.of_forall fun t ↦ ?_)
    · filter_upwards [hμ] with t ht
      simpa [Real.norm_eq_abs, Real.abs_exp] using mul_nonneg hb.le ht
    · simp only [Function.comp_apply, hinv]
  · rw [he.integral_map, ← hz n]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hinv, ← Real.exp_natCast_mul]
    ring_nf

/-- **Vanishing exponential moments.** Let `μ` be a measure on `ℝ` carried by `[0, ∞)`, let `h` be
`μ`-integrable with values in a real Banach space, and let `b > 0`. If
`∫ e^{-nbt} h(t) dμ(t) = 0` for every `n : ℕ`, then `h = 0` almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_exp_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure ℝ} (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {h : ℝ → E} {b : ℝ}
    (hb : 0 < b) (hh : Integrable h μ)
    (hz : ∀ n : ℕ, ∫ t, Real.exp (-(n * b * t)) • h t ∂μ = 0) : h =ᵐ[μ] 0 := by
  obtain ⟨s, hs, hsh⟩ := hh.aestronglyMeasurable.isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ hs (fun ℓ ↦ ?_) hsh
  refine ae_eq_zero_of_forall_integral_exp_mul_eq_zero hμ hb (ℓ.integrable_comp hh) fun n ↦ ?_
  have hi : Integrable (fun t ↦ Real.exp (-(n * b * t)) • h t) μ := by
    refine hh.bdd_smul (C := 1) (φ := fun t ↦ Real.exp (-(n * b * t))) (by fun_prop) ?_
    filter_upwards [hμ] with t ht
    simpa [Real.norm_eq_abs, Real.abs_exp] using
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hb.le) ht
  simpa only [map_smul, smul_eq_mul, hz n, map_zero] using ℓ.integral_comp_comm hi

/-- **Lerch's uniqueness theorem.** Let `μ` be a measure on `ℝ` carried by `[0, ∞)`, let `f` and
`g` take values in a complex Banach space, and let `s` be complex and `b > 0` real. If `f` and `g`
have the same Laplace transform with respect to `μ` at each of the points `s + n b`, `n : ℕ`, then
`f = g` almost everywhere. -/
theorem ae_eq_of_forall_hasLaplace_add_natCast_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure ℝ} (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    {f g : ℝ → E} {s : ℂ} {b : ℝ} (hb : 0 < b) {z : ℕ → E}
    (hf : ∀ n : ℕ, HasLaplace f (s + n * b) (z n) μ)
    (hg : ∀ n : ℕ, HasLaplace g (s + n * b) (z n) μ) : f =ᵐ[μ] g := by
  have hd (n : ℕ) : HasLaplace (f - g) (s + n * b) 0 μ := by
    simpa only [sub_self] using (hf n).sub (hg n)
  have h0 := ae_eq_zero_of_forall_integral_exp_smul_eq_zero (h := fun t ↦ cexp (-s * t) • (f - g) t)
    hμ hb (by simpa using (hd 0).integrable) fun n ↦ ?_
  · filter_upwards [h0] with t ht
    exact sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left (exp_ne_zero _))
  · rw [← (hd n).integral_eq]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [← Complex.coe_smul, smul_smul, ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **Lerch's uniqueness theorem**, for complex-valued functions on `(0, ∞)`: if `e^{-σt} f(t)` and
`e^{-σt} g(t)` are integrable on `(0, ∞)` and the Laplace integrals of `f` and `g` agree at every
point `σ + n b` (`n : ℕ`) of a progression with `b > 0`, then `f = g` almost everywhere on
`(0, ∞)`. -/
theorem ae_eq_of_integral_exp_mul_eq {f g : ℝ → ℂ} {σ b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn (fun t ↦ Real.exp (-σ * t) • f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-σ * t) • g t) (Ioi 0))
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), cexp (-((σ + n * b : ℝ) * t)) * f t =
      ∫ t in Ioi (0 : ℝ), cexp (-((σ + n * b : ℝ) * t)) * g t) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have key {u : ℝ → ℂ} (hu : IntegrableOn (fun t ↦ Real.exp (-σ * t) • u t) (Ioi 0)) (n : ℕ) :
      HasLaplace u (σ + n * b) (∫ t in Ioi (0 : ℝ), cexp (-((σ + n * b : ℝ) * t)) * u t) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ cexp (-(σ : ℂ) * t) • u t) (Ioi 0) := by
      simpa only [← Complex.coe_smul, ofReal_exp, ofReal_mul, ofReal_neg] using hu
    refine .intro (h0.hasLaplace.integrableOn_of_re_le ?_) ?_
    · simp only [add_re, ofReal_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [smul_eq_mul, neg_mul, ofReal_add, ofReal_mul, ofReal_natCast]
  refine ae_eq_of_forall_hasLaplace_add_natCast_mul
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ ht.le) hb (key hf) fun n ↦ ?_
  rw [h n]
  exact key hg n

/-- For a measure `μ` carried by `[0, ∞)`, functions whose Laplace transforms agree at all
large real points, in particular on a right half-plane, are equal `μ`-almost everywhere. -/
theorem ae_eq_of_eventually_hasLaplace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {μ : Measure ℝ} (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {f g : ℝ → E} {F : ℝ → E}
    (hf : ∀ᶠ s : ℝ in atTop, HasLaplace f s (F s) μ)
    (hg : ∀ᶠ s : ℝ in atTop, HasLaplace g s (F s) μ) : f =ᵐ[μ] g := by
  obtain ⟨σ, hσ⟩ := eventually_atTop.mp (hf.and hg)
  have key (n : ℕ) := hσ (σ + n * (1 : ℝ)) (le_add_of_nonneg_right (by positivity))
  exact ae_eq_of_forall_hasLaplace_add_natCast_mul (s := σ) hμ one_pos
    (fun n ↦ by simpa using (key n).1) fun n ↦ by simpa using (key n).2

/-- Functions continuous on `(0, ∞)` whose Laplace transforms agree at all large real points are
equal on `(0, ∞)`. -/
theorem eqOn_Ioi_of_eventually_hasLaplace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℝ → E} {F : ℝ → E} (hfc : ContinuousOn f (Ioi 0))
    (hgc : ContinuousOn g (Ioi 0)) (hf : ∀ᶠ s : ℝ in atTop, HasLaplace f s (F s))
    (hg : ∀ᶠ s : ℝ in atTop, HasLaplace g s (F s)) : EqOn f g (Ioi 0) :=
  Measure.eqOn_open_of_ae_eq
    (ae_eq_of_eventually_hasLaplace ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ ht.le)
      hf hg) isOpen_Ioi hfc hgc

end TauCeti
