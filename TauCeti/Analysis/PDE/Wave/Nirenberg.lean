/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.NullForm
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nirenberg's transformation of the quadratic wave equation

The substitution `v = exp (-u)` converts `Pu = Q₀(u, u)` into the free wave equation `Pv = 0`,
where `P = ∂ₜ² - Δ` and `Q₀(u, u) = (∂ₜu)² - ‖∇u‖²`. Conversely, a positive free wave gives a
solution `u = -log v` wherever it stays positive. The identities here are pointwise, requiring
only `C²` time and space sections, and apply in every finite spatial dimension.

The exponential identity keeps the residual of the nonlinear equation:
`P(exp (-u)) = exp (-u) (Q₀(u, u) - Pu)`. The logarithmic identity similarly gives
`P(-log v) - Q₀(-log v, -log v) = -Pv / v` at every point where `v ≠ 0`.
The Cauchy-problem equivalence
`TauCeti.exists_waveOp_eq_nullFormQ₀_iff_exists_pos_freeWave` includes the transformed velocity
`-exp (-f) g`, for data `(f, g)`, on any open time domain containing the initial time. This
allows nonlinear solutions to be constructed from positive free waves.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS 106 (2006),
  Exercise 6.27, p. 298 (Nirenberg's transformation). With `P = ∂ₜ² - Δ`, the transformed
  equation is `P(exp (-u)) = 0`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u v : ℝ → E → ℝ} {t : ℝ} {x : E}

/-- **Nirenberg's exponential identity.** The free-wave residual of `exp (-u)` is
`exp (-u)` times the negative of the residual of `Pu = Q₀(u, u)`. -/
theorem waveOp_exp_neg (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) :
    waveOp (fun s y ↦ Real.exp (-u s y)) t x =
      Real.exp (-u t x) * (nullFormQ₀ u u t x - waveOp u t x) := by
  have hF : ContDiff ℝ 2 (fun r : ℝ ↦ Real.exp (-r)) := contDiff_id.neg.exp
  have hF' : deriv (fun r : ℝ ↦ Real.exp (-r)) = fun r ↦ -Real.exp (-r) := by
    ext r
    simp only [deriv_comp_neg, Real.deriv_exp]
  rw [waveOp_comp hF.contDiffAt hut hux, hF', deriv.fun_neg, hF']
  ring

/-- The quadratic wave equation `Pu = Q₀(u, u)` is equivalent, pointwise, to the free wave
equation for `exp (-u)`. -/
theorem waveOp_exp_neg_eq_zero_iff (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) :
    waveOp (fun s y ↦ Real.exp (-u s y)) t x = 0 ↔ waveOp u t x = nullFormQ₀ u u t x := by
  rw [waveOp_exp_neg hut hux, mul_eq_zero, sub_eq_zero]
  simp only [Real.exp_ne_zero, false_or]
  exact eq_comm

/-- **Nirenberg's logarithmic identity.** Where `v ≠ 0`, the residual of the quadratic
wave equation for `-log v` is `-Pv / v`. The identity also holds for negative `v`, since
the real logarithm differentiates as `1 / v` on both components of the punctured line. -/
theorem waveOp_neg_log_sub_nullFormQ₀ (hvt : ContDiffAt ℝ 2 (fun s ↦ v s x) t)
    (hvx : ContDiffAt ℝ 2 (v t) x) (hv : v t x ≠ 0) :
    waveOp (fun s y ↦ -Real.log (v s y)) t x -
      nullFormQ₀ (fun s y ↦ -Real.log (v s y)) (fun s y ↦ -Real.log (v s y)) t x =
        -waveOp v t x / v t x := by
  have hlog := (Real.hasDerivAt_log hv).fun_neg
  have ht := (hlog.comp t (hvt.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hx := (hlog.comp_hasGradientAt
    (hvx.differentiableAt two_ne_zero).hasGradientAt).gradient
  simp only [Function.comp_def] at ht hx
  have hF' : deriv (fun r : ℝ ↦ -Real.log r) = fun r ↦ -r⁻¹ := by
    ext r
    simp only [deriv.fun_neg, Real.deriv_log]
  rw [waveOp_comp (Real.contDiffAt_log.mpr hv).neg hvt hvx]
  simp only [nullFormQ₀_self, timeDeriv_def]
  rw [ht, hx, hF', deriv.fun_neg, deriv_inv]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- Wherever a free wave is nonzero, its negative logarithm solves `Pu = Q₀(u, u)`.
Conversely, a negative logarithm can solve that equation only if the original wave is free. -/
theorem waveOp_neg_log_eq_nullFormQ₀_iff (hvt : ContDiffAt ℝ 2 (fun s ↦ v s x) t)
    (hvx : ContDiffAt ℝ 2 (v t) x) (hv : v t x ≠ 0) :
    waveOp (fun s y ↦ -Real.log (v s y)) t x =
      nullFormQ₀ (fun s y ↦ -Real.log (v s y)) (fun s y ↦ -Real.log (v s y)) t x ↔
        waveOp v t x = 0 := by
  rw [← sub_eq_zero, waveOp_neg_log_sub_nullFormQ₀ hvt hvx hv, div_eq_zero_iff,
    neg_eq_zero]
  simp only [hv, or_false]

/-- **The Cauchy problem under Nirenberg's transformation.** On an open time domain containing
`t₀`, the equation `Pu = Q₀(u, u)` has a `C²` solution with data `(f, g)` exactly when the free
wave equation has a positive `C²` solution with data `(exp (-f), -exp (-f) g)`.
No integrability, support, or size condition on the data is required. -/
theorem exists_waveOp_eq_nullFormQ₀_iff_exists_pos_freeWave {I : Set ℝ} (hI : IsOpen I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (f g : E → ℝ) :
    (∃ u : ℝ → E → ℝ, ContDiffOn ℝ 2 (Function.uncurry u) (I ×ˢ Set.univ) ∧
      (∀ t ∈ I, ∀ x, waveOp u t x = nullFormQ₀ u u t x) ∧
      u t₀ = f ∧ timeDeriv u t₀ = g) ↔
    (∃ v : ℝ → E → ℝ, ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ Set.univ) ∧
      (∀ t ∈ I, ∀ x, 0 < v t x) ∧ (∀ t ∈ I, ∀ x, waveOp v t x = 0) ∧
      v t₀ = (fun x ↦ Real.exp (-f x)) ∧
      timeDeriv v t₀ = (fun x ↦ -Real.exp (-f x) * g x)) := by
  have sections {w : ℝ → E → ℝ}
      (hw : ContDiffOn ℝ 2 (Function.uncurry w) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) (x : E) :
      ContDiffAt ℝ 2 (fun s ↦ w s x) t ∧ ContDiffAt ℝ 2 (w t) x := by
    have h : ContDiffAt ℝ 2 (Function.uncurry w) (t, x) :=
      hw.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
    exact ⟨h.comp t (contDiffAt_id.prodMk contDiffAt_const), h.uncurry_left⟩
  constructor
  · rintro ⟨u, hu, hP, hf, hg⟩
    refine ⟨fun t x ↦ Real.exp (-u t x), hu.neg.exp,
      fun t _ x ↦ Real.exp_pos _, fun t ht x ↦ ?_, ?_, ?_⟩
    · exact (waveOp_exp_neg_eq_zero_iff (sections hu ht x).1 (sections hu ht x).2).2 (hP t ht x)
    · simp only [hf]
    · ext x
      have hd := ((sections hu ht₀ x).1.differentiableAt two_ne_zero).hasDerivAt
      rw [timeDeriv_def, hd.fun_neg.exp.deriv, ← timeDeriv_def, hf, hg]
      ring
  · rintro ⟨v, hv, hpos, hP, hf, hg⟩
    refine ⟨fun t x ↦ -Real.log (v t x),
      (hv.log (fun z hz ↦ (hpos z.1 hz.1 z.2).ne')).neg, fun t ht x ↦ ?_, ?_, ?_⟩
    · exact (waveOp_neg_log_eq_nullFormQ₀_iff (sections hv ht x).1 (sections hv ht x).2
        (hpos t ht x).ne').2 (hP t ht x)
    · ext x
      simp only [hf, Real.log_exp, neg_neg]
    · ext x
      have hd := ((Real.hasDerivAt_log (hpos t₀ ht₀ x).ne').comp t₀
        ((sections hv ht₀ x).1.differentiableAt two_ne_zero).hasDerivAt).fun_neg.deriv
      simp only [Function.comp_def] at hd
      rw [timeDeriv_def, hd, ← timeDeriv_def, hf, hg]
      field_simp

end TauCeti
