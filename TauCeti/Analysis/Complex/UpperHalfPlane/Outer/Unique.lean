/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit

/-!
# Boundedness, uniqueness and symmetry of outer functions on the upper half-plane

For a real `h ∈ L¹(Π)` let `O_h = exp (S[h])` be the outer function with boundary log-modulus `h`
(`TauCeti.upperHalfPlaneOuter`).

## Main results

* `TauCeti.norm_upperHalfPlaneOuter_le_exp_iff`: `|O_h| ≤ e^M` on `ℂ₊` exactly when `h ≤ M`
  almost everywhere, so `sup_{ℂ₊} |O_h| = e^{ess sup h}`; and
  `TauCeti.exists_norm_upperHalfPlaneOuter_le_iff`: `O_h` is bounded on `ℂ₊` exactly when `h` is
  essentially bounded above.
* `TauCeti.exists_eqOn_mul_upperHalfPlaneOuter`: **uniqueness**, a holomorphic `F` on `ℂ₊` with
  `|F| = exp P[h]` is `c O_h` with `|c| = 1`; `TauCeti.exists_eqOn_mul_upperHalfPlaneOuter_of_log`
  is the form with a zero-free `F` and `log |F| = P[h]`.
* `TauCeti.upperHalfPlaneOuter_congr_ae`: `O_h` depends only on the almost-everywhere class of `h`,
  so two outer functions `c O_h`, `c' O_k` with the same boundary modulus `e^h = e^k` almost
  everywhere differ by the unimodular constant `c / c'`.
* `TauCeti.upperHalfPlaneOuter_ofReal_mul_I_eq_norm`: for even `h`, `O_h` is real and positive on
  the imaginary axis.

The converse half of the boundedness criterion uses the nontangential boundary modulus
`|O_h(z)| → e^{h(x)}` (`TauCeti.ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter`).
Uniqueness: `F / O_h` is holomorphic with modulus `1` on the connected open set `ℂ₊`, hence
constant by the maximum modulus principle. Symmetry: the kernel of `S[h]` at `iy` satisfies
`K(iy, -t) = -conj K(iy, t)`, so for even `h` the integral `∫ K(iy, t) h(t) dt` is purely
imaginary and `S[h](iy)` is real.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II, §4.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {h k : ℝ → ℝ}

/-! ### Boundedness -/

/-- **Bounded outer functions, sharp form.** `|O_h| ≤ e^M` on `ℂ₊` exactly when `h ≤ M` almost
everywhere; so `sup_{ℂ₊} |O_h| = e^{ess sup h}`. -/
theorem norm_upperHalfPlaneOuter_le_exp_iff (hh : Integrable h upperHalfPlanePoissonMeasure)
    (M : ℝ) :
    (∀ z ∈ upperHalfPlaneSet, ‖upperHalfPlaneOuter h z‖ ≤ Real.exp M) ↔ ∀ᵐ x, h x ≤ M := by
  refine ⟨fun hM ↦ ?_, fun hM z hz ↦ norm_upperHalfPlaneOuter_le hh hM hz⟩
  filter_upwards [ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter hh] with x hx
  have := nontangentialFilter_neBot one_pos x
  have hle : Real.exp (h x) ≤ Real.exp M := le_of_tendsto (hx 1)
    ((eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos).mono fun z hz ↦ hM z hz.1)
  exact Real.exp_le_exp.1 hle

/-- **Bounded outer functions.** `O_h` is bounded on `ℂ₊` exactly when `h` is essentially bounded
above. -/
theorem exists_norm_upperHalfPlaneOuter_le_iff (hh : Integrable h upperHalfPlanePoissonMeasure) :
    (∃ C, ∀ z ∈ upperHalfPlaneSet, ‖upperHalfPlaneOuter h z‖ ≤ C) ↔ ∃ M, ∀ᵐ x, h x ≤ M := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨M, hM⟩ ↦ ⟨_, (norm_upperHalfPlaneOuter_le_exp_iff hh M).2 hM⟩⟩
  have hI : I ∈ upperHalfPlaneSet := by simp
  have hCpos : 0 < C := (norm_pos_iff.2 (upperHalfPlaneOuter_ne_zero h I)).trans_le (hC I hI)
  refine ⟨Real.log C, (norm_upperHalfPlaneOuter_le_exp_iff hh _).1 fun z hz ↦ ?_⟩
  rw [Real.exp_log hCpos]
  exact hC z hz

/-! ### Uniqueness -/

/-- **Uniqueness of outer functions.** A holomorphic function `F` on `ℂ₊` with
`|F(z)| = exp P[h](z)` there is `c O_h` with `|c| = 1`. -/
theorem exists_eqOn_mul_upperHalfPlaneOuter (hh : Integrable h upperHalfPlanePoissonMeasure)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hnorm : ∀ z ∈ upperHalfPlaneSet,
      ‖F z‖ = Real.exp (∫ x, upperHalfPlanePoissonKernel z x * h x)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn F (fun z ↦ c * upperHalfPlaneOuter h z) upperHalfPlaneSet := by
  set g : ℂ → ℂ := fun z ↦ F z / upperHalfPlaneOuter h z
  have hg1 : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ = 1 := fun z hz ↦ by
    simp only [g, norm_div, hnorm z hz, norm_upperHalfPlaneOuter hh]
    exact div_self (Real.exp_pos _).ne'
  have hI : I ∈ upperHalfPlaneSet := by simp
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected UpperHalfPlane.isOpen_upperHalfPlaneSet
    (hF.div (differentiableOn_upperHalfPlaneOuter hh) fun z _ ↦ upperHalfPlaneOuter_ne_zero h z)
    hI fun z hz ↦ (show ‖g z‖ ≤ ‖g I‖ by rw [hg1 z hz, hg1 I hI])
  refine ⟨g I, hg1 I hI, fun z hz ↦ ?_⟩
  have hz' : g z = g I := hconst hz
  simp only [g] at hz' ⊢
  rw [← hz', div_mul_cancel₀ _ (upperHalfPlaneOuter_ne_zero h z)]

/-- **Uniqueness of outer functions, logarithmic form.** A zero-free holomorphic function `F` on
`ℂ₊` with `log |F| = P[h]` there is `c O_h` with `|c| = 1`. -/
theorem exists_eqOn_mul_upperHalfPlaneOuter_of_log
    (hh : Integrable h upperHalfPlanePoissonMeasure) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hF0 : ∀ z ∈ upperHalfPlaneSet, F z ≠ 0)
    (hlog : ∀ z ∈ upperHalfPlaneSet,
      Real.log ‖F z‖ = ∫ x, upperHalfPlanePoissonKernel z x * h x) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn F (fun z ↦ c * upperHalfPlaneOuter h z) upperHalfPlaneSet :=
  exists_eqOn_mul_upperHalfPlaneOuter hh hF fun z hz ↦ by
    rw [← hlog z hz, Real.exp_log (norm_pos_iff.2 (hF0 z hz))]

/-- The outer function `O_h` depends only on the almost-everywhere class of `h`. In particular two
outer functions `c O_h` and `c' O_k` with the same boundary modulus, `e^h = e^k` almost
everywhere, differ by the unimodular constant `c / c'`. -/
theorem upperHalfPlaneOuter_congr_ae (hhk : h =ᵐ[volume] k) :
    upperHalfPlaneOuter h = upperHalfPlaneOuter k := by
  funext z
  simp only [upperHalfPlaneOuter_def, upperHalfPlaneSchwarzIntegralFun_def]
  rw [integral_congr_ae (g := fun x ↦ subtractedResolventKernel z x * (k x : ℂ))
    (hhk.mono fun x (hx : h x = k x) ↦ by simp only [hx])]

/-! ### Even boundary data -/

/-- On the imaginary axis the kernel of the Schwarz integral satisfies
`K(iy, -t) = -conj K(iy, t)`. -/
private theorem subtractedResolventKernel_ofReal_mul_I_neg (y t : ℝ) :
    subtractedResolventKernel (y * I) (-t) = -conj (subtractedResolventKernel (y * I) t) := by
  simp only [subtractedResolventKernel_def, map_sub, map_inv₀, map_div₀, map_add, map_one,
    map_pow, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_sq]
  rw [show -(t : ℂ) - y * I = -((t : ℂ) - y * -I) by ring, inv_neg]
  ring

/-- **Outer functions of even data are positive on the imaginary axis**: for even `h`,
`O_h(iy) = |O_h(iy)|`, a positive real. -/
theorem upperHalfPlaneOuter_ofReal_mul_I_eq_norm (heven : ∀ x, h (-x) = h x) (y : ℝ) :
    upperHalfPlaneOuter h (y * I) = ‖upperHalfPlaneOuter h (y * I)‖ := by
  set J := ∫ t, subtractedResolventKernel (y * I) t * (h t : ℂ)
  have hJ : J = -conj J := by
    calc J = ∫ t, subtractedResolventKernel (y * I) (-t) * (h (-t) : ℂ) :=
          (integral_neg_eq_self (fun t ↦ subtractedResolventKernel (y * I) t * (h t : ℂ))
            volume).symm
      _ = ∫ t, -conj (subtractedResolventKernel (y * I) t * (h t : ℂ)) := by
          simp only [subtractedResolventKernel_ofReal_mul_I_neg, heven, map_mul, conj_ofReal,
            neg_mul]
      _ = -conj J := by rw [integral_neg, integral_conj]
  have hre : J.re = 0 := by
    have := congrArg re hJ
    simp only [neg_re, conj_re] at this
    linarith
  have hJ' : J = (J.im : ℂ) * I := by
    conv_lhs => rw [← re_add_im J]
    rw [hre, ofReal_zero, zero_add]
  have hS : upperHalfPlaneSchwarzIntegralFun (fun x ↦ (h x : ℂ)) (y * I) = (J.im / π : ℝ) := by
    rw [upperHalfPlaneSchwarzIntegralFun_def]
    change ((π : ℂ) * I)⁻¹ * J = _
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    calc ((π : ℂ) * I)⁻¹ * J = ((π : ℂ) * I)⁻¹ * ((J.im : ℂ) * I) := by rw [← hJ']
      _ = _ := by push_cast; field_simp
  rw [upperHalfPlaneOuter_def, hS, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

end TauCeti
