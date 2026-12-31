/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.Convolution.CausalExponential
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The Laplace transform of a primitive

Let the improper Laplace integral `F(s) = ∫₀^∞ e^{-st} f(t) dt` of `f : ℝ → E` converge at a point
`s` with `Re s > 0`, and let `Φ(t) = ∫₀^t f(u) du`. Then `Φ(t) = o(e^{Re(s) t})` as `t → ∞`, the
improper Laplace integral of `Φ` converges at `s` too, and its value is `F(s) / s`. To the right of
`s` the Laplace integral of `Φ` converges absolutely.

The growth of `Φ` is the main step. With `g(T) = ∫₀^T e^{-su} f(u) du`, integration by parts gives

`e^{-sT} Φ(T) = g(T) - s ∫₀^T e^{-s(T - u)} g(u) du`.

The last integral is the convolution on `(0, ∞)` of the integrable kernel `t ↦ e^{-st}`, whose
integral is `1 / s`, with a function that tends to `F(s)`. So it tends to `F(s) / s`, and
`e^{-sT} Φ(T) → F(s) - F(s) = 0`.

The condition `Re s > 0` cannot be dropped: the Laplace integral of the indicator function of
`[0, 1]` converges at `0`, but its primitive `t ↦ min t 1` on `[0, ∞)` has no convergent integral.

## Main results

* `TauCeti.HasImproperLaplace.tendsto_cexp_neg_mul_smul_primitive`: `e^{-sT} Φ(T) → 0`.
* `TauCeti.HasImproperLaplace.isLittleO_primitive`: `Φ(t) = o(e^{Re(s) t})`.
* `TauCeti.HasImproperLaplace.primitive`: the improper transform of `Φ` at `s` is `F(s) / s`.
* `TauCeti.ImproperLaplaceConvergent.hasLaplace_primitive`: the same at every `s` with
  `Re s > max (Re s₀) 0` for a point of convergence `s₀`, with absolute convergence.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 8.1, pp. 36–37, for real `s`.
* The statements at real `s` are also proved in B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>), file `SFIT/Laplace/Operational.lean`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s s₀ : ℂ} {F : E}

/-- If the improper Laplace integral of `f` converges at `s` and `Re s > 0`, then
`e^{-sT} ∫₀^T f(u) du` tends to `0` as `T → ∞`. -/
theorem HasImproperLaplace.tendsto_cexp_neg_mul_smul_primitive (h : HasImproperLaplace f s F)
    (hs : 0 < s.re) :
    Tendsto (fun T : ℝ ↦ cexp (-s * T) • ∫ u in (0 : ℝ)..T, f u) atTop (𝓝 0) := by
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hlim := h.tendsto.sub ((tendsto_intervalIntegral_cexp_neg_mul_sub_smul
    ((h.locallyIntegrableOn.continuousOn_intervalIntegral_cexp_neg_mul_smul s).locallyIntegrableOn
      measurableSet_Ici) h.tendsto
    hs).const_smul s)
  rw [smul_inv_smul₀ hs0, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hkernel : ∫ u in (0 : ℝ)..T, cexp (-s * (T - u)) • ∫ v in (0 : ℝ)..u, cexp (-s * v) • f v =
      cexp (-s * T) • ∫ u in (0 : ℝ)..T, cexp (s * u) • ∫ v in (0 : ℝ)..u, cexp (-s * v) • f v := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : -s * (T - u) = -s * T + s * u := by ring
    simp only [smul_smul, ← Complex.exp_add, hexp]
  have hparts := (h.locallyIntegrableOn.integrableOn_uIcc_of_Ici hT).intervalIntegrable
    |>.intervalIntegral_cexp_neg_mul_smul_eq_add 0 s 0 hT
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_smul, sub_zero, add_zero, zero_sub, neg_neg]
    at hparts
  rw [hparts, hkernel, smul_add, smul_comm s]
  simp [neg_mul, Complex.exp_neg, sub_eq_add_neg]

/-- **Growth of the primitive.** If the improper Laplace integral of `f` converges at `s` and
`Re s > 0`, then `∫₀^t f(u) du = o(e^{Re(s) t})` as `t → ∞`. -/
theorem HasImproperLaplace.isLittleO_primitive (h : HasImproperLaplace f s F) (hs : 0 < s.re) :
    (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) =o[atTop] fun t ↦ Real.exp (s.re * t) := by
  refine .of_norm_left ((isLittleO_iff_tendsto fun t ht ↦ absurd ht (Real.exp_pos _).ne').2 ?_)
  refine (tendsto_zero_iff_norm_tendsto_zero.1 (h.tendsto_cexp_neg_mul_smul_primitive hs)).congr
    fun T ↦ ?_
  rw [norm_smul, Complex.norm_exp, div_eq_inv_mul, ← Real.exp_neg]
  simp

/-- **The Laplace transform of a primitive.** If the improper Laplace integral of `f` converges at
`s` to `F` and `Re s > 0`, then the improper Laplace integral of `t ↦ ∫₀^t f(u) du` converges at `s`
to `F / s`. -/
theorem HasImproperLaplace.primitive (h : HasImproperLaplace f s F) (hs : 0 < s.re) :
    HasImproperLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) s (s⁻¹ • F) := by
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (Ici 0) := by
    simpa using h.locallyIntegrableOn.continuousOn_intervalIntegral_cexp_neg_mul_smul 0
  refine ⟨hcont.locallyIntegrableOn measurableSet_Ici, ?_⟩
  have hlim := (h.tendsto.sub (h.tendsto_cexp_neg_mul_smul_primitive hs)).const_smul s⁻¹
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hparts := (h.locallyIntegrableOn.integrableOn_uIcc_of_Ici hT).intervalIntegrable
    |>.intervalIntegral_cexp_neg_mul_smul_eq_add s 0 0 hT
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_smul, sub_zero, add_zero] at hparts
  rw [hparts, add_sub_cancel_left, inv_smul_smul₀ hs0]

/-- **The Laplace transform of a primitive, with absolute convergence.** If the improper Laplace
integral of `f` converges at some `s₀`, then for `Re s > max (Re s₀) 0` the Laplace
integral of `t ↦ ∫₀^t f(u) du` converges absolutely at `s`, to `F / s`, where `F` is the value of
the improper Laplace integral of `f` at `s`. -/
theorem ImproperLaplaceConvergent.hasLaplace_primitive
    (h₀ : ImproperLaplaceConvergent f s₀) (hs : 0 < s.re) (hs₀ : s₀.re < s.re) :
    HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) s (s⁻¹ • improperLaplace f s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between (max_lt hs₀ hs)
  obtain ⟨hr₀, hrpos⟩ := max_lt_iff.mp hr
  have h := (h₀.of_re_lt (s := r) (by simpa only [Complex.ofReal_re] using hr₀)).hasImproperLaplace
  obtain ⟨C, hC⟩ := h.exists_norm_intervalIntegral_le_mul_exp
    (by simpa only [Complex.ofReal_re] using hrpos)
  obtain ⟨G, hG, hf⟩ := h.locallyIntegrableOn.exists_hasLaplace_primitive (s₀ := 0) (s := s)
    (c := 0) (σ := r) (C := C) (by simpa using hC) (by simpa using hrs)
  rw [hf.improperLaplace_eq, zero_add, sub_zero, inv_smul_smul₀ (Complex.ne_zero_of_re_pos hs)]
  simpa only [neg_zero, zero_mul, Complex.exp_zero, one_smul, sub_zero] using hG

end TauCeti
