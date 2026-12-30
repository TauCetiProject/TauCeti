/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic
import TauCeti.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Airy functions on the real line

The series `₀F₁(; b; z)` has real coefficients for real `b`, so `Ai` and `Bi` commute with
complex conjugation: `Ai(conj z) = conj Ai(z)` and `Bi(conj z) = conj Bi(z)`, and so do their
derivatives. Hence `Ai`, `Bi`, `Ai′`, `Bi′` are real on the real line, and the real restrictions
`Real.airyAi x = Re Ai(x)` and `Real.airyBi x = Re Bi(x)` recover the complex values. Since
`Gi = Bi − Hi` and `Hi` is real on the real line, so is `Gi`.

On `[0, ∞)` the series of `Bi` and `Bi′` have positive terms, so `Bi > 0` and `Bi′ > 0` there,
and `Bi(x) ≥ 3^{−5/6} x / Γ(4/3)`, `Bi′(x) ≥ 3^{−7/6} x² / Γ(5/3)` give `Bi(x) → ∞` and
`Bi′(x) → ∞` as `x → ∞`.

## Main results

* `Complex.airyAi_conj`, `Complex.airyBi_conj`, `Complex.deriv_airyAi_conj`,
  `Complex.deriv_airyBi_conj` — conjugation symmetry.
* `Real.airyAi`, `Real.airyBi` — the real restrictions, with `Real.ofReal_real_airyAi`,
  `Real.ofReal_real_airyBi` — `Ai(x)` and `Bi(x)` are the casts of their real restrictions.
* `Real.hasDerivAt_airyAi`, `Real.hasDerivAt_airyBi` — the derivatives of the real restrictions,
  and `Real.ofReal_deriv_real_airyAi`, `Real.ofReal_deriv_real_airyBi` — `Ai′(x)` and
  `Bi′(x)` are real.
* `Real.ofReal_real_scorerGi` — `Gi(x)` is the cast of its real restriction; and
  `Real.hasDerivAt_deriv_scorerGi` — `Gi′` has derivative `x Gi(x) − 1/π` at `x`, the real
  form of DLMF 9.12.3. The equation `deriv^[2] Real.scorerGi x = x * Real.scorerGi x - π⁻¹`
  is `(Real.hasDerivAt_deriv_scorerGi x).deriv` after
  `rw [Function.iterate_succ_apply', Function.iterate_one]`.
* `TauCeti.hasDerivAt_deriv_re_of_airy_ode` — Airy's equation for the real restriction of an
  entire solution `w` of `w'' = z w`, and its cases `Real.hasDerivAt_deriv_airyAi`,
  `Real.hasDerivAt_deriv_airyBi`: the derivatives of `Ai′` and `Bi′` are `x Ai(x)` and `x Bi(x)`,
  so `Ai′` and `Bi′` are differentiable (`Real.differentiable_deriv_airyAi`,
  `Real.differentiable_deriv_airyBi`).
* `Real.wronskian_airyAi_airyBi` — the Wronskian `Ai Bi′ − Ai′ Bi = 1/π` on the real line.
* `TauCeti.strictMonoOn_airyBi_div_airyAi`: `Bi/Ai` is strictly increasing wherever
  `Ai` is nonzero on an interval.
* `Real.frequently_airyAi_ne_zero` — `Ai` does not vanish identically near any real point.
* `TauCeti.eq_real_airy_combination` — every real solution of `w'' = x w` is
  `π 𝒲{w, Bi}(0) Ai + π 𝒲{Ai, w}(0) Bi`.
* `TauCeti.realAiryAi_zero`, `TauCeti.deriv_realAiryAi_zero`, `TauCeti.realAiryAi_zero_pos`,
  `TauCeti.deriv_realAiryAi_zero_neg` — `Ai(0) = 3^{−2/3}/Γ(2/3) > 0` and
  `Ai′(0) = −3^{−1/3}/Γ(1/3) < 0` for the real restriction.
* `TauCeti.realAiryBi_zero`, `TauCeti.deriv_realAiryBi_zero` — `Bi(0) = √3 Ai(0)` and
  `Bi′(0) = −√3 Ai′(0)` for the real restrictions.
* `Real.airyBi_pos`, `Real.deriv_airyBi_pos` — `Bi > 0` and `Bi′ > 0` on `[0, ∞)`.
* `Real.tendsto_airyBi_atTop`, `Real.tendsto_deriv_airyBi_atTop` — `Bi(x) → ∞` and `Bi′(x) → ∞`
  as `x → ∞`.

## References

* NIST Digital Library of Mathematical Functions, §§9.2, 9.4, <https://dlmf.nist.gov/9.2>,
  <https://dlmf.nist.gov/9.4>.

The conjugation symmetry is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Basic/Properties.lean`, and Airy's
equation and the Wronskian on the real line from its file `DLMF/Airy/Basic/ModulusPhase.lean`
(`Real.hasDerivAt_airyAiDeriv`, `Real.hasDerivAt_airyBiDeriv`, `wronskian_airyReal`). The proof
that `Bi/Ai` increases, by the quotient rule and the Wronskian, follows
`exists_negative_airyAi_eq_airyBi` in its file
`DLMF/AsymptoticApproximations/ODE/AiryEnvelopeData.lean`. The positivity of `Bi`
and `Bi′` and the limits of `Bi` and `Bi′` are proved here from the series, rather than through the
zero locations (`DLMF/Airy/Zeros/RealAndAi.lean`, `DLMF/Airy/RealOrderProperties.lean`) and
convexity (`DLMF/Airy/Products.lean`) used in lean-DLMF.
-/

public section

noncomputable section

open Complex Filter
open scoped ComplexConjugate Real Topology

namespace TauCeti

/-! ### Conjugation symmetry -/

/-- For real `b`, `z ↦ ₀F₁(; b; z³/9)` commutes with conjugation. -/
private theorem airy_hypergeometric_conj (b : ℝ) (z : ℂ) :
    regularizedHGFun 0 {(b : ℂ)} (conj z ^ 3 / 9) =
      conj (regularizedHGFun 0 {(b : ℂ)} (z ^ 3 / 9)) := by
  rw [← regularizedHGFun_zero_ofReal_singleton_conj, map_div₀, map_pow, map_ofNat]

/-- `Ai(conj z) = conj Ai(z)`. -/
theorem _root_.Complex.airyAi_conj (z : ℂ) : airyAi (conj z) = conj (airyAi z) := by
  have h1 := airy_hypergeometric_conj (2 / 3) z
  have h2 := airy_hypergeometric_conj (4 / 3) z
  push_cast at h1 h2
  simp [airyAi_def, ← ofNat_cpow_conj, h1, h2, map_div₀, map_ofNat]

/-- `Bi(conj z) = conj Bi(z)`. -/
theorem _root_.Complex.airyBi_conj (z : ℂ) : airyBi (conj z) = conj (airyBi z) := by
  have h1 := airy_hypergeometric_conj (2 / 3) z
  have h2 := airy_hypergeometric_conj (4 / 3) z
  push_cast at h1 h2
  simp [airyBi_def, ← ofNat_cpow_conj, h1, h2, map_div₀, map_ofNat]

/-- `Ai′(conj z) = conj Ai′(z)`. -/
theorem _root_.Complex.deriv_airyAi_conj (z : ℂ) :
    deriv airyAi (conj z) = conj (deriv airyAi z) :=
  deriv_conj_of_forall_conj airyAi_conj z

/-- `Bi′(conj z) = conj Bi′(z)`. -/
theorem _root_.Complex.deriv_airyBi_conj (z : ℂ) :
    deriv airyBi (conj z) = conj (deriv airyBi z) :=
  deriv_conj_of_forall_conj airyBi_conj z

/-! ### The real restrictions -/

/-- The real restriction of `Ai`. -/
def _root_.Real.airyAi (x : ℝ) : ℝ := (TauCeti.airyAi x).re

/-- The defining expression of the real restriction of `Ai`. -/
theorem _root_.Real.airyAi_def (x : ℝ) : Real.airyAi x = (TauCeti.airyAi x).re := (rfl)

/-- The real restriction of `Bi`. -/
def _root_.Real.airyBi (x : ℝ) : ℝ := (TauCeti.airyBi x).re

/-- The defining expression of the real restriction of `Bi`. -/
theorem _root_.Real.airyBi_def (x : ℝ) : Real.airyBi x = (TauCeti.airyBi x).re := (rfl)

/-- On the real line `Ai` is real: `Ai(x)` is the cast of `Real.airyAi x`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_real_airyAi (x : ℝ) : ((Real.airyAi x : ℝ) : ℂ) = airyAi x :=
  ofReal_re_apply_of_forall_conj airyAi_conj x

/-- On the real line `Bi` is real: `Bi(x)` is the cast of `Real.airyBi x`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_real_airyBi (x : ℝ) : ((Real.airyBi x : ℝ) : ℂ) = airyBi x :=
  ofReal_re_apply_of_forall_conj airyBi_conj x

/-- On the real line `Gi` is real: `Gi(x)` is the cast of `Real.scorerGi x`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_real_scorerGi (x : ℝ) : ((Real.scorerGi x : ℝ) : ℂ) = scorerGi x := by
  rw [Real.scorerGi_def, Complex.scorerGi_def, Real.scorerHi_ofReal, ← Real.ofReal_real_airyBi,
    ← ofReal_sub, ofReal_re]

/-- The derivative of the real restriction of `Ai` is `Re Ai′(x)`. -/
theorem _root_.Real.hasDerivAt_airyAi (x : ℝ) :
    HasDerivAt Real.airyAi (deriv TauCeti.airyAi x).re x :=
  (TauCeti.differentiable_airyAi (x : ℂ)).hasDerivAt.real_of_complex

/-- The derivative of the real restriction of `Bi` is `Re Bi′(x)`. -/
theorem _root_.Real.hasDerivAt_airyBi (x : ℝ) :
    HasDerivAt Real.airyBi (deriv TauCeti.airyBi x).re x :=
  (TauCeti.differentiable_airyBi (x : ℂ)).hasDerivAt.real_of_complex

/-- The real restriction of `Ai` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_airyAi : Differentiable ℝ Real.airyAi := fun x =>
  (Real.hasDerivAt_airyAi x).differentiableAt

/-- The real restriction of `Bi` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_airyBi : Differentiable ℝ Real.airyBi := fun x =>
  (Real.hasDerivAt_airyBi x).differentiableAt

/-- On the real line `Ai′` is real: `Ai′(x)` is the cast of the derivative of `Real.airyAi`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_deriv_real_airyAi (x : ℝ) :
    ((deriv Real.airyAi x : ℝ) : ℂ) = deriv airyAi x := by
  rw [(Real.hasDerivAt_airyAi x).deriv]
  exact ofReal_re_apply_of_forall_conj deriv_airyAi_conj x

/-- On the real line `Bi′` is real: `Bi′(x)` is the cast of the derivative of `Real.airyBi`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_deriv_real_airyBi (x : ℝ) :
    ((deriv Real.airyBi x : ℝ) : ℂ) = deriv airyBi x := by
  rw [(Real.hasDerivAt_airyBi x).deriv]
  exact ofReal_re_apply_of_forall_conj deriv_airyBi_conj x

/-- **The inhomogeneous Airy equation for `Gi` on the real line**, as a derivative witness:
the derivative of the real restriction `Real.scorerGi` has derivative `x Gi(x) − 1/π` at `x`
(DLMF 9.12.3). -/
theorem _root_.Real.hasDerivAt_deriv_scorerGi (x : ℝ) :
    HasDerivAt (deriv Real.scorerGi) (x * Real.scorerGi x - π⁻¹) x := by
  have hGi : Real.scorerGi = fun y : ℝ => (scorerGi y).re := funext Real.scorerGi_def
  have h : HasDerivAt (iteratedDeriv 1 Real.scorerGi) (iteratedDeriv 2 Real.scorerGi x) x := by
    rw [hGi]
    exact (differentiable_scorerGi.contDiff (n := 2)).real_of_complex.hasDerivAt_iteratedDeriv
      (by norm_num) x
  rw [iteratedDeriv_one] at h
  refine h.congr_deriv ?_
  simpa only [hGi, differentiable_scorerGi.iteratedDeriv_re_comp_ofReal, iteratedDeriv_eq_iterate,
    sub_re, re_ofReal_mul, ← ofReal_inv, ofReal_re] using congrArg re (Complex.scorerGi_ode x)

/-! ### Airy's equation, the Wronskian and the values at the origin on the real line -/

/-- Airy's equation on the real line for an entire solution `w` of `w'' = z w`: the derivative of
the real restriction `x ↦ Re w(x)` has derivative `x Re w(x)` at `x`. -/
theorem hasDerivAt_deriv_re_of_airy_ode {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hw' : ∀ z, deriv^[2] w z = z * w z) (x : ℝ) :
    HasDerivAt (deriv fun t : ℝ => (w t).re) (x * (w x).re) x := by
  have h := (hasDerivAt_deriv_of_airy_ode hw hw' x).real_of_complex
  rw [re_ofReal_mul] at h
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (hw t).hasDerivAt.real_of_complex.deriv)

/-- Airy's equation on the real line: `Ai′` has derivative `x Ai(x)` at `x`. -/
theorem _root_.Real.hasDerivAt_deriv_airyAi (x : ℝ) :
    HasDerivAt (deriv Real.airyAi) (x * Real.airyAi x) x := by
  simpa only [← Real.airyAi_def] using
    hasDerivAt_deriv_re_of_airy_ode TauCeti.differentiable_airyAi airyAi_ode x

/-- Airy's equation on the real line: `Bi′` has derivative `x Bi(x)` at `x`. -/
theorem _root_.Real.hasDerivAt_deriv_airyBi (x : ℝ) :
    HasDerivAt (deriv Real.airyBi) (x * Real.airyBi x) x := by
  simpa only [← Real.airyBi_def] using
    hasDerivAt_deriv_re_of_airy_ode TauCeti.differentiable_airyBi airyBi_ode x

/-- The derivative of the real restriction of `Ai` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_deriv_airyAi : Differentiable ℝ (deriv Real.airyAi) :=
  fun x => (Real.hasDerivAt_deriv_airyAi x).differentiableAt

/-- The derivative of the real restriction of `Bi` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_deriv_airyBi : Differentiable ℝ (deriv Real.airyBi) :=
  fun x => (Real.hasDerivAt_deriv_airyBi x).differentiableAt

/-- **The Wronskian** on the real line: `Ai(x) Bi′(x) − Ai′(x) Bi(x) = 1/π` (DLMF 9.2.7). -/
theorem _root_.Real.wronskian_airyAi_airyBi (x : ℝ) :
    Real.airyAi x * deriv Real.airyBi x - deriv Real.airyAi x * Real.airyBi x = π⁻¹ := by
  have h := TauCeti.wronskian_airyAi_airyBi x
  rw [← Real.ofReal_real_airyAi, ← Real.ofReal_real_airyBi, ← Real.ofReal_deriv_real_airyAi,
    ← Real.ofReal_deriv_real_airyBi] at h
  exact_mod_cast h

/-- The quotient `Bi/Ai` is strictly increasing on any interval avoiding zeros of `Ai`. -/
theorem strictMonoOn_airyBi_div_airyAi {s : Set ℝ} (hs : Convex ℝ s)
    (ha : ∀ x ∈ s, Real.airyAi x ≠ 0) :
    StrictMonoOn (fun x => Real.airyBi x / Real.airyAi x) s := by
  refine strictMonoOn_of_hasDerivWithinAt_pos hs
    (Real.differentiable_airyBi.continuous.continuousOn.div
      Real.differentiable_airyAi.continuous.continuousOn ha)
    (fun x hx => ((Real.differentiable_airyBi x).hasDerivAt.div
      (Real.differentiable_airyAi x).hasDerivAt (ha x (interior_subset hx))).hasDerivWithinAt) ?_
  intro x hx
  have := ha x (interior_subset hx)
  rw [mul_comm (deriv Real.airyBi x), mul_comm (Real.airyBi x), Real.wronskian_airyAi_airyBi]
  positivity

/-- `Ai` does not vanish identically near any real point: there `Ai` and `Ai′` would both be `0`,
against the Wronskian `Ai Bi′ − Ai′ Bi = 1/π`. -/
theorem _root_.Real.frequently_airyAi_ne_zero (x : ℝ) : ∃ᶠ y in 𝓝 x, Real.airyAi y ≠ 0 := by
  intro h
  have hev : Real.airyAi =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ => not_not.1
  have hW := Real.wronskian_airyAi_airyBi x
  rw [hev.deriv_eq, hev.eq_of_nhds, deriv_const, zero_mul, zero_mul, sub_zero] at hW
  exact (inv_pos.2 Real.pi_pos).ne hW

/-- Every real solution of Airy's equation `w'' = x w` is
`π (w(0) Bi′(0) − w′(0) Bi(0)) Ai + π (w′(0) Ai(0) − w(0) Ai′(0)) Bi`. -/
theorem eq_real_airy_combination {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hw' : ∀ x, HasDerivAt (deriv w) (x * w x) x) :
    w = fun x => π * (w 0 * deriv Real.airyBi 0 - deriv w 0 * Real.airyBi 0) * Real.airyAi x +
      π * (deriv w 0 * Real.airyAi 0 - w 0 * deriv Real.airyAi 0) * Real.airyBi x := by
  funext x
  have hwr {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : ∀ x, HasDerivAt (deriv φ) (x * φ x) x) :=
    wronskian_eq_of_hasDerivAt (q := fun t => t) isOpen_univ isPreconnected_univ
      (fun t _ => (hφ t).hasDerivAt) (fun t _ => hφ' t) (fun t _ => (hw t).hasDerivAt)
      (fun t _ => hw' t) (Set.mem_univ x) (Set.mem_univ 0)
  have hA := hwr Real.differentiable_airyAi Real.hasDerivAt_deriv_airyAi
  have hB := hwr Real.differentiable_airyBi Real.hasDerivAt_deriv_airyBi
  have hπ : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  linear_combination (π * Real.airyAi x) * hB - (π * Real.airyBi x) * hA -
    (π * w x) * Real.wronskian_airyAi_airyBi x - w x * hπ

/-- `Ai(0) = 3^{−2/3}/Γ(2/3)` for the real restriction of `Ai` (DLMF 9.2.3). -/
@[simp]
theorem realAiryAi_zero : Real.airyAi 0 = 3 ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) := by
  apply ofReal_injective
  rw [Real.ofReal_real_airyAi, ofReal_zero, TauCeti.airyAi_zero, ofReal_div,
    ofReal_cpow (by norm_num), ← Gamma_ofReal]
  norm_num

/-- `Ai′(0) = −3^{−1/3}/Γ(1/3)` for the real restriction of `Ai` (DLMF 9.2.4). -/
@[simp]
theorem deriv_realAiryAi_zero :
    deriv Real.airyAi 0 = -(3 ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3)) := by
  apply ofReal_injective
  rw [Real.ofReal_deriv_real_airyAi, ofReal_zero, TauCeti.deriv_airyAi_zero, ofReal_neg, ofReal_div,
    ofReal_cpow (by norm_num), ← Gamma_ofReal]
  push_cast
  ring

/-- `Ai(0) > 0` for the real restriction of `Ai`. -/
theorem realAiryAi_zero_pos : 0 < Real.airyAi 0 := by
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
  rw [realAiryAi_zero]
  positivity

/-- `Ai′(0) < 0` for the real restriction of `Ai`. -/
theorem deriv_realAiryAi_zero_neg : deriv Real.airyAi 0 < 0 := by
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  rw [deriv_realAiryAi_zero, neg_lt_zero]
  positivity

/-- `Bi(0) = √3 Ai(0)` for the real restrictions of the Airy functions. -/
@[simp]
theorem realAiryBi_zero : Real.airyBi 0 = √3 * Real.airyAi 0 := by
  apply ofReal_injective
  rw [ofReal_mul, Real.ofReal_real_airyBi, Real.ofReal_real_airyAi, ofReal_zero,
    ofReal_sqrt_eq_cpow zero_le_three, ofReal_ofNat, airyBi_zero_eq_cpow_mul_airyAi_zero]

/-- `Bi′(0) = −√3 Ai′(0)` for the real restrictions of the Airy functions. -/
@[simp]
theorem deriv_realAiryBi_zero : deriv Real.airyBi 0 = -√3 * deriv Real.airyAi 0 := by
  apply ofReal_injective
  rw [ofReal_mul, ofReal_neg, Real.ofReal_deriv_real_airyBi, Real.ofReal_deriv_real_airyAi,
    ofReal_zero, ofReal_sqrt_eq_cpow zero_le_three, ofReal_ofNat,
    deriv_airyBi_zero_eq_neg_cpow_mul_deriv_airyAi_zero]

/-! ### Positivity and growth of `Bi` -/

/-- `Re (3 ^ s * w) = 3 ^ s * Re w` for real `s`. -/
private theorem re_three_cpow_mul (s : ℝ) (w : ℂ) :
    ((3 : ℂ) ^ (s : ℂ) * w).re = (3 : ℝ) ^ s * w.re := by
  rw [← ofReal_ofNat 3, ← ofReal_cpow (by norm_num), re_ofReal_mul]

/-- `Real.airyBi` through the real parts of the `₀F₁` series. -/
private theorem real_airyBi_eq (x : ℝ) :
    Real.airyBi x = (3 : ℝ) ^ (-1 / 6 : ℝ) * (regularizedHGFun 0 {((2 / 3 : ℝ) : ℂ)}
      ((x ^ 3 / 9 : ℝ) : ℂ)).re + (3 : ℝ) ^ (-5 / 6 : ℝ) * x *
      (regularizedHGFun 0 {((4 / 3 : ℝ) : ℂ)} ((x ^ 3 / 9 : ℝ) : ℂ)).re := by
  have h := re_three_cpow_mul (-1 / 6)
  have h' := re_three_cpow_mul (-5 / 6)
  push_cast at h h' ⊢
  rw [Real.airyBi, airyBi_def, add_re, h, mul_assoc, h', re_ofReal_mul, mul_assoc]

/-- The derivative of `Real.airyBi` through the real parts of the `₀F₁` series. -/
private theorem deriv_real_airyBi_eq (x : ℝ) :
    deriv Real.airyBi x = (3 : ℝ) ^ (1 / 6 : ℝ) * (regularizedHGFun 0 {((1 / 3 : ℝ) : ℂ)}
      ((x ^ 3 / 9 : ℝ) : ℂ)).re + (3 : ℝ) ^ (-1 / 6 : ℝ) * (x ^ 2 / 3) *
      (regularizedHGFun 0 {((5 / 3 : ℝ) : ℂ)} ((x ^ 3 / 9 : ℝ) : ℂ)).re := by
  have h := re_three_cpow_mul (1 / 6)
  have h' := re_three_cpow_mul (-1 / 6)
  push_cast at h h' ⊢
  have hx : (x : ℂ) ^ 2 / 3 = ((x ^ 2 / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [(Real.hasDerivAt_airyBi x).deriv, deriv_airyBi, add_re, h, mul_assoc, h', hx,
    re_ofReal_mul, mul_assoc]

/-- `Bi(x) > 0` for `x ≥ 0`. -/
theorem _root_.Real.airyBi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.airyBi x := by
  rw [real_airyBi_eq]
  have h1 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 2 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  have h2 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 4 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  positivity

/-- `Bi′(x) > 0` for `x ≥ 0`. -/
theorem _root_.Real.deriv_airyBi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < deriv Real.airyBi x := by
  rw [deriv_real_airyBi_eq]
  have h1 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 1 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  have h2 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 5 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  positivity

/-- `Bi(x) → ∞` as `x → ∞`. -/
theorem _root_.Real.tendsto_airyBi_atTop : Tendsto Real.airyBi atTop atTop := by
  -- For `x ≥ 0`, dropping the first series and bounding `₀F₁(; 4/3; x³/9) ≥ 1/Γ(4/3)` gives
  -- the linear lower bound `Bi(x) ≥ 3^{−5/6} Γ(4/3)⁻¹ x`.
  have hc : 0 < (3 : ℝ) ^ (-5 / 6 : ℝ) * (Real.Gamma (4 / 3))⁻¹ := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    positivity
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun x hx => ?_)
    (tendsto_id.const_mul_atTop hc)
  have h1 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 2 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  have h2 := inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re (b := 4 / 3)
    (y := x ^ 3 / 9) (by norm_num) (by positivity)
  rw [real_airyBi_eq, id]
  have : 0 ≤ (3 : ℝ) ^ (-5 / 6 : ℝ) * x := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 this, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3)
    (-1 / 6 : ℝ)]

/-- `Bi′(x) → ∞` as `x → ∞`. -/
theorem _root_.Real.tendsto_deriv_airyBi_atTop : Tendsto (deriv Real.airyBi) atTop atTop := by
  -- For `x ≥ 0`, dropping the first series and bounding `₀F₁(; 5/3; x³/9) ≥ 1/Γ(5/3)` gives
  -- the quadratic lower bound `Bi′(x) ≥ 3^{−1/6} Γ(5/3)⁻¹ x²/3`.
  have hc : 0 < (3 : ℝ) ^ (-1 / 6 : ℝ) * (Real.Gamma (5 / 3))⁻¹ / 3 := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 3)
    positivity
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun x hx => ?_)
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc)
  have h1 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 1 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  have h2 := inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re (b := 5 / 3)
    (y := x ^ 3 / 9) (by norm_num) (by positivity)
  rw [deriv_real_airyBi_eq]
  have : 0 ≤ (3 : ℝ) ^ (-1 / 6 : ℝ) * (x ^ 2 / 3) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 this, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3)
    (1 / 6 : ℝ)]

end TauCeti
