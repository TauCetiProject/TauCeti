/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The generalized exponential integral for large argument

For fixed `p`, `E_p(z) ∼ (e^{−z}/z) ∑ (−1)^k (p)_k z^{−k}` as `z → ∞` in `|ph z| ≤ 3π/2 − δ`
(DLMF 8.20.2). In the sectors `π/2 + δ ≤ ±ph z ≤ 7π/2 − δ` the same expansion holds after the term
`±2πi e^{∓pπi} Γ(p)⁻¹ z^{p−1}` is subtracted (DLMF 8.20.3). That term is the monodromy of `E_p`,
and it is `0` for `p ∈ ℤ_{≤0}`. For every other `p`, as `z → ∞` in a closed subsector that avoids
the imaginary axis, it is exponentially large against `e^{−z}/z` if `Re z > 0` there, and
exponentially small if `Re z < 0`. The sectors of 8.20.2 and 8.20.3 overlap in
`π/2 + δ ≤ ±ph z ≤ 3π/2 − δ`, where `Re z < 0`, so the two expansions are consistent.

Both sectors are wider than the principal sheet, so the expansions are stated for the continuation
`TauCeti.expIntegralELog` in the logarithmic coordinate `w` of `z = e^w`, as `Re w → ∞`. The
function that is expanded is `z e^z E_p(z)`, and the coefficient `(p)_k` is
`(ascPochhammer ℂ k).eval p`.

## Main results

* `TauCeti.exp_mul_expIntegralELog_eq_sum_add`, `TauCeti.mul_exp_mul_expIntegralE_eq_sum_add`:
  DLMF 8.20.1, the exact remainder after `n` terms, on the logarithmic plane and on `slitPlane`;
* `TauCeti.hasAsymptoticExpansion_expIntegralELog`: DLMF 8.20.2 (equivalently 2.11.6) in
  `|ph z| ≤ 3π/2 − δ`;
* `TauCeti.hasAsymptoticExpansion_expIntegralELog_sub`,
  `TauCeti.hasAsymptoticExpansion_expIntegralELog_add`: DLMF 8.20.3 for the upper signs
  (equivalently 2.11.7) and for the lower signs;
* `TauCeti.hasAsymptoticExpansion_expIntegralE`: the expansion of the principal function `E_p(z)`
  as `z → ∞` in the slit plane, up to the cut.

## References

* NIST *Digital Library of Mathematical Functions*, §8.20(i), <https://dlmf.nist.gov/8.20.i>, and
  §2.11(ii), <https://dlmf.nist.gov/2.11.ii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 4, Ex. 2.2, p. 112.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland and W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, (14.1.13), p. 277.
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset Polynomial
open scoped Real

namespace TauCeti

/-! ### The exact remainder -/

/-- `z e^z E_p(z) = z^{1−a} e^z Γ(a, z)` with `a = 1 − p`, in the logarithmic coordinate. -/
private theorem exp_mul_expIntegralELog_eq (p w : ℂ) :
    cexp (w + cexp w) * expIntegralELog p w =
      cexp ((1 - (1 - p)) * w + cexp w) * upperIncompleteGammaLog (1 - p) w := by
  rw [expIntegralELog_def, ← mul_assoc, ← Complex.exp_add]
  ring_nf

/-- The coefficient of the expansion of `Γ(1 − p, z)` in terms of the rising factorial. -/
private theorem descPochhammer_eval_one_sub_sub_one (p : ℂ) (k : ℕ) :
    (descPochhammer ℂ k).eval (1 - p - 1) = (-1) ^ k * (ascPochhammer ℂ k).eval p := by
  rw [sub_sub_cancel_left, descPochhammer_eval_neg]

/-- **DLMF 8.20.1** on the logarithmic plane, multiplied by `z e^z`: for every `p`, `w` and `n`,
with `z = e^w`,
`z e^z E_p(z) = ∑_{k<n} (−1)^k (p)_k z^{−k} + (−1)ⁿ (p)_n z^{−n} (z e^z E_{p+n}(z))`. -/
theorem exp_mul_expIntegralELog_eq_sum_add (p w : ℂ) (n : ℕ) :
    cexp (w + cexp w) * expIntegralELog p w =
      ∑ k ∈ range n, cexp (-(k * w)) * ((-1) ^ k * (ascPochhammer ℂ k).eval p) +
        cexp (-(n * w)) * ((-1) ^ n * (ascPochhammer ℂ n).eval p) *
          (cexp (w + cexp w) * expIntegralELog (p + n) w) := by
  rw [exp_mul_expIntegralELog_eq, exp_mul_expIntegralELog_eq,
    exp_mul_upperIncompleteGammaLog_eq_sum_add (1 - p) w n, sub_add_eq_sub_sub 1 p]
  simp_rw [descPochhammer_eval_one_sub_sub_one]

/-- **DLMF 8.20.1** on the principal sheet, multiplied by `z e^z`: for every `p` and `n` and for
`z ∈ slitPlane`,
`z e^z E_p(z) = ∑_{k<n} (−1)^k (p)_k z^{−k} + (−1)ⁿ (p)_n z^{−n} (z e^z E_{p+n}(z))`. -/
theorem mul_exp_mul_expIntegralE_eq_sum_add (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    z * cexp z * expIntegralE p z =
      ∑ k ∈ range n, (z ^ k)⁻¹ * ((-1) ^ k * (ascPochhammer ℂ k).eval p) +
        (z ^ n)⁻¹ * ((-1) ^ n * (ascPochhammer ℂ n).eval p) *
          (z * cexp z * expIntegralE (p + n) z) := by
  have h := exp_mul_expIntegralELog_eq_sum_add p (log z) n
  simp_rw [expIntegralELog_log _ hz, Complex.exp_neg, exp_natCast_mul, Complex.exp_add,
    exp_log (slitPlane_ne_zero hz)] at h
  exact h

/-! ### The expansions -/

/-- **DLMF 8.20.2** (equivalently 2.11.6): as `z → ∞` in `|ph z| ≤ 3π/2 − δ`,
`z e^z E_p(z) ∼ ∑ (−1)^k (p)_k z^{−k}`. The function is the continuation of `E_p`, in the
logarithmic coordinate `w` of `z = e^w`: the remainder after `n` terms is `O(e^{−nw})` as
`Re w → ∞` with `|Im w| ≤ 3π/2 − δ`. -/
theorem hasAsymptoticExpansion_expIntegralELog (p : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ})
      (fun k w => cexp (-(k * w))) (fun k => (-1) ^ k * (ascPochhammer ℂ k).eval p)
      (fun w => cexp (w + cexp w) * expIntegralELog p w) := by
  simp_rw [exp_mul_expIntegralELog_eq, ← descPochhammer_eval_one_sub_sub_one]
  exact hasAsymptoticExpansion_upperIncompleteGammaLog (1 - p) hδ

/-- The scale `e^{−kw}` and the factor `e^{w + e^w}` have period `2πi`, so an expansion of `E_p`
moves to the neighbouring sheets. -/
private theorem hasAsymptoticExpansion_expIntegralELog_comp (p : ℂ) {δ : ℝ} (hδ : 0 < δ) {c : ℂ}
    (hc : cexp c = 1) {s : Set ℂ} (hs : ∀ w ∈ s, |(w + c).im| ≤ 3 * π / 2 - δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 s)
      (fun k w => cexp (-(k * w))) (fun k => (-1) ^ k * (ascPochhammer ℂ k).eval p)
      (fun w => cexp (w + cexp w) * expIntegralELog p (w + c)) := by
  have hre : c.re = 0 := by
    rw [← Real.exp_eq_one_iff, ← norm_exp, hc, norm_one]
  have hshift : Tendsto (· + c) (comap re atTop ⊓ 𝓟 s)
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}) := by
    refine (tendsto_comap_iff.2 ?_).inf (tendsto_principal_principal.2 hs)
    simpa only [Function.comp_def, add_re, hre, add_zero] using tendsto_comap
  refine (((hasAsymptoticExpansion_expIntegralELog p hδ).comp_tendsto hshift).congr_scale
    fun k => .of_forall fun w => ?_).congr' (.of_forall fun w => ?_)
  · beta_reduce
    rw [mul_add, neg_add, Complex.exp_add, Complex.exp_neg (k * c), exp_natCast_mul, hc, one_pow,
      inv_one, mul_one]
  · simp only [Function.comp_apply, Complex.exp_add, hc, mul_one]

/-- **DLMF 8.20.3, upper signs** (equivalently 2.11.7): as `z → ∞` in `π/2 + δ ≤ ph z ≤ 7π/2 − δ`,
`z e^z (E_p(z) − 2πi e^{−pπi} Γ(p)⁻¹ z^{p−1}) ∼ ∑ (−1)^k (p)_k z^{−k}`, in the logarithmic
coordinate `w` of `z = e^w`. This holds for every `p`; for `p ∈ ℤ_{≤0}` the subtracted term is
`0`. -/
theorem hasAsymptoticExpansion_expIntegralELog_sub (p : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion
      (comap re atTop ⊓ 𝓟 {w | π / 2 + δ ≤ w.im ∧ w.im ≤ 7 * π / 2 - δ})
      (fun k w => cexp (-(k * w))) (fun k => (-1) ^ k * (ascPochhammer ℂ k).eval p)
      (fun w => cexp (w + cexp w) * (expIntegralELog p w -
        2 * π * I * cexp (-(p * π * I)) / Gamma p * cexp ((p - 1) * w))) := by
  simp_rw [← expIntegralELog_sub_two_pi_I, sub_eq_add_neg _ (2 * (π : ℂ) * I)]
  refine hasAsymptoticExpansion_expIntegralELog_comp p hδ
    (by rw [Complex.exp_neg, exp_two_pi_mul_I, inv_one]) fun w ⟨h₁, h₂⟩ => ?_
  have him : (w + -(2 * π * I)).im = w.im - 2 * π := by simp [sub_eq_add_neg]
  rw [him, abs_le]
  constructor <;> linarith

/-- **DLMF 8.20.3, lower signs**: as `z → ∞` in `π/2 + δ ≤ −ph z ≤ 7π/2 − δ`,
`z e^z (E_p(z) + 2πi e^{pπi} Γ(p)⁻¹ z^{p−1}) ∼ ∑ (−1)^k (p)_k z^{−k}`, in the logarithmic coordinate
`w` of `z = e^w`. This holds for every `p`; for `p ∈ ℤ_{≤0}` the added term is `0`. -/
theorem hasAsymptoticExpansion_expIntegralELog_add (p : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion
      (comap re atTop ⊓ 𝓟 {w | π / 2 + δ ≤ -w.im ∧ -w.im ≤ 7 * π / 2 - δ})
      (fun k w => cexp (-(k * w))) (fun k => (-1) ^ k * (ascPochhammer ℂ k).eval p)
      (fun w => cexp (w + cexp w) * (expIntegralELog p w +
        2 * π * I * cexp (p * π * I) / Gamma p * cexp ((p - 1) * w))) := by
  simp_rw [← expIntegralELog_add_two_pi_I]
  refine hasAsymptoticExpansion_expIntegralELog_comp p hδ exp_two_pi_mul_I fun w ⟨h₁, h₂⟩ => ?_
  have him : (w + 2 * π * I).im = w.im + 2 * π := by simp
  rw [him, abs_le]
  constructor <;> linarith

/-- **DLMF 8.20.2 on the principal sheet**: `z e^z E_p(z) ∼ ∑ (−1)^k (p)_k z^{−k}` as `z → ∞` in the
slit plane. The expansion is uniform up to the cut. -/
theorem hasAsymptoticExpansion_expIntegralE (p : ℂ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 slitPlane)
      (fun k z => (z ^ k)⁻¹) (fun k => (-1) ^ k * (ascPochhammer ℂ k).eval p)
      (fun z => z * cexp z * expIntegralE p z) := by
  simp_rw [← descPochhammer_eval_one_sub_sub_one]
  refine (hasAsymptoticExpansion_upperIncompleteGamma (1 - p)).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  have hz0 := slitPlane_ne_zero hz
  have hpow : z ^ (1 - (1 - p)) = z * z ^ (p - 1) := by
    rw [sub_sub_cancel, cpow_sub _ _ hz0, cpow_one, mul_div_cancel₀ _ hz0]
  rw [hpow, expIntegralE_def]
  ring

end TauCeti
