/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Powers near the origin

This file compares powers of quantities that tend to zero.

* In a normed group, `‖x‖ ^ b = o(‖x‖ ^ a)` as `x → 0` whenever `a < b` and `b ≠ 0`.
* Principal complex powers preserve asymptotic equivalence, provided that the limiting function
  takes its values in the closed right half-plane, off the open negative real axis.
* If `f(v) = O(v ^ w)` as `v → 0⁺` and `Re z + Re w > 0`, then `v ^ z f(v) → 0`.
* As `t → 0` in `ℝ`, `1 - exp (i t)` is equivalent to `-i t`, whose principal real powers are
  `(-i t) ^ a = t ^ a exp (-i π a / 2)` for `t ≥ 0`.

These facts turn an expansion of a generating function `f(z)` in powers of `1 - z`, for `z` on the
unit circle near `1`, into an expansion of the characteristic function `t ↦ f(exp (i t))` in powers
of `-i t`.

## Main results

* `TauCeti.isLittleO_norm_rpow_norm_rpow_nhds_zero`: comparison of powers of the norm at `0`.
* `Asymptotics.IsEquivalent.cpow_const`: complex powers of equivalent functions are equivalent.
* `Asymptotics.tendsto_cpow_smul_of_isBigO`: a complex power times a function of power growth.
* `TauCeti.isEquivalent_one_sub_exp_ofReal_mul_I`: `1 - exp (i t) ∼ -i t`.
* `Complex.neg_ofReal_mul_I_cpow`: the principal powers of `-i t`, for `t ≥ 0`.
* `Complex.norm_neg_ofReal_mul_I_cpow`: their modulus `|t| ^ a`, for all real `t`.
-/

public section

open Asymptotics Complex Filter
open scoped Topology

/-- If `f` and `g` are equivalent along a filter and `g` eventually takes its values in the closed
right half-plane, then the principal powers `f ^ a` and `g ^ a` are equivalent. The condition on `g`
keeps both functions off the open negative real axis, where the powers jump: for `f n = -1 - i / n`
and `g n = -1`, the powers with exponent `1 / 2` tend to `-i` and `i`. -/
theorem Asymptotics.IsEquivalent.cpow_const {ι : Type*} {l : Filter ι} {f g : ι → ℂ}
    (h : f ~[l] g) (hg : ∀ᶠ x in l, 0 ≤ (g x).re) (a : ℂ) :
    (fun x ↦ f x ^ a) ~[l] fun x ↦ g x ^ a := by
  obtain ⟨u, hu, hfu⟩ := h.exists_eq_mul
  refine isEquivalent_iff_exists_eq_mul.2 ⟨fun x ↦ u x ^ a, ?_, ?_⟩
  · simpa using hu.cpow tendsto_const_nhds (b := a) (by simp)
  · filter_upwards [hfu, hg, ((continuous_re.tendsto 1).comp hu).eventually_const_lt
      (by simp : (0 : ℝ) < (1 : ℂ).re)] with x hx hgx hux
    have h1 := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hgx)
    have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hux))
    rw [hx, Pi.mul_apply, Pi.mul_apply, mul_cpow ⟨by linarith, by linarith⟩]

/-- If `f(v) = O(v ^ w)` as `v → 0⁺` and `Re z + Re w > 0`, then `v ^ z f(v) → 0`. -/
theorem Asymptotics.tendsto_cpow_smul_of_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {z w : ℂ} (hf : f =O[𝓝[>] 0] fun v : ℝ ↦ (v : ℂ) ^ w)
    (h : 0 < z.re + w.re) : Tendsto (fun v : ℝ ↦ (v : ℂ) ^ z • f v) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  refine (((TauCeti.isTheta_ofReal_cpow_rpow hpos z).isBigO.smul
    (hf.trans_ofReal_cpow_rpow hpos rfl)).congr' .rfl ?_).trans_tendsto
      (TauCeti.tendsto_rpow_nhdsGT_zero h)
  filter_upwards [hpos] with v hv
  exact (Real.rpow_add hv _ _).symm

namespace Complex

/-- The real powers of `-i t`, for real `t`, have modulus `|(-i t) ^ a| = |t| ^ a`. -/
theorem norm_neg_ofReal_mul_I_cpow (t a : ℝ) : ‖(-(t * I) : ℂ) ^ (a : ℂ)‖ = |t| ^ a := by
  simp [norm_cpow_real]

/-- The principal powers of the points `-i t`, `t ≥ 0`, of the negative imaginary half-axis:
`(-i t) ^ a = t ^ a exp (-i π a / 2)` for real `a`. -/
theorem neg_ofReal_mul_I_cpow {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    (-(t * I) : ℂ) ^ (a : ℂ) = (t ^ a : ℝ) * cexp (-((Real.pi * a / 2 : ℝ) * I)) := by
  rw [← mul_neg, ofReal_mul_cpow ht, ofReal_cpow ht, neg_I_cpow]
  congr 2
  push_cast
  ring

end Complex

namespace TauCeti

/-- For `a < b` with `b ≠ 0`, `‖x‖ ^ b` is `o(‖x‖ ^ a)` as `x → 0`. For `b = 0` this fails at
`x = 0`, where `0 ^ 0 = 1` and `0 ^ a = 0`. -/
theorem isLittleO_norm_rpow_norm_rpow_nhds_zero {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    (hab : a < b) (hb : b ≠ 0) :
    (fun x : E ↦ ‖x‖ ^ b) =o[𝓝 0] fun x ↦ ‖x‖ ^ a := by
  have h : Tendsto (fun x : E ↦ ‖x‖ ^ (b - a)) (𝓝 0) (𝓝 0) :=
    tendsto_norm_zero.rpow_const_nhds_zero (sub_pos.2 hab)
  refine (((isLittleO_one_iff ℝ).2 h).mul_isBigO (isBigO_refl (fun x : E ↦ ‖x‖ ^ a) _)).congr
    (fun x ↦ ?_) fun x ↦ one_mul _
  rw [← Real.rpow_add' (norm_nonneg x) (by simpa using hb), sub_add_cancel]

/-- As `t → 0` in `ℝ`, `1 - exp (i t)` is equivalent to `-i t`. -/
theorem isEquivalent_one_sub_exp_ofReal_mul_I :
    (fun t : ℝ ↦ 1 - cexp (t * I)) ~[𝓝 0] fun t : ℝ ↦ -(t * I : ℂ) := by
  have h : HasDerivAt (fun t : ℝ ↦ cexp (t * I)) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
  rw [IsEquivalent, ← isLittleO_neg_right]
  refine ((hasDerivAt_iff_isLittleO_nhds_zero.1 h).neg_left.congr_left fun t ↦ ?_).trans_isBigO
    (.of_bound 1 (.of_forall fun t ↦ by simp))
  simp [Pi.sub_apply]
  ring

/-- A multiple of `(-i t) ^ a` is `O(|t| ^ a)`, along every filter. -/
theorem isBigO_const_mul_neg_ofReal_mul_I_cpow (c : ℂ) (a : ℝ) (l : Filter ℝ) :
    (fun t : ℝ ↦ c * (-(t * I)) ^ (a : ℂ)) =O[l] fun t ↦ |t| ^ a :=
  (isBigO_of_le _ fun t ↦ by
    rw [norm_neg_ofReal_mul_I_cpow, Real.norm_of_nonneg (by positivity)]).const_mul_left c

end TauCeti
