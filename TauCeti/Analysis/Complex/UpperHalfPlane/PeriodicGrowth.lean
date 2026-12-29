/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Slowly growing periodic holomorphic functions are bounded at `i∞`

A holomorphic function `f` on the upper half-plane with period `h > 0` is a holomorphic function of
`q = exp (2πiz/h)` on the punctured unit disc. If `f = O(exp (B · Im z))` at `i∞` with `B < 2π/h`,
then this function is `o(1/|q|)` at `q = 0`, so the singularity is removable and `f` is bounded at
`i∞`. This applies to every function of polynomial growth in `Im z`.

The bound on `B` is sharp: `exp (-2πiz/h)` has absolute value `exp (2π · Im z/h)`.

## Main results

* `TauCeti.UpperHalfPlane.isBoundedAtImInfty_of_periodic_of_isBigO_exp`: the criterion with an
  exponential bound.
* `TauCeti.UpperHalfPlane.isBoundedAtImInfty_of_periodic_of_strip_bound`: the criterion with a
  polynomial bound on one half-strip.
-/

public section

open Asymptotics Filter Set UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti.UpperHalfPlane

/-- A holomorphic function on `ℍ` with period `h > 0` that is `O(exp (B · Im z))` at `i∞` for some
`B < 2π/h` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_of_periodic_of_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {h : ℝ}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h) {B : ℝ} (hB : B < 2 * Real.pi / h)
    (hO : f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im)) : IsBoundedAtImInfty f := by
  set c := Function.Periodic.cuspFunction h (f ∘ ofComplex) with hc
  have him : ∀ᶠ z in comap Complex.im atTop, 0 < z.im := preimage_mem_comap (Ioi_mem_atTop 0)
  -- `exp (b · Im z) = o(1/|q|)` for `b < 2π/h`.
  have hexp {b : ℝ} (hb : b < 2 * Real.pi / h) : (fun z : ℂ ↦ Real.exp (b * z.im))
      =o[comap Complex.im atTop] fun z ↦ (Function.Periodic.qParam h z)⁻¹ := by
    have key : (fun z : ℂ ↦ Real.exp (b * z.im)) =o[comap Complex.im atTop]
        fun z ↦ Real.exp (2 * Real.pi / h * z.im) := by
      refine Real.isLittleO_exp_comp_exp_comp.mpr ?_
      refine (tendsto_comap.const_mul_atTop (sub_pos.mpr hb)).congr fun z ↦ ?_
      ring
    refine (key.congr_right fun z ↦ ?_).of_norm_right
    rw [norm_inv, Function.Periodic.norm_qParam, ← Real.exp_neg]
    congr 1
    ring
  have hO' : (f ∘ ofComplex) =O[comap Complex.im atTop] fun z ↦ Real.exp (B * z.im) := by
    refine (hO.comp_tendsto tendsto_comap_im_ofComplex).congr' .rfl ?_
    filter_upwards [him] with z hz
    simp [ofComplex_apply_of_im_pos hz]
  have hconst : (fun _ : ℂ ↦ c 0) =o[comap Complex.im atTop]
      fun z ↦ (Function.Periodic.qParam h z)⁻¹ := by
    refine (isBigO_const_const (c 0) (one_ne_zero' ℝ) _).trans_isLittleO ?_
    simpa using hexp (b := 0) (by positivity)
  -- In the coordinate `q` this is the hypothesis of the removable singularity theorem.
  have ho : (fun q ↦ c q - c 0) =o[𝓝[≠] 0] fun q ↦ (q - 0)⁻¹ := by
    refine (((hO'.trans_isLittleO (hexp hB)).sub hconst).comp_tendsto
      (Function.Periodic.invQParam_tendsto hh)).congr' ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun q hq ↦ ?_
      simp only [Function.comp_apply, hc, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq]
    · refine eventually_nhdsWithin_of_forall fun q hq ↦ ?_
      simp only [Function.comp_apply, Function.Periodic.qParam_right_inv hh.ne' hq, sub_zero]
  have hd : ∀ᶠ q in 𝓝[≠] 0, DifferentiableAt ℂ c q := by
    refine Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero hh hper ?_
    filter_upwards [him] with z hz
    exact (mdifferentiable_iff.mp hf z hz).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hlim := ((Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO hd
    ho).comp (Function.Periodic.qParam_tendsto hh)).comp tendsto_coe_atImInfty
  have hfc : f = (c ∘ Function.Periodic.qParam h) ∘ UpperHalfPlane.coe := by
    funext τ
    rw [Function.comp_apply, Function.comp_apply, hc,
      Function.Periodic.eq_cuspFunction hh.ne' hper, Function.comp_apply, ofComplex_apply]
  rw [hfc]
  exact hlim.isBigO_one ℝ

/-- A holomorphic function on `ℍ` with period `h > 0` that is bounded by `A · (Im z)ⁿ` on the
half-strip `0 ≤ Re z ≤ h`, `Im z ≥ C` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_of_periodic_of_strip_bound {f : ℍ → ℂ} (hf : MDiff f) {h : ℝ}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h) {A C : ℝ} {n : ℕ}
    (hbound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ h → C ≤ τ.im → ‖f τ‖ ≤ A * τ.im ^ n) :
    IsBoundedAtImInfty f := by
  have hb : 0 < Real.pi / h := div_pos Real.pi_pos hh
  obtain ⟨D, hD⟩ := eventually_atTop.mp ((isLittleO_pow_exp_pos_mul_atTop n hb).bound one_pos)
  refine isBoundedAtImInfty_of_periodic_of_isBigO_exp hf hh hper (B := Real.pi / h) ?_ ?_
  · rw [mul_div_assoc]
    linarith
  · refine isBigO_exp_of_periodic_of_strip_bound hh hper (A := |A|) (C := max C D)
      fun τ h0 h1 hτ ↦ ?_
    have hpow : τ.im ^ n ≤ Real.exp (Real.pi / h * τ.im) := by
      simpa [abs_of_pos τ.im_pos] using hD τ.im ((le_max_right C D).trans hτ)
    calc ‖f τ‖ ≤ A * τ.im ^ n := hbound τ h0 h1 ((le_max_left C D).trans hτ)
      _ ≤ |A| * τ.im ^ n :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg τ.im_pos.le n)
      _ ≤ |A| * Real.exp (Real.pi / h * τ.im) := mul_le_mul_of_nonneg_left hpow (abs_nonneg A)

end TauCeti.UpperHalfPlane
