/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Germs with an expansion `z + a z ^ (n + 1) + ⋯`

Let `g` be a self-map of a nontrivially normed field with an expansion
`g z = z + a z ^ (n + 1) + o(z ^ (n + 1))` at `0`. Every analytic germ tangent to the identity, but
different from it, has such an expansion with `n ≥ 1` and `a ≠ 0`. This file proves this, and
collects the basic consequences of the expansion that the local theory of parabolic fixed points
uses.

## Main results

* `AnalyticAt.exists_isLittleO_sub_add_mul_pow`: an analytic germ tangent to the identity, but
  different from it, is `z + a z ^ (n + 1) + ⋯` with `n ≥ 1` and `a ≠ 0`.
* `TauCeti.map_zero_of_isLittleO_sub_add_mul_pow`: `g` fixes `0`.
* `TauCeti.tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow`: the coefficient `a` is the limit of
  `(g z - z) / z ^ (n + 1)`.
* `TauCeti.hasDerivAt_one_of_isLittleO_sub_add_mul_pow`: if `n ≠ 0`, then `g` has derivative `1`
  at `0`.
* `TauCeti.tendsto_div_self_of_isLittleO_sub_add_mul_pow`: if `n ≠ 0`, then `g z / z → 1` as
  `z → 0`.
* `TauCeti.tendsto_inv_sub_inv_of_isLittleO_sub_add_mul_pow`: in the coordinate
  `w = -1 / (n a z ^ n)` the germ is `w ↦ w + 1 + o(1)`, if `n` and `a` are nonzero in the field.
* `TauCeti.map_nhds_zero_of_isLittleO_sub_add_mul_pow`: over a complete field, if `n ≠ 0` and `g` is
  strictly differentiable at `0`, then `g` maps the neighbourhoods of `0` onto the neighbourhoods
  of `0`.
* `TauCeti.isLittleO_sub_add_neg_mul_pow_of_leftInvOn`: under the same assumptions, a left inverse
  of `g` near `0` is `z - a z ^ (n + 1) + ⋯`.
-/

public section

open Asymptotics Filter Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- An analytic germ `g` with `g 0 = 0` and `g'(0) = 1`, other than the identity, has the form
`g z = z + a z ^ (n + 1) + ⋯` with `n ≥ 1` and `a ≠ 0`. -/
theorem AnalyticAt.exists_isLittleO_sub_add_mul_pow {g : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g 0)
    (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1) (hne : ¬ g =ᶠ[𝓝 0] id) :
    ∃ (n : ℕ) (a : 𝕜), n ≠ 0 ∧ a ≠ 0 ∧
      (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1) := by
  have hF : AnalyticAt 𝕜 (fun z => g z - z) 0 := hg.sub analyticAt_id
  have htop : analyticOrderAt (fun z => g z - z) 0 ≠ ⊤ := fun h => hne <| by
    filter_upwards [analyticOrderAt_eq_top.1 h] with z hz using sub_eq_zero.1 hz
  have hd : HasDerivAt (fun z => g z - z) 0 0 := by
    simpa [hg1] using hg.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' (0 : 𝕜))
  -- The order of `g z - z` is at least `2`, since this function and its derivative vanish.
  have h0 : analyticOrderAt (fun z => g z - z) 0 ≠ 0 :=
    analyticOrderAt_ne_zero.2 ⟨hF, by simp [hg0]⟩
  have h1 : analyticOrderAt (fun z => g z - z) 0 ≠ 1 := fun h =>
    (TauCeti.analyticOrderAt_eq_one_iff.1 h).2.2 hd.deriv
  obtain ⟨u, hu, hu0, hFu⟩ := hF.analyticOrderAt_ne_top.1 htop
  rw [← Nat.cast_analyticOrderNatAt htop] at h0 h1
  norm_cast at h0 h1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  simp only [hn, sub_zero, smul_eq_mul, Nat.succ_eq_add_one] at hFu
  refine ⟨n, u 0, by lia, hu0, ?_⟩
  have hsmall : (fun z => u z - u 0) =o[𝓝 0] fun _ => (1 : 𝕜) :=
    (isLittleO_one_iff 𝕜).2 (tendsto_sub_nhds_zero_iff.2 hu.continuousAt)
  refine ((isBigO_refl (fun z : 𝕜 => z ^ (n + 1)) (𝓝 0)).mul_isLittleO hsmall).congr' ?_
    (by simp)
  filter_upwards [hFu] with z hz
  linear_combination -hz

namespace TauCeti

variable {n : ℕ} {a : 𝕜} {g h : 𝕜 → 𝕜}

/-- A germ `g z = z + a z ^ (n + 1) + ⋯` fixes `0`. -/
theorem map_zero_of_isLittleO_sub_add_mul_pow
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) : g 0 = 0 := by
  simpa using (hg.bound one_pos).self_of_nhds

/-- The coefficient `a` of a germ `g z = z + a z ^ (n + 1) + ⋯` is the limit of
`(g z - z) / z ^ (n + 1)` at `0`. -/
theorem tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    Tendsto (fun z => (g z - z) / z ^ (n + 1)) (𝓝[≠] 0) (𝓝 a) := by
  refine (isLittleO_sub_mul_iff_tendsto_div (eventually_mem_nhdsWithin.mono fun z hz =>
    pow_ne_zero _ hz)).1 ((hg.mono nhdsWithin_le_nhds).congr_left fun z => ?_)
  ring

/-- A germ `g z = z + a z ^ (n + 1) + ⋯` with `n ≠ 0` has derivative `1` at `0`. -/
theorem hasDerivAt_one_of_isLittleO_sub_add_mul_pow (hn : n ≠ 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    HasDerivAt g 1 0 := by
  have hpow : (fun z : 𝕜 => z ^ (n + 1)) =o[𝓝 0] fun z => z := by
    simpa using isLittleO_pow_pow (𝕜 := 𝕜) (show 1 < n + 1 by lia)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine ((hg.trans hpow).add (hpow.const_mul_left a)).congr_left fun z => ?_
  simp [map_zero_of_isLittleO_sub_add_mul_pow hg]
  ring

/-- For a germ `g z = z + a z ^ (n + 1) + ⋯` with `n ≠ 0`, the quotient `g z / z` tends to `1`
at `0`. -/
theorem tendsto_div_self_of_isLittleO_sub_add_mul_pow (hn : n ≠ 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 1) := by
  simpa [slope_fun_def_field, map_zero_of_isLittleO_sub_add_mul_pow hg] using
    (hasDerivAt_one_of_isLittleO_sub_add_mul_pow hn hg).tendsto_slope

/-- In the coordinate `w = -1 / (n a z ^ n)`, a germ `g z = z + a z ^ (n + 1) + ⋯` is asymptotic to
the translation by `1`: the difference of the coordinates of `g z` and of `z` tends to `1` as
`z → 0`. Here `n` and `a` are nonzero in the field. -/
theorem tendsto_inv_sub_inv_of_isLittleO_sub_add_mul_pow (hn : (n : 𝕜) ≠ 0) (ha : a ≠ 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    Tendsto (fun z => (-(n * a * g z ^ n))⁻¹ - (-(n * a * z ^ n))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
  have hq := tendsto_div_self_of_isLittleO_sub_add_mul_pow (by rintro rfl; simp at hn) hg
  have hG : Tendsto (fun z => ∑ i ∈ Finset.range n, (g z / z) ^ i) (𝓝[≠] 0) (𝓝 n) := by
    simpa using tendsto_finsetSum (Finset.range n) fun i _ => hq.pow i
  have h := ((tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow hg).mul hG).div
    ((hq.pow n).const_mul (n * a)) (by simp [hn, ha])
  rw [one_pow, mul_one, mul_comm a, div_self (mul_ne_zero hn ha)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hq.eventually_ne one_ne_zero] with z (hz : z ≠ 0) hqz
  have hgz : g z = g z / z * z := (div_mul_cancel₀ _ hz).symm
  have hsum := mul_geom_sum (g z / z) n
  have hcoeff : (g z - z) / z ^ (n + 1) = (g z / z - 1) / z ^ n := by
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [hcoeff, div_mul_eq_mul_div, hsum]
  set q := g z / z
  rw [hgz, mul_pow]
  field_simp
  ring

/-- Over a complete field, a germ `g z = z + a z ^ (n + 1) + ⋯` with `n ≠ 0` that is strictly
differentiable at `0` maps the neighbourhoods of `0` onto the neighbourhoods of `0`. -/
theorem map_nhds_zero_of_isLittleO_sub_add_mul_pow [CompleteSpace 𝕜] (hn : n ≠ 0)
    (hg' : HasStrictDerivAt g (deriv g 0) 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    map g (𝓝 0) = 𝓝 0 := by
  have h := hg'.map_nhds_eq
    (by simp [(hasDerivAt_one_of_isLittleO_sub_add_mul_pow hn hg).deriv])
  rwa [map_zero_of_isLittleO_sub_add_mul_pow hg] at h

/-- Over a complete field, let `g z = z + a z ^ (n + 1) + ⋯` with `n ≠ 0` be strictly differentiable
at `0`. Then a left inverse of `g` on a neighbourhood of `0` is a germ `z - a z ^ (n + 1) + ⋯`. -/
theorem isLittleO_sub_add_neg_mul_pow_of_leftInvOn [CompleteSpace 𝕜] {N : Set 𝕜} (hn : n ≠ 0)
    (hg' : HasStrictDerivAt g (deriv g 0) 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1))
    (hN : N ∈ 𝓝 0) (hh : LeftInvOn h g N) :
    (fun z => h z - (z + -a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1) := by
  have hd := hasDerivAt_one_of_isLittleO_sub_add_mul_pow hn hg
  rw [← map_nhds_zero_of_isLittleO_sub_add_mul_pow hn hg' hg, isLittleO_map]
  have hequiv : g ~[𝓝 0] fun z => z := by
    refine hd.isLittleO.congr (fun z => ?_) fun z => sub_zero z
    simp [map_zero_of_isLittleO_sub_add_mul_pow hg]
  have hpow := hequiv.pow (n + 1)
  refine IsLittleO.trans_isBigO ?_ hpow.isBigO_symm
  refine ((hpow.isLittleO.const_mul_left a).sub hg).congr' ?_ .rfl
  filter_upwards [hN] with z hz
  simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply, hh hz]
  ring

end TauCeti
