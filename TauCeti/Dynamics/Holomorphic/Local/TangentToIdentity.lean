/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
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

## Main definitions

* `TauCeti.petalCoord n a`: the coordinate `w = -1 / (n a z ^ n)` in which the germ is close to the
  translation by `1`.

## Main results

* `AnalyticAt.exists_isLittleO_sub_add_mul_pow`: an analytic germ tangent to the identity, but
  different from it, is `z + a z ^ (n + 1) + ⋯` with `n ≥ 1` and `a ≠ 0`.
* `AnalyticAt.isBigO_sub_add_mul_pow_of_isLittleO`: for an analytic germ the remainder of the
  expansion is `O(z ^ (n + 2))`.
* `TauCeti.map_zero_of_isLittleO_sub_add_mul_pow`: `g` fixes `0`.
* `TauCeti.tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow`: the coefficient `a` is the limit of
  `(g z - z) / z ^ (n + 1)`.
* `TauCeti.hasDerivAt_one_of_isLittleO_sub_add_mul_pow`: if `n ≠ 0`, then `g` has derivative `1`
  at `0`.
* `TauCeti.tendsto_div_self_of_isLittleO_sub_add_mul_pow`: if `n ≠ 0`, then `g z / z → 1` as
  `z → 0`.
* `TauCeti.tendsto_petalCoord_sub_petalCoord_of_isLittleO_sub_add_mul_pow`: in the coordinate
  `TauCeti.petalCoord n a` the germ is `w ↦ w + 1 + o(1)`, if `n` and `a` are nonzero in the field.
* `TauCeti.isBigO_petalCoord_sub_petalCoord_sub_one_of_isBigO_sub_add_mul_pow`: if the remainder is
  `O(z ^ (n + 2))`, the error term `o(1)` is `O(z)`.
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

/-- For an analytic germ, an expansion `g z = z + a z ^ (n + 1) + o(z ^ (n + 1))` has a remainder
`O(z ^ (n + 2))`. -/
theorem AnalyticAt.isBigO_sub_add_mul_pow_of_isLittleO {g : 𝕜 → 𝕜} {n : ℕ} {a : 𝕜}
    (hg : AnalyticAt 𝕜 g 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    (fun z => g z - (z + a * z ^ (n + 1))) =O[𝓝 0] fun z => z ^ (n + 2) := by
  have hF : AnalyticAt 𝕜 (fun z => g z - (z + a * z ^ (n + 1))) 0 := hg.sub (by fun_prop)
  simpa using hF.isBigO_pow_succ_of_isLittleO_pow (m := n + 1) (by simpa using hga)

namespace TauCeti

/-! ### The coordinate `w = -1 / (n a z ^ n)` -/

section Coordinate

variable {K : Type*} [Field K]

/-- The coordinate `w = -1 / (n a z ^ n)` near `0`, in which a germ `z + a z ^ (n + 1) + ⋯` is close
to the translation by `1`. If `n a c ^ n = -1`, it is `(c / z) ^ n`. -/
def petalCoord (n : ℕ) (a z : K) : K := (-(n * a * z ^ n))⁻¹

/-- The defining formula of `TauCeti.petalCoord`. -/
theorem petalCoord_def (n : ℕ) (a z : K) : petalCoord n a z = (-(n * a * z ^ n))⁻¹ := by
  rw [petalCoord]

/-- The coordinate `TauCeti.petalCoord` takes the value `0` at `0`. -/
@[simp]
theorem petalCoord_zero (n : ℕ) (a : K) : petalCoord n a 0 = 0 := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [petalCoord, *]

/-- The coordinate `TauCeti.petalCoord n a` vanishes only at `0`, unless `n` or `a` is zero in the
field. -/
@[simp]
theorem petalCoord_eq_zero_iff {n : ℕ} {a z : K} :
    petalCoord n a z = 0 ↔ (n : K) = 0 ∨ a = 0 ∨ z = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [petalCoord]
  · simp [petalCoord, hn, or_comm, or_left_comm]

end Coordinate

variable {n : ℕ} {a : 𝕜} {g h : 𝕜 → 𝕜}

/-- The coordinate `TauCeti.petalCoord` is differentiable away from `0`. -/
theorem differentiableAt_petalCoord (n : ℕ) (a : 𝕜) {z : 𝕜} (hz : z ≠ 0) :
    DifferentiableAt 𝕜 (petalCoord n a) z := by
  rcases eq_or_ne ((n : 𝕜) * a) 0 with hna | hna
  · have h : petalCoord n a = fun _ => 0 := funext fun z => by
      rw [petalCoord, hna, zero_mul, neg_zero, inv_zero]
    rw [h]
    exact differentiableAt_const _
  exact (by fun_prop : DifferentiableAt 𝕜 (fun z => -(n * a * z ^ n)) z).inv (by simp [hna, hz])

/-! ### Consequences of the expansion -/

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

/-- The change of the coordinate `TauCeti.petalCoord n a` under `z ↦ q z`, factored as
`(q z - z) / z ^ (n + 1)` times `(∑ i < n, q ^ i) / (n a q ^ n)`. -/
private lemma petalCoord_mul_sub_petalCoord {z q : 𝕜} (hz : z ≠ 0) (hq : q ≠ 0)
    (hna : (n : 𝕜) * a ≠ 0) :
    petalCoord n a (q * z) - petalCoord n a z =
      (q * z - z) / z ^ (n + 1) * ((∑ i ∈ Finset.range n, q ^ i) / (n * a * q ^ n)) := by
  have hn : (n : 𝕜) ≠ 0 := left_ne_zero_of_mul hna
  have ha : a ≠ 0 := right_ne_zero_of_mul hna
  calc _ = (q ^ n - 1) / (n * a * q ^ n * z ^ n) := by
        rw [petalCoord, petalCoord, mul_pow]
        field_simp
        ring
    _ = _ := by
        rw [← mul_geom_sum]
        field_simp
        ring

/-- In the coordinate `TauCeti.petalCoord n a`, that is `w = -1 / (n a z ^ n)`, a germ
`g z = z + a z ^ (n + 1) + ⋯` is asymptotic to the translation by `1`: the difference of the
coordinates of `g z` and of `z` tends to `1` as `z → 0`. Here `n` and `a` are nonzero in the
field. -/
theorem tendsto_petalCoord_sub_petalCoord_of_isLittleO_sub_add_mul_pow (hn : (n : 𝕜) ≠ 0)
    (ha : a ≠ 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    Tendsto (fun z => petalCoord n a (g z) - petalCoord n a z) (𝓝[≠] 0) (𝓝 1) := by
  have hq := tendsto_div_self_of_isLittleO_sub_add_mul_pow (by rintro rfl; simp at hn) hg
  have hG : Tendsto (fun z => ∑ i ∈ Finset.range n, (g z / z) ^ i) (𝓝[≠] 0) (𝓝 n) := by
    simpa using tendsto_finsetSum (Finset.range n) fun i _ => hq.pow i
  have h := ((tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow hg).mul hG).div
    ((hq.pow n).const_mul (n * a)) (by simp [hn, ha])
  rw [one_pow, mul_one, mul_comm a, div_self (mul_ne_zero hn ha)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hq.eventually_ne one_ne_zero] with z (hz : z ≠ 0) hqz
  have key := petalCoord_mul_sub_petalCoord (n := n) (a := a) hz hqz (mul_ne_zero hn ha)
  rw [div_mul_cancel₀ _ hz] at key
  simp only [Pi.div_apply]
  rw [key, mul_div_assoc]

/-- For a germ `g z = z + a z ^ (n + 1) + O(z ^ (n + 2))` with `n ≠ 0`, the quotients
`(g z - z) / z ^ (n + 1)` and `g z / z` tend to `a` and to `1` at the rate `O(z)`. -/
private lemma isBigO_div_pow_sub_and_div_sub_one (hn : n ≠ 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =O[𝓝 0] fun z => z ^ (n + 2)) :
    (fun z => (g z - z) / z ^ (n + 1) - a) =O[𝓝[≠] 0] (fun z => z) ∧
      (fun z => g z / z - 1) =O[𝓝[≠] 0] fun z => z := by
  have hO := hg.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hv : (fun z => (g z - z) / z ^ (n + 1) - a) =O[𝓝[≠] 0] fun z => z := by
    refine (hO.mul (isBigO_refl (fun z => (z ^ (n + 1))⁻¹) _)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      field_simp
      ring
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      field_simp
      ring
  have hvb : (fun z => (g z - z) / z ^ (n + 1)) =O[𝓝[≠] 0] fun _ => (1 : 𝕜) := by
    have h : Tendsto (fun z => (g z - z) / z ^ (n + 1) - a) (𝓝[≠] 0) (𝓝 0) :=
      hv.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using (h.add_const a).isBigO_one 𝕜
  have hzn : (fun z : 𝕜 => z ^ n) =O[𝓝[≠] 0] fun z => z := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : 𝕜) one_pos)] with z hz
    rw [norm_pow, one_mul]
    exact pow_le_of_le_one (norm_nonneg z) (by simpa using hz) hn
  refine ⟨hv, (hzn.mul hvb).congr' ?_ (by simp)⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  field_simp
  ring

/-- In the coordinate `TauCeti.petalCoord n a`, that is `w = -1 / (n a z ^ n)`, a germ
`g z = z + a z ^ (n + 1) + O(z ^ (n + 2))` is the translation by `1` up to an error `O(z)`. Here `n`
and `a` are nonzero in the field. -/
theorem isBigO_petalCoord_sub_petalCoord_sub_one_of_isBigO_sub_add_mul_pow (hn : (n : 𝕜) ≠ 0)
    (ha : a ≠ 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =O[𝓝 0] fun z => z ^ (n + 2)) :
    (fun z => petalCoord n a (g z) - petalCoord n a z - 1) =O[𝓝[≠] 0] fun z => z := by
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  have hna : (n : 𝕜) * a ≠ 0 := mul_ne_zero hn ha
  obtain ⟨hv, hq1⟩ := isBigO_div_pow_sub_and_div_sub_one hn' hg
  -- With `v = (g z - z) / z ^ (n + 1)` and `q = g z / z`, the error is `v ψ(q) - 1`.
  set ψ : 𝕜 → 𝕜 := fun q => (∑ i ∈ Finset.range n, q ^ i) / (n * a * q ^ n)
  have hq : Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_div_self_of_isLittleO_sub_add_mul_pow hn'
      (hg.trans_isLittleO (isLittleO_pow_pow (by lia)))
  have hψ : DifferentiableAt 𝕜 ψ 1 :=
    (DifferentiableAt.fun_sum fun i _ => by fun_prop).div (by fun_prop) (by simp [hna])
  have hψ1 : ψ 1 = a⁻¹ := by
    simp only [ψ, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  have hψq : (fun z => ψ (g z / z) - ψ 1) =O[𝓝[≠] 0] fun z => z :=
    (hψ.hasDerivAt.isBigO_sub.comp_tendsto hq).trans hq1
  have hvψ : (fun z => ((g z - z) / z ^ (n + 1) - a) * ψ (g z / z)) =O[𝓝[≠] 0] fun z => z := by
    simpa using hv.mul ((hψ.continuousAt.tendsto.comp hq).isBigO_one 𝕜)
  refine (hvψ.add (hψq.const_mul_left a)).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin, hq.eventually_ne one_ne_zero] with z (hz : z ≠ 0) hqz
  have key := petalCoord_mul_sub_petalCoord (n := n) (a := a) hz hqz hna
  rw [div_mul_cancel₀ _ hz] at key
  rw [key, hψ1]
  simp only [ψ]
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
