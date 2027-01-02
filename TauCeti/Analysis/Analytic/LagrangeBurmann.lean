/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Analytic.TaylorSeries

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.Lagrange.Burmann

/-!
# The Lagrange–Bürmann formula for analytic functions

Let `Φ` and `F` be analytic at `0`, and let `w` be continuous at `0` and solve the implicit
equation `w(t) = t Φ(w(t))` for `t` near `0`. Then the `n`-th Taylor coefficient at `0` of
`F(w(t)) / (1 - t Φ'(w(t)))` is the coefficient of `uⁿ` in `F(u) Φ(u)ⁿ`.
This is the analytic form of
`PowerSeries.mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst`. The value `Φ(0) = 0` is
allowed; then `w` vanishes near `0`.

## Main results

* `TauCeti.analyticAt_of_eventually_eq_mul_comp`: a continuous solution of `w(t) = t Φ(w(t))` is
  analytic at `0`.
* `TauCeti.taylorSeries_eq_X_mul_subst_of_eventually_eq_mul_comp`: the Taylor series at `0` of such
  a solution solves the formal equation `w = X Φ(w)`.
* `TauCeti.taylorSeries_comp_div_one_sub_mul_deriv`: the Taylor series of
  `F(w(t)) / (1 - t Φ'(w(t)))` at `0`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §7.32.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {Φ F w : 𝕜 → 𝕜}

/-- Let `Φ` be analytic at `0`. A solution `w` of `w(t) = t Φ(w(t))` near `0` that is continuous
at `0` is analytic at `0`. -/
theorem analyticAt_of_eventually_eq_mul_comp (hΦ : AnalyticAt 𝕜 Φ 0) (hw : ContinuousAt w 0)
    (hwΦ : w =ᶠ[𝓝 0] fun t ↦ t * Φ (w t)) : AnalyticAt 𝕜 w 0 := by
  have hw0 : w 0 = 0 := by simpa using hwΦ.self_of_nhds
  -- Apply the analytic implicit function theorem to u - t Φ(u), whose derivative
  -- with respect to u at (0, 0) is 1.
  have hf : AnalyticAt 𝕜 (fun p : 𝕜 × 𝕜 ↦ p.2 - p.1 * Φ p.2) (0, 0) :=
    analyticAt_snd.sub (analyticAt_fst.mul (hΦ.comp_of_eq analyticAt_snd rfl))
  obtain ⟨g, hg, -, -, hiff⟩ :=
    hf.exists_analyticAt_eventually_eq_zero_iff (by simp) (by simp)
  have hlim : Tendsto (fun t ↦ (t, w t)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa only [ContinuousAt, id_eq, hw0] using continuousAt_id.prodMk hw
  refine hg.congr ?_
  filter_upwards [hlim.eventually hiff, hwΦ] with t ht hwt
  exact ht.1 (sub_eq_zero.2 hwt)

/-- Let `Φ` be analytic at `0`, and let `w` be continuous at `0` with `w(t) = t Φ(w(t))` for `t`
near `0`. Then the Taylor series of `w` at `0` solves the formal equation `w = X Φ(w)`. -/
theorem taylorSeries_eq_X_mul_subst_of_eventually_eq_mul_comp (hΦ : AnalyticAt 𝕜 Φ 0)
    (hw : ContinuousAt w 0) (hwΦ : w =ᶠ[𝓝 0] fun t ↦ t * Φ (w t)) :
    taylorSeries w 0 = PowerSeries.X * (taylorSeries Φ 0).subst (taylorSeries w 0) := by
  have hw0 : w 0 = 0 := by simpa using hwΦ.self_of_nhds
  have hwa : AnalyticAt 𝕜 w 0 := analyticAt_of_eventually_eq_mul_comp hΦ hw hwΦ
  rw [← hw0] at hΦ
  -- the right side of the implicit equation, as a product of functions
  have hfun : (fun t ↦ t * Φ (w t)) = (fun t ↦ t) * (Φ ∘ w) := rfl
  have h := taylorSeries_congr hwΦ
  rwa [hfun, taylorSeries_mul (f := fun t : 𝕜 ↦ t) analyticAt_id (hΦ.comp hwa), taylorSeries_id,
    taylorSeries_comp hΦ hwa, hw0, map_zero, sub_zero] at h

/-- **The Lagrange–Bürmann formula.** Let `Φ` and `F` be analytic at `0`, and let `w` be
continuous at `0` with `w(t) = t Φ(w(t))` for `t` near `0`. Then the `n`-th Taylor coefficient at
`0` of `F(w(t)) / (1 - t Φ'(w(t)))` is the coefficient of `uⁿ` in `F(u) Φ(u)ⁿ`. -/
theorem taylorSeries_comp_div_one_sub_mul_deriv (hΦ : AnalyticAt 𝕜 Φ 0) (hF : AnalyticAt 𝕜 F 0)
    (hw : ContinuousAt w 0) (hwΦ : w =ᶠ[𝓝 0] fun t ↦ t * Φ (w t)) :
    taylorSeries (fun t ↦ F (w t) / (1 - t * deriv Φ (w t))) 0 =
      PowerSeries.mk fun n ↦ PowerSeries.coeff n (taylorSeries F 0 * taylorSeries Φ 0 ^ n) := by
  have hw0 : w 0 = 0 := by simpa using hwΦ.self_of_nhds
  have hwa : AnalyticAt 𝕜 w 0 := analyticAt_of_eventually_eq_mul_comp hΦ hw hwΦ
  have hcomp {G : 𝕜 → 𝕜} (hG : AnalyticAt 𝕜 G 0) :
      taylorSeries (G ∘ w) 0 = (taylorSeries G 0).subst (taylorSeries w 0) := by
    have h := taylorSeries_comp (hw0.symm ▸ hG) hwa
    rwa [hw0, map_zero, sub_zero] at h
  have hcompa {G : 𝕜 → 𝕜} (hG : AnalyticAt 𝕜 G 0) : AnalyticAt 𝕜 (G ∘ w) 0 :=
    hG.comp_of_eq hwa hw0
  have hid : AnalyticAt 𝕜 (fun t : 𝕜 ↦ t) 0 := analyticAt_id
  set D : 𝕜 → 𝕜 := fun t ↦ 1 - t * deriv Φ (w t)
  have hDm : AnalyticAt 𝕜 ((fun t ↦ t) * (deriv Φ ∘ w)) 0 := hid.mul (hcompa hΦ.deriv)
  have hDa : AnalyticAt 𝕜 D 0 := analyticAt_const.sub hDm
  have hD0 : D 0 ≠ 0 := by simp [D]
  -- `D` as a difference of products of functions, by unfolding `Pi.sub`, `Pi.mul` and `∘`
  have hDfun : D = (fun _ ↦ 1) - (fun t ↦ t) * (deriv Φ ∘ w) := rfl
  have hDT : taylorSeries D 0 = 1 - PowerSeries.X *
      (PowerSeries.derivative (taylorSeries Φ 0)).subst (taylorSeries w 0) := by
    rw [hDfun, taylorSeries_sub analyticAt_const hDm, taylorSeries_mul hid (hcompa hΦ.deriv),
      taylorSeries_const, taylorSeries_id, hcomp hΦ.deriv, derivative_taylorSeries hΦ, map_one]
  have hDT0 : taylorSeries D 0 ≠ 0 := fun h ↦ hD0 <| by
    rw [← constantCoeff_taylorSeries (𝕜 := 𝕜) (f := D), h, map_zero]
  have hQ : AnalyticAt 𝕜 (fun t ↦ F (w t) / (1 - t * deriv Φ (w t))) 0 :=
    (hcompa hF).div hDa hD0
  refine mul_right_cancel₀ hDT0 ?_
  rw [← taylorSeries_mul hQ hDa]
  conv_rhs => rw [hDT]
  rw [PowerSeries.mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst
    (taylorSeries_eq_X_mul_subst_of_eventually_eq_mul_comp hΦ hw hwΦ), ← hcomp hF]
  refine taylorSeries_congr ?_
  filter_upwards [hDa.continuousAt.eventually_ne hD0] with t ht
  exact div_mul_cancel₀ _ ht

end TauCeti
