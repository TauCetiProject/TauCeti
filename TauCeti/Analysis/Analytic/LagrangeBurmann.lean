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

* `TauCeti.taylorSeries_comp_div_one_sub_mul_deriv`: the Taylor series of
  `F(w(t)) / (1 - t Φ'(w(t)))` at `0`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §7.32.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {Φ F w : 𝕜 → 𝕜}

/-- **The Lagrange–Bürmann formula.** Let `Φ` and `F` be analytic at `0`, and let `w` be
continuous at `0` with `w(t) = t Φ(w(t))` for `t` near `0`. Then the `n`-th Taylor coefficient at
`0` of `F(w(t)) / (1 - t Φ'(w(t)))` is the coefficient of `uⁿ` in `F(u) Φ(u)ⁿ`. -/
theorem taylorSeries_comp_div_one_sub_mul_deriv (hΦ : AnalyticAt 𝕜 Φ 0) (hF : AnalyticAt 𝕜 F 0)
    (hw : ContinuousAt w 0) (hwΦ : w =ᶠ[𝓝 0] fun t ↦ t * Φ (w t)) :
    taylorSeries (fun t ↦ F (w t) / (1 - t * deriv Φ (w t))) 0 =
      PowerSeries.mk fun n ↦ PowerSeries.coeff n (taylorSeries F 0 * taylorSeries Φ 0 ^ n) := by
  have hw0 : w 0 = 0 := by simpa using hwΦ.self_of_nhds
  have hwa : AnalyticAt 𝕜 w 0 := by
    -- `w` is the root `u` near `0` of `u - t Φ(u)`, whose `u`-derivative at `(0, 0)` is `1`.
    have hf : AnalyticAt 𝕜 (fun p : 𝕜 × 𝕜 ↦ p.2 - p.1 * Φ p.2) (0, 0) :=
      analyticAt_snd.sub (analyticAt_fst.mul (hΦ.comp_of_eq analyticAt_snd rfl))
    obtain ⟨g, hg, -, -, hiff⟩ :=
      hf.exists_analyticAt_eventually_eq_zero_iff (by simp) (by simp)
    have hlim : Tendsto (fun t ↦ (t, w t)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa only [ContinuousAt, id_eq, hw0] using continuousAt_id.prodMk hw
    refine hg.congr ?_
    filter_upwards [hlim.eventually hiff, hwΦ] with t ht hwt
    exact ht.1 (sub_eq_zero.2 hwt)
  have hcomp {G : 𝕜 → 𝕜} (hG : AnalyticAt 𝕜 G 0) :
      taylorSeries (G ∘ w) 0 = (taylorSeries G 0).subst (taylorSeries w 0) := by
    have h := taylorSeries_comp (hw0.symm ▸ hG) hwa
    rwa [hw0, map_zero, sub_zero] at h
  have hcompa {G : 𝕜 → 𝕜} (hG : AnalyticAt 𝕜 G 0) : AnalyticAt 𝕜 (G ∘ w) 0 :=
    hG.comp_of_eq hwa hw0
  have hid : AnalyticAt 𝕜 (fun t : 𝕜 ↦ t) 0 := analyticAt_id
  have hT : taylorSeries w 0 =
      PowerSeries.X * (taylorSeries Φ 0).subst (taylorSeries w 0) := by
    rw [← hcomp hΦ, ← taylorSeries_id, ← taylorSeries_mul hid (hcompa hΦ)]
    exact taylorSeries_congr hwΦ
  set D : 𝕜 → 𝕜 := fun t ↦ 1 - t * deriv Φ (w t)
  have hDm : AnalyticAt 𝕜 ((fun t ↦ t) * (deriv Φ ∘ w)) 0 := hid.mul (hcompa hΦ.deriv)
  have hDa : AnalyticAt 𝕜 D 0 := analyticAt_const.sub hDm
  have hD0 : D 0 ≠ 0 := by simp [D]
  have hDT : taylorSeries D 0 = 1 - PowerSeries.X *
      (PowerSeries.derivative (taylorSeries Φ 0)).subst (taylorSeries w 0) := by
    rw [derivative_taylorSeries hΦ, ← hcomp hΦ.deriv, ← taylorSeries_id,
      ← taylorSeries_mul hid (hcompa hΦ.deriv), ← map_one PowerSeries.C,
      ← taylorSeries_const (𝕜 := 𝕜) (a := 0), ← taylorSeries_sub analyticAt_const hDm]
    exact taylorSeries_congr (.of_eq rfl)
  have hDT0 : taylorSeries D 0 ≠ 0 := fun h ↦ hD0 <| by
    rw [← constantCoeff_taylorSeries (𝕜 := 𝕜) (f := D), h, map_zero]
  have hQ : AnalyticAt 𝕜 (fun t ↦ F (w t) / (1 - t * deriv Φ (w t))) 0 :=
    (hcompa hF).div hDa hD0
  refine mul_right_cancel₀ hDT0 ?_
  rw [← taylorSeries_mul hQ hDa]
  conv_rhs => rw [hDT]
  rw [PowerSeries.mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst hT, ← hcomp hF]
  refine taylorSeries_congr ?_
  filter_upwards [hDa.continuousAt.eventually_ne hD0] with t ht
  exact div_mul_cancel₀ _ ht

end TauCeti
