/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Proportional
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.Analytic.Order

/-!
# Dividing theta sections along zeros of translated theta functions

For a period pair `L` (`PeriodPair`) and `t ∉ L.lattice`, the translated theta function
`L.translatedTheta t` has simple zeros on `-t + L.lattice`
(`PeriodPair.analyticOrderAt_translatedTheta`). Consequently, for any `a ≠ 0` and `u : ℂ`, every
zero of the scaled twisted translate `z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple, so the
division theorems `TauCeti.AppellHumbertData.exists_mul_eq_of_mem_thetaSpace` and
`TauCeti.AppellHumbertData.exists_eq_smul_of_mem_thetaSpace` apply to it.

Write `D_θ = ZLattice.sigmaSignData L.lattice +
AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)` for the
Appell–Humbert data whose theta space contains `L.translatedTheta t`
(`PeriodPair.translatedTheta_mem_thetaSpace`).

* `PeriodPair.deriv_translatedTheta_ne_zero`: `deriv (L.translatedTheta t) z ≠ 0` whenever
  `t ∉ L.lattice` and `z + t ∈ L.lattice`.
* `PeriodPair.deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero`: for `t ∉ L.lattice` and
  `a ≠ 0`, every zero of `z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple.
* `PeriodPair.exists_mul_translatedTheta_eq_of_mem_thetaSpace`: any section
  `f ∈ ((m + 1) • D_θ).thetaSpace` vanishing at `-t` factors as `c * L.translatedTheta t` with
  `c ∈ (m • D_θ).thetaSpace`.

## Provenance

Adapted from `New.CMLattice.deriv_θ_ne_zero`, `New.CMLattice.sections_zero_le_const`,
`New.CMLattice.deriv_twistedTranslate_theta_comp_mul_ne_zero`, and
`New.CMLattice.exists_mul_eq_of_mem_sections` in `grh/src/Lib/CM/Sigma/ThetaSections.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from `CMLattice d` to `PeriodPair`. The general division theorems
for theta functions, adapted from `New.differentiable_ite_deriv_div_deriv`,
`New.CMLattice.exists_mul_eq_of_mem_sections` and `New.CMLattice.sections_zero_le_const`, live in
`TauCeti.Analysis.Complex.AppellHumbert.Proportional`.
-/

public section

open Complex Filter TauCeti
open scoped Topology

namespace PeriodPair

/-- For `t ∉ L.lattice`, every zero of `L.translatedTheta t` is simple. -/
theorem deriv_translatedTheta_ne_zero (L : PeriodPair) {t z : ℂ} (ht : t ∉ L.lattice)
    (hz : z + t ∈ L.lattice) : deriv (L.translatedTheta t) z ≠ 0 := by
  have h0 : L.translatedTheta t z = 0 := (L.translatedTheta_eq_zero_iff ht).mpr hz
  have hana : AnalyticAt ℂ (L.translatedTheta t) z :=
    (L.differentiable_translatedTheta t).analyticAt z
  rw [← hana.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero]
  simpa [h0, hz] using L.analyticOrderAt_translatedTheta ht z

/-- For `t ∉ L.lattice` and `a ≠ 0`, every zero of the scaled twisted translate
`z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple. -/
theorem deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) (u : ℂ) {a z : ℂ} (ha : a ≠ 0)
    (hz : (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (a * z) = 0) :
    deriv (fun w : ℂ ↦
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (a * w)) z ≠
      0 := by
  set D := ZLattice.sigmaSignData L.lattice
  let e : ℂ → ℂ := fun w : ℂ ↦ exp (-(D.form u w + D.form u u / 2))
  have hT : D.twistedTranslate u (L.translatedTheta t) = fun w : ℂ ↦
      e w * L.translatedTheta t (w + u) :=
    funext fun w ↦ by simp [e, AppellHumbertData.twistedTranslate_apply]
  have hθ : L.translatedTheta t (a * z + u) = 0 := by
    simpa [hT, e, exp_ne_zero] using hz
  have he_diff : DifferentiableAt ℂ e (a * z) := by
    dsimp only [e]
    fun_prop
  have hθ_diff : DifferentiableAt ℂ (fun w : ℂ ↦ L.translatedTheta t (w + u)) (a * z) := by
    fun_prop
  rw [deriv_comp_mul_left, hT, deriv_fun_mul he_diff hθ_diff, hθ, mul_zero, zero_add,
    deriv_comp_add_const]
  exact smul_ne_zero ha (mul_ne_zero (exp_ne_zero _)
    (L.deriv_translatedTheta_ne_zero ht ((L.translatedTheta_eq_zero_iff ht).mp hθ)))

/-- Any section `f ∈ ((m + 1) • D_θ).thetaSpace` vanishing at `-t` (`t ∉ L.lattice`) factors as
`c * L.translatedTheta t` with `c ∈ (m • D_θ).thetaSpace`, where
`D_θ = ZLattice.sigmaSignData L.lattice +
AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)` is the
Appell–Humbert data whose theta space contains `L.translatedTheta t`. -/
theorem exists_mul_translatedTheta_eq_of_mem_thetaSpace (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) {m : ℕ} {f : ℂ → ℂ}
    (hf : f ∈ ((m + 1) • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    (hf_neg : f (-t) = 0) :
    ∃ c ∈ (m • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace,
      c * L.translatedTheta t = f := by
  set Dθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  have h_zero (z : ℂ) (hz : L.translatedTheta t z = 0) : f z = 0 := by
    have hl : z + t ∈ L.lattice := (L.translatedTheta_eq_zero_iff ht).mp hz
    have hlaw := AppellHumbertData.apply_add_of_mem_thetaSpace hf ⟨z + t, hl⟩ (-t)
    have hadd : -t + (z + t) = z := by ring
    simpa [hadd, hf_neg] using hlaw
  obtain ⟨c, hc, hcg⟩ := AppellHumbertData.exists_mul_eq_of_mem_thetaSpace (D := Dθ) hf
    (L.translatedTheta_mem_thetaSpace t)
    (fun z hz ↦ L.deriv_translatedTheta_ne_zero ht ((L.translatedTheta_eq_zero_iff ht).mp hz))
    h_zero
  have hsub : (m + 1) • Dθ - Dθ = m • Dθ := by rw [add_smul, one_smul, add_sub_cancel_right]
  exact ⟨c, hsub ▸ hc, hcg⟩

end PeriodPair
