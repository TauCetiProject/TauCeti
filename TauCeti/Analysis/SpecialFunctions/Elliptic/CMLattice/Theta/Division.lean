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
zero of the scaled twisted translate `z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple, and any
theta section vanishing on that zero locus divides by it cleanly in the theta space:

* `PeriodPair.deriv_translatedTheta_ne_zero`: `deriv (L.translatedTheta t) z ≠ 0` whenever
  `t ∉ L.lattice` and `z + t ∈ L.lattice`.
* `PeriodPair.deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero`: for `t ∉ L.lattice` and
  `a ≠ 0`, every zero of `z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple.
* `PeriodPair.exists_mul_twistedTranslate_translatedTheta_eq_of_mem_thetaSpace`: if
  `g z = (T_u (L'.translatedTheta t')) (a * z)` lies in `D.thetaSpace` and `f ∈ D'.thetaSpace`
  vanishes on the zero locus of `g`, then `f = c * g` for some `c ∈ (D' - D).thetaSpace`.
* `PeriodPair.exists_mul_translatedTheta_eq_of_mem_thetaSpace`: any section
  `f ∈ ((m + 1) • D_θ).thetaSpace` vanishing at `-t` factors as `c * L.translatedTheta t` with
  `c ∈ (m • D_θ).thetaSpace`.
* `PeriodPair.exists_eq_const_mul_twistedTranslate_translatedTheta`: if `f, g ∈ D.thetaSpace` with
  `g z = (T_u (L'.translatedTheta t')) (a * z)` and `f` vanishes on the zero locus of `g`, then
  `f = c • g` for some constant `c : ℂ`.

## Provenance

Adapted from `New.CMLattice.deriv_θ_ne_zero`, `New.CMLattice.sections_zero_le_const`,
`New.CMLattice.deriv_twistedTranslate_theta_comp_mul_ne_zero`,
`New.differentiable_ite_deriv_div_deriv`, and `New.CMLattice.exists_mul_eq_of_mem_sections` in
`grh/src/Lib/CM/Sigma/ThetaSections.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to
`PeriodPair` and `TauCeti.AppellHumbertData`.
-/

public section

open Complex Filter TauCeti
open scoped Topology

namespace PeriodPair

/-- If `f` and `g` are entire, every zero of `g` is simple, and `f` vanishes at every zero of `g`,
then the removable-singularity quotient `f / g` is entire. -/
private theorem differentiable_quot_of_simple_zeros {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h_simple : ∀ z : ℂ, g z = 0 → deriv g z ≠ 0)
    (h_zero : ∀ z : ℂ, g z = 0 → f z = 0) :
    Differentiable ℂ fun z : ℂ ↦ if g z = 0 then deriv f z / deriv g z else f z / g z := by
  intro z
  by_cases hz : g z = 0
  · have h_dslope {F : ℂ → ℂ} (hF : Differentiable ℂ F) : DifferentiableAt ℂ (dslope F z) z :=
      differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hF.differentiableOn) z
    have h_ne : dslope g z z ≠ 0 := by simpa using h_simple z hz
    refine ((h_dslope hf).div (h_dslope hg) h_ne).congr_of_eventuallyEq ?_
    filter_upwards [(h_dslope hg).continuousAt.eventually_ne h_ne] with w hw
    obtain rfl | hwz := eq_or_ne w z
    · simp [hz]
    · have h_slope {F : ℂ → ℂ} (hF : F z = 0) : dslope F z w = F w / (w - z) := by
        rw [dslope_of_ne _ hwz, slope_def_field, hF, sub_zero]
      have hgw : g w ≠ 0 := fun h ↦ hw (by rw [h_slope hz, h, zero_div])
      rw [ite_eq_right hgw, Pi.div_apply, h_slope hz, h_slope (h_zero z hz),
        div_div_div_cancel_right₀ (sub_ne_zero.2 hwz)]
  · refine ((hf z).div (hg z) hz).congr_of_eventuallyEq ?_
    filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw using ite_eq_right hw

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

/-- Dividing a theta section `f ∈ D'.thetaSpace` by a scaled twisted translate
`g z = (T_u (L'.translatedTheta t')) (a * z) ∈ D.thetaSpace` when `f` vanishes on the zero locus
of `g` yields a quotient `c ∈ (D' - D).thetaSpace` with `c * g = f`. -/
theorem exists_mul_twistedTranslate_translatedTheta_eq_of_mem_thetaSpace {L L' : PeriodPair}
    {D D' : AppellHumbertData L.lattice} (t' u a : ℂ) {f : ℂ → ℂ} (hf : f ∈ D'.thetaSpace)
    (hg : (fun z : ℂ ↦
      (ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') (a * z)) ∈
        D.thetaSpace)
    (h_zero : ∀ z : ℂ,
      (ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') (a * z) = 0 →
        f z = 0) :
    ∃ c ∈ (D' - D).thetaSpace,
      c * (fun z : ℂ ↦
        (ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') (a * z)) =
        f := by
  set g : ℂ → ℂ := fun z ↦
    (ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') (a * z)
  by_cases hg0 : g = 0
  · exact ⟨0, Submodule.zero_mem _, funext fun z ↦ by
      simp [h_zero z (by simpa [g] using congrFun hg0 z)]⟩
  have hf_diff := AppellHumbertData.differentiable_of_mem_thetaSpace hf
  have hg_diff := AppellHumbertData.differentiable_of_mem_thetaSpace hg
  have h_simple (z : ℂ) (hz : g z = 0) : deriv g z ≠ 0 := by
    by_cases ht' : t' ∈ L'.lattice
    · exact False.elim <| hg0 <| funext fun w ↦ by
        simp [g, L'.translatedTheta_eq_zero_of_mem ht', AppellHumbertData.twistedTranslate_apply]
    by_cases ha : a = 0
    · exact False.elim <| hg0 <| funext fun w ↦ by
        have hconst : g w = g z := by simp [g, ha]
        rw [hconst, hz]
        rfl
    exact L'.deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero ht' u ha hz
  let c : ℂ → ℂ := fun z ↦ if g z = 0 then deriv f z / deriv g z else f z / g z
  have hc_diff : Differentiable ℂ c :=
    differentiable_quot_of_simple_zeros hf_diff hg_diff h_simple h_zero
  have hcg : c * g = f := funext fun z ↦ by
    by_cases hz : g z = 0
    · simp [c, hz, h_zero z hz]
    · simp [c, hz, div_mul_cancel₀ _ hz]
  exact ⟨c, AppellHumbertData.mem_thetaSpace_sub_of_mul_mem_thetaSpace hg hg0 hc_diff
    (hcg.symm ▸ hf), hcg⟩

/-- Any section `f ∈ ((m + 1) • D_θ).thetaSpace` vanishing at `-t` (`t ∉ L.lattice`) factors as
`c * L.translatedTheta t` with `c ∈ (m • D_θ).thetaSpace`. -/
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
  have hg_eq : (fun z : ℂ ↦
      (ZLattice.sigmaSignData L.lattice).twistedTranslate 0 (L.translatedTheta t) (1 * z)) =
      L.translatedTheta t := by
    funext z
    simp [AppellHumbertData.twistedTranslate_apply]
  have h_zero (z : ℂ) (hz : L.translatedTheta t z = 0) : f z = 0 := by
    have hl : z + t ∈ L.lattice := (L.translatedTheta_eq_zero_iff ht).mp hz
    have hlaw := AppellHumbertData.apply_add_of_mem_thetaSpace hf ⟨z + t, hl⟩ (-t)
    have hadd : -t + (z + t) = z := by ring
    simpa [hadd, hf_neg] using hlaw
  obtain ⟨c, hc, hcg⟩ := exists_mul_twistedTranslate_translatedTheta_eq_of_mem_thetaSpace
    (D := Dθ) (D' := (m + 1) • Dθ) t 0 1 hf
    (hg_eq.symm ▸ L.translatedTheta_mem_thetaSpace t)
    (fun z hz ↦ h_zero z (by simpa [AppellHumbertData.twistedTranslate_apply] using hz))
  have hsub : (m + 1) • Dθ - Dθ = m • Dθ := by rw [add_smul, one_smul, add_sub_cancel_right]
  exact ⟨c, hsub ▸ hc, hg_eq ▸ hcg⟩

/-- If `g z = (T_u (L'.translatedTheta t')) (a * z)` lies in `D.thetaSpace` and `f ∈ D.thetaSpace`
vanishes on the zero locus of `g`, then `f = c • g` for some constant `c : ℂ`. -/
theorem exists_eq_const_mul_twistedTranslate_translatedTheta {L L' : PeriodPair}
    {D : AppellHumbertData L.lattice} (t' u a : ℂ) {f : ℂ → ℂ} (hf : f ∈ D.thetaSpace)
    (hg : (fun z : ℂ ↦
      (ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') (a * z)) ∈
        D.thetaSpace)
    (h_zero : ∀ z : ℂ,
      (ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') (a * z) = 0 →
        f z = 0) :
    ∃ c : ℂ, f = c • (fun z : ℂ ↦
      (ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') (a * z)) := by
  obtain ⟨q, hq, hqg⟩ :=
    exists_mul_twistedTranslate_translatedTheta_eq_of_mem_thetaSpace t' u a hf hg h_zero
  rw [sub_self] at hq
  have hconst (z : ℂ) : q z = q 0 := by
    have h := AppellHumbertData.apply_smul_of_riemannForm_nonpos hq 1 (by simp) z
    simpa using h
  refine ⟨q 0, funext fun z ↦ ?_⟩
  rw [← hqg, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hconst z]

end PeriodPair
