/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Proportional
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import TauCeti.Analysis.Complex.AppellHumbert.LatticeSigma

/-!
# Dividing theta sections along zeros of translated theta functions

For a period pair `L` (`PeriodPair`) and `t ∉ L.lattice`, the translated theta function
`L.translatedTheta t` has simple zeros on `-t + L.lattice`
(`PeriodPair.analyticOrderAt_translatedTheta`). Consequently, for any `a ≠ 0` and `u : ℂ`, every
zero of the scaled twisted translate `z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple,
supplying the simple-zero hypothesis `h_simple` of
`TauCeti.AppellHumbertData.exists_mul_eq_of_mem_thetaSpace` and
`TauCeti.AppellHumbertData.exists_eq_smul_of_mem_thetaSpace` (when the scaled twisted translate
lies in a theta space).

Write `D_θ = ZLattice.sigmaSignData L.lattice +
AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)` for the
Appell–Humbert data whose theta space contains `L.translatedTheta t`
(`PeriodPair.translatedTheta_mem_thetaSpace`).

* `PeriodPair.deriv_translatedTheta_ne_zero`: `deriv (L.translatedTheta t) z ≠ 0` whenever
  `t ∉ L.lattice` and `z + t ∈ L.lattice`.
* `PeriodPair.deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero`: for `t ∉ L.lattice`,
  `a ≠ 0` and any Appell–Humbert data used for the twist, every zero of
  `z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple.
* `PeriodPair.exists_mul_translatedTheta_eq_of_mem_thetaSpace`: any section `f ∈ D'.thetaSpace`
  vanishing at `-t` factors as `c * L.translatedTheta t` with `c ∈ (D' - D_θ).thetaSpace`.
* `PeriodPair.thetaSpace_eq_span_translatedTheta`: for `t ∉ L.lattice`, `D_θ.thetaSpace` is the
  line spanned by `L.translatedTheta t`, as twisting does not change the dimension of the theta
  space of `ZLattice.sigmaSignData L.lattice`, which is `1`.
* `PeriodPair.eq_apply_zero_smul_translatedTheta_of_mem_thetaSpace`: for `t ∉ L.lattice`, every
  section `g ∈ D_θ.thetaSpace` satisfies `g = g 0 • L.translatedTheta t`.
* `PeriodPair.finrank_thetaSpace_nsmul_translatedTheta`: for `m ≠ 0`, the degree-`m` theta space
  `(m • D_θ).thetaSpace` has dimension `m`.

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

/-- For `t ∉ L.lattice`, `a ≠ 0` and any Appell–Humbert data `D` (on any lattice), every zero
of the scaled twisted translate `z ↦ (T_u (L.translatedTheta t)) (a * z)` is simple. -/
theorem deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) {M : Submodule ℤ ℂ} (D : AppellHumbertData M) (u : ℂ) {a z : ℂ}
    (ha : a ≠ 0) (hz : D.twistedTranslate u (L.translatedTheta t) (a * z) = 0) :
    deriv (fun w : ℂ ↦ D.twistedTranslate u (L.translatedTheta t) (a * w)) z ≠ 0 := by
  have hθ : L.translatedTheta t (a * z + u) = 0 := by
    simpa [AppellHumbertData.twistedTranslate_apply, exp_ne_zero] using hz
  exact D.deriv_twistedTranslate_comp_mul_ne_zero u ha hz
    (L.deriv_translatedTheta_ne_zero ht ((L.translatedTheta_eq_zero_iff ht).mp hθ))

/-- Any section `f ∈ D'.thetaSpace` vanishing at `-t` (`t ∉ L.lattice`) factors as
`c * L.translatedTheta t` with `c ∈ (D' - D_θ).thetaSpace`, where
`D_θ = ZLattice.sigmaSignData L.lattice +
AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)` is the
Appell–Humbert data whose theta space contains `L.translatedTheta t`. For
`D' = (m + 1) • D_θ`, `D' - D_θ = m • D_θ` by `add_smul`, `one_smul` and
`add_sub_cancel_right`. -/
theorem exists_mul_translatedTheta_eq_of_mem_thetaSpace (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) {D' : AppellHumbertData L.lattice} {f : ℂ → ℂ}
    (hf : f ∈ D'.thetaSpace) (hf_neg : f (-t) = 0) :
    ∃ c ∈ (D' - (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace,
      c * L.translatedTheta t = f := by
  have h_zero (z : ℂ) (hz : L.translatedTheta t z = 0) : f z = 0 := by
    have hl : z + t ∈ L.lattice := (L.translatedTheta_eq_zero_iff ht).mp hz
    have hlaw := AppellHumbertData.apply_add_of_mem_thetaSpace hf ⟨z + t, hl⟩ (-t)
    have hadd : -t + (z + t) = z := by ring
    simpa [hadd, hf_neg] using hlaw
  exact AppellHumbertData.exists_mul_eq_of_mem_thetaSpace hf
    (L.translatedTheta_mem_thetaSpace t)
    (fun z hz ↦ L.deriv_translatedTheta_ne_zero ht ((L.translatedTheta_eq_zero_iff ht).mp hz))
    h_zero

/-- For `t ∉ Λ`, the theta space of degree one of `θ = L.translatedTheta t` is the line `ℂ θ`. -/
theorem thetaSpace_eq_span_translatedTheta (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) :
    (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t)).thetaSpace = ℂ ∙ L.translatedTheta t := by
  refine eq_span_singleton_of_mem_of_finrank_eq_one
    (((ZLattice.isPositive_sigmaSignData L.lattice).finrank_thetaSpace_add_ofAddChar _).trans
      (ZLattice.finrank_thetaSpace_sigmaSignData L.lattice))
    (L.translatedTheta_mem_thetaSpace t) fun hθ ↦ ?_
  -- `θ (0) = 1`, while `θ = 0` would force `0 + t ∈ Λ`
  have h0 : L.translatedTheta t 0 = 0 := by rw [hθ, Pi.zero_apply]
  exact ht (by simpa using (L.translatedTheta_eq_zero_iff ht).mp h0)

/-- For `t ∉ L.lattice`, every section `g` in the degree-one theta space of `L.translatedTheta t`
is determined by its value at `0`: `g = g 0 • L.translatedTheta t`. -/
theorem eq_apply_zero_smul_translatedTheta_of_mem_thetaSpace (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) {g : ℂ → ℂ}
    (hg : g ∈ (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t)).thetaSpace) :
    g = g 0 • L.translatedTheta t := by
  rw [L.thetaSpace_eq_span_translatedTheta ht, Submodule.mem_span_singleton] at hg
  obtain ⟨c, rfl⟩ := hg
  simp [L.translatedTheta_zero ht]

/-- For any `m ≠ 0`, the degree-`m` theta space of `L.translatedTheta t` has dimension `m`. -/
theorem finrank_thetaSpace_nsmul_translatedTheta (L : PeriodPair) (t : ℂ) {m : ℕ} (hm : m ≠ 0) :
    Module.finrank ℂ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace = m := by
  rw [smul_add, ← AppellHumbertData.ofAddChar_pow]
  refine (((ZLattice.isPositive_sigmaSignData L.lattice).nsmul
    hm).finrank_thetaSpace_add_ofAddChar _).trans ?_
  rw [ZLattice.sigmaSignData_def]
  exact ZLattice.finrank_thetaSpace_nsmul_appellHumbertData _ hm

end PeriodPair
