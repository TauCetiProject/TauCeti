/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic

/-!
# Twisted-translate congruences and integer dilations of `PeriodPair.translatedTheta`

For a period pair `L` (`PeriodPair`) and `t : ℂ`, write `θ := L.translatedTheta t`,
`T_u := (ZLattice.sigmaSignData L.lattice).twistedTranslate u`, and
`D_θ := ZLattice.sigmaSignData L.lattice +`
`AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)`.
This file establishes the zero-value, congruence-invariance, and integer-dilation properties of
`T_u θ` used in complex multiplication for translates of `θ` (the half-period hypothesis
`2 * t ∈ L.lattice` is assumed only where the individual results state it):

* `PeriodPair.twistedTranslate_translatedTheta_add_self_apply_zero`:
  if `t ∉ L.lattice`, `2 * t ∈ L.lattice`, and `θ u = 0`, then `(T_{u + u} θ) 0 = -1`.
* `PeriodPair.twistedTranslate_translatedTheta_add_two_mul`:
  if `2 * t ∈ L.lattice`, `N * u ∈ L.lattice`, and `l ∈ L.lattice`, then
  `T_{u + 2 * N * l} θ = T_u θ`.
* `PeriodPair.twistedTranslate_translatedTheta_eq_of_sub_eq_two_mul`:
  invariance `T_{u'} θ = T_u θ` whenever `2 * t ∈ L.lattice`, `N * u ∈ L.lattice`,
  `l ∈ L.lattice`, and `u' - u = 2 * N * l`.
* `PeriodPair.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace`:
  if `2 * t ∈ L.lattice` and `n * u ∈ L.lattice` (`n : ℤ`), then `z ↦ (T_u θ) (n * z)` lies in
  `(n.natAbs ^ 2 • D_θ).thetaSpace`.
* `PeriodPair.twistedTranslate_translatedTheta_apply_intCast_mul_eq_zero_iff`:
  for `t ∉ L.lattice`, `(T_u θ) (n * z) = 0 ↔ n * z + u + t ∈ L.lattice`.

## Provenance

Adapted from `New.CMLattice.twistedTranslate_add_self_apply_zero`,
`New.CMLattice.twistedTranslate_theta_add_two_mul`,
`New.CMLattice.twistedTranslate_theta_eq_of_isIntegral`, and
`New.CMLattice.twistedTranslate_theta_comp_intCast_mul_mem` in
`grh/src/Lib/CM/ConjugateCurve.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to
`PeriodPair`.
-/

public section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace PeriodPair

/-- If `t ∉ L.lattice`, `2 * t ∈ L.lattice`, and `L.translatedTheta t u = 0`, then the twisted
translate of `L.translatedTheta t` by `u + u` takes the value `-1` at `0`. -/
theorem twistedTranslate_translatedTheta_add_self_apply_zero (L : PeriodPair) {t u : ℂ}
    (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (hu : L.translatedTheta t u = 0) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate (u + u) (L.translatedTheta t) 0 = -1 := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + AppellHumbertData.ofAddChar (D.riemannChar t)
  have hadd : u + t ∈ L.lattice := (L.translatedTheta_eq_zero_iff ht).mp hu
  have h2u : u + u ∈ L.lattice := by
    convert sub_mem (add_mem hadd hadd) h2t using 1
    ring
  set l : L.lattice := ⟨u + u, h2u⟩
  have hlaw := AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) l
  have h0 : D.twistedTranslate (u + u) (L.translatedTheta t) 0 = (Dθ.semichar l : ℂ) := by
    have htw := congrFun (LinearMap.congr_fun
      (L.sigmaSignData_twistedTranslate_eq_add_riemannChar t (l : ℂ)) (L.translatedTheta t)) 0
    have hl0 := congrFun hlaw 0
    simpa only [l, Pi.smul_apply, smul_eq_mul, L.translatedTheta_zero ht, mul_one] using
      htw.trans hl0
  have hsig : D.semichar l = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    refine ZLattice.sigmaSign_of_div_two_notMem fun hm ↦ ht ?_
    have hsub : t = (u + t) - (u + u) / 2 := by ring
    exact hsub ▸ sub_mem hadd (by simpa [l] using hm)
  have hrc : D.riemannChar t l = 1 := by
    have hlu : (l : ℂ) = (2 : ℝ) • (u + t) - (2 : ℝ) • t := by
      simp [l, Complex.real_smul]; ring
    have h2t' : (2 : ℂ) * t = (2 : ℝ) • t := by simp [Complex.real_smul]
    have hE : D.riemannForm t l = D.riemannForm (2 * t) (u + t) := by
      rw [hlu, h2t', map_sub, map_smul, map_smul, D.riemannForm_self, smul_zero, sub_zero,
        map_smul, LinearMap.smul_apply]
    rw [AppellHumbertData.riemannChar_apply, hE]
    exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨2 * t, h2t⟩ ⟨u + t, hadd⟩
  calc D.twistedTranslate (u + u) (L.translatedTheta t) 0
      = (Dθ.semichar l : ℂ) := h0
    _ = -1 := by simp [Dθ, hsig, hrc]

/-- If `2 * t ∈ L.lattice`, `N * u ∈ L.lattice`, and `l ∈ L.lattice`, then shifting the twisted
translate of `L.translatedTheta t` by `2 * N * l` leaves it unchanged. -/
theorem twistedTranslate_translatedTheta_add_two_mul (L : PeriodPair) {t u l : ℂ} {N : ℕ}
    (h2t : 2 * t ∈ L.lattice) (hu : (N : ℂ) * u ∈ L.lattice) (hl : l ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate (u + 2 * N * l) (L.translatedTheta t) =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) := by
  have hNu : N • u ∈ L.lattice := by simpa [nsmul_eq_mul] using hu
  have hmul : u + 2 * (N : ℂ) * l = u + (2 * N) • l := by simp [nsmul_eq_mul, mul_assoc]
  rw [L.sigmaSignData_twistedTranslate_eq_add_riemannChar t,
    L.sigmaSignData_twistedTranslate_eq_add_riemannChar t, hmul]
  exact AppellHumbertData.twistedTranslate_add_two_mul_nsmul_of_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) (L.semichar_translatedTheta_sq_eq_one h2t) hNu ⟨l, hl⟩

/-- Invariance of twisted translates of `L.translatedTheta t` under congruences `u' - u = 2 * N * l`
when `2 * t ∈ L.lattice`, `N * u ∈ L.lattice`, and `l ∈ L.lattice`. -/
theorem twistedTranslate_translatedTheta_eq_of_sub_eq_two_mul (L : PeriodPair) {t u u' l : ℂ}
    {N : ℕ} (h2t : 2 * t ∈ L.lattice) (hu : (N : ℂ) * u ∈ L.lattice) (hl : l ∈ L.lattice)
    (hsub : u' - u = 2 * N * l) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate u' (L.translatedTheta t) =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) := by
  have hu' : u' = u + 2 * N * l := eq_add_of_sub_eq' hsub
  rw [hu', L.twistedTranslate_translatedTheta_add_two_mul h2t hu hl]

/-- For a half-period `t` (`2 * t ∈ L.lattice`) and `n : ℤ` with `n * u ∈ L.lattice`, the dilated
twisted translate `z ↦ (T_u (L.translatedTheta t)) (n * z)` lies in
`(n.natAbs ^ 2 • D_θ).thetaSpace`, where `D_θ = ZLattice.sigmaSignData L.lattice +`
`AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)`. -/
theorem twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace (L : PeriodPair) {t u : ℂ}
    (h2t : 2 * t ∈ L.lattice) {n : ℤ} (hu : (n : ℂ) * u ∈ L.lattice) :
    (fun z : ℂ ↦
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (n * z)) ∈
      (n.natAbs ^ 2 • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  have hnu : n • u ∈ L.lattice := by simpa [zsmul_eq_mul] using hu
  set Dθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  have hfun : (fun z : ℂ ↦
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (n * z)) =
      fun z : ℂ ↦ Dθ.twistedTranslate u (L.translatedTheta t) (n • z) := by
    ext z
    rw [L.sigmaSignData_twistedTranslate_eq_add_riemannChar t, zsmul_eq_mul]
  rw [hfun]
  exact AppellHumbertData.twistedTranslate_comp_zsmul_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) (L.semichar_translatedTheta_sq_eq_one h2t) hnu

/-- For `t ∉ L.lattice`, the dilated twisted translate `(T_u (L.translatedTheta t)) (n * z)`
vanishes if and only if `n * z + u + t ∈ L.lattice`. -/
theorem twistedTranslate_translatedTheta_apply_intCast_mul_eq_zero_iff (L : PeriodPair) {t u : ℂ}
    (ht : t ∉ L.lattice) (n : ℤ) (z : ℂ) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (n * z) = 0 ↔
      (n : ℂ) * z + u + t ∈ L.lattice := by
  simp [AppellHumbertData.twistedTranslate_apply, exp_ne_zero, L.translatedTheta_eq_zero_iff ht]

end PeriodPair
