/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic

/-!
# Twisted-translate congruences and integer dilations of `PeriodPair.translatedTheta`

For a period pair `L` (`PeriodPair`) and a half-period `t` (`2 * t ∈ L.lattice`), this file
establishes the reflection, congruence, and integer-dilation properties of twisted translates
`T_u (L.translatedTheta t)` used in complex multiplication for translates of `θ`:

* `PeriodPair.twistedTranslate_translatedTheta_add_self_apply_neg`:
  `(T_{u + u} θ) (-u) = θ u`.
* `PeriodPair.twistedTranslate_translatedTheta_add_self_apply_zero`:
  if `t ∉ L.lattice`, `2 * t ∈ L.lattice`, and `θ u = 0`, then `(T_{u + u} θ) 0 = -1`.
* `PeriodPair.twistedTranslate_translatedTheta_add_two_mul`:
  if `2 * t ∈ L.lattice`, `N * u ∈ L.lattice`, and `l ∈ L.lattice`, then
  `T_{u + 2 * N * l} θ = T_u θ`.
* `PeriodPair.twistedTranslate_translatedTheta_eq_of_sub_eq_two_mul`:
  invariance `T_{u'} θ = T_u θ` whenever `u' - u = 2 * N * l` with `N * u ∈ L.lattice` and
  `l ∈ L.lattice`.
* `PeriodPair.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace`:
  if `2 * t ∈ L.lattice` and `n * u ∈ L.lattice` (`n : ℤ`), then `z ↦ (T_u θ) (n * z)` lies in
  `(n.natAbs ^ 2 • D_θ).thetaSpace`.
* `PeriodPair.twistedTranslate_translatedTheta_comp_intCast_mul_eq_zero_iff`:
  for `t ∉ L.lattice`, `(T_u θ) (n * z) = 0 ↔ n * z + u + t ∈ L.lattice`.

## Provenance

Adapted from `New.CMLattice.twistedTranslate_add_self_apply_neg`,
`New.CMLattice.twistedTranslate_add_self_apply_zero`,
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

/-- For an Appell–Humbert datum `D` with `D.semichar l ^ 2 = 1`, `D.semichar (n • l)` equals
`D.semichar l ^ (n.natAbs ^ 2)` for every integer `n`. -/
private theorem semichar_zsmul_eq_pow_natAbs_sq {L : PeriodPair}
    (D : AppellHumbertData L.lattice) (l : L.lattice) (hsq : D.semichar l ^ 2 = 1) (n : ℤ) :
    D.semichar (n • l) = D.semichar l ^ (n.natAbs ^ 2) := by
  have hrec : ∀ k : ℕ, D.semichar (k • l) = D.semichar l ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ((k • l : L.lattice) : ℂ) = (k : ℝ) • (l : ℂ) := by
        simp [Complex.real_smul]
      rw [succ_nsmul, D.semichar_add_eq_circleExp_mul, hk, map_smul, LinearMap.smul_apply,
        D.riemannForm_self, smul_zero, mul_zero, Circle.exp_zero, one_mul, ih, pow_succ]
  have hneg (x : L.lattice) : D.semichar (-x) = (D.semichar x)⁻¹ := by
    have h0 : D.semichar 0 = 1 := by simp
    have hc := D.semichar_add_eq_circleExp_mul (-x) x
    rw [neg_add_cancel, h0, Submodule.coe_neg, map_neg,
      LinearMap.neg_apply, D.riemannForm_self, neg_zero, mul_zero, Circle.exp_zero, one_mul] at hc
    exact eq_inv_of_mul_eq_one_left hc.symm
  have hzpow : D.semichar (n • l) = D.semichar l ^ n := by
    cases n with
    | ofNat k => simpa using hrec k
    | negSucc k => rw [negSucc_zsmul, hneg, hrec (k + 1), zpow_negSucc]
  rw [hzpow]
  have hpar : Even (((n.natAbs ^ 2 : ℕ) : ℤ) - n) := by
    rw [Nat.cast_pow, Int.natAbs_sq]
    exact Int.even_sub.mpr (by simp [Int.even_pow])
  obtain ⟨r, hr⟩ := hpar
  have heq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n + 2 * r := by linarith
  rw [← zpow_natCast, heq, zpow_add, zpow_mul, zpow_two, ← sq, hsq, one_zpow, mul_one]

/-- At a half-period `2 * t ∈ L.lattice`, the translated-theta semicharacter takes values in
`{±1}`, i.e. its square is `1`. -/
private theorem semichar_translatedTheta_sq_eq_one (L : PeriodPair) {t : ℂ}
    (h2t : 2 * t ∈ L.lattice) (l : L.lattice) :
    (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar l ^
        2 =
      1 := by
  set D := ZLattice.sigmaSignData L.lattice
  have hsig2 : D.semichar l ^ 2 = 1 := by
    rw [ZLattice.semichar_sigmaSignData, sq]
    by_cases hdiv : (l : ℂ) / 2 ∈ L.lattice
    · simp [ZLattice.sigmaSign_of_div_two_mem hdiv]
    · simp [ZLattice.sigmaSign_of_div_two_notMem hdiv]
  have hrc2 : D.riemannChar t l ^ 2 = 1 := by
    rw [AppellHumbertData.riemannChar_apply, sq, ← Circle.exp_add]
    have h2t' : (2 : ℂ) * t = (2 : ℝ) • t := by simp [Complex.real_smul]
    have hE : 2 * π * D.riemannForm t l + 2 * π * D.riemannForm t l =
        2 * π * D.riemannForm (2 * t) l := by
      rw [h2t', map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hE]
    exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨2 * t, h2t⟩ l
  simp only [AppellHumbertData.semichar_add, AppellHumbertData.semichar_ofAddChar,
    Pi.mul_apply, mul_pow, hsig2, hrc2, one_mul]

/-- The twisted translate of `L.translatedTheta t` by `u + u` takes the value
`L.translatedTheta t u` at `-u`. -/
theorem twistedTranslate_translatedTheta_add_self_apply_neg (L : PeriodPair) (t u : ℂ) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate (u + u) (L.translatedTheta t) (-u) =
      L.translatedTheta t u := by
  simp only [AppellHumbertData.twistedTranslate_apply, neg_add_cancel_left]
  have h0 : -(((ZLattice.sigmaSignData L.lattice).form (u + u)) (-u) +
      ((ZLattice.sigmaSignData L.lattice).form (u + u)) (u + u) / 2) = 0 := by
    simp only [map_add, map_neg, add_apply]
    ring
  rw [h0, exp_zero, one_mul]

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
  have htw : D.twistedTranslate (l : ℂ) (L.translatedTheta t) =
      Dθ.twistedTranslate (l : ℂ) (L.translatedTheta t) :=
    LinearMap.congr_fun (D.twistedTranslate_eq_of_form_eq
      (AppellHumbertData.form_add_ofAddChar D (D.riemannChar t)).symm (l : ℂ)) _
  have hlaw := AppellHumbertData.twistedTranslate_add_eq_smul_of_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) 0 l
  simp only [zero_add, map_zero, LinearMap.zero_apply, mul_zero, Complex.ofReal_zero, exp_zero,
    one_mul] at hlaw
  have h0 := congrFun (htw.trans hlaw) 0
  simp only [Pi.smul_apply, smul_eq_mul, AppellHumbertData.twistedTranslate_zero,
    L.translatedTheta_zero ht, mul_one] at h0
  have hsig : D.semichar l = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    refine ZLattice.sigmaSign_of_div_two_notMem fun hm ↦ ht ?_
    have hsub : t = (u + t) - (u + u) / 2 := by ring
    exact hsub ▸ sub_mem hadd (by simpa [l] using hm)
  have hrc : D.riemannChar t l = 1 := by
    rw [AppellHumbertData.riemannChar_apply]
    have hE : D.riemannForm t l = D.riemannForm (2 * t) (u + t) := by
      have hlu : (l : ℂ) = (2 : ℝ) • (u + t) - (2 : ℝ) • t := by
        simp [l, Complex.real_smul]; ring
      have h2t' : (2 : ℂ) * t = (2 : ℝ) • t := by simp [Complex.real_smul]
      rw [hlu, h2t', map_sub, map_smul, map_smul, D.riemannForm_self, smul_zero, sub_zero,
        map_smul, LinearMap.smul_apply]
    rw [hE]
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
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + AppellHumbertData.ofAddChar (D.riemannChar t)
  have hNl : (N : ℂ) * l ∈ L.lattice := by simpa [nsmul_eq_mul] using nsmul_mem hl N
  have hper : 2 * (N : ℂ) * l ∈ L.lattice := by
    convert add_mem hNl hNl using 1; ring
  set m : L.lattice := ⟨2 * N * l, hper⟩
  have htw (v : ℂ) : D.twistedTranslate v (L.translatedTheta t) =
      Dθ.twistedTranslate v (L.translatedTheta t) :=
    LinearMap.congr_fun (D.twistedTranslate_eq_of_form_eq
      (AppellHumbertData.form_add_ofAddChar D (D.riemannChar t)).symm v) _
  have hlaw := AppellHumbertData.twistedTranslate_add_eq_smul_of_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) u m
  have hsig : D.semichar m = 1 := by
    rw [ZLattice.semichar_sigmaSignData]
    exact ZLattice.sigmaSign_of_div_two_mem (by simpa [m, mul_assoc] using hNl)
  have hrc : D.riemannChar t m = 1 := by
    rw [AppellHumbertData.riemannChar_apply]
    have hE : D.riemannForm t m = D.riemannForm (2 * t) ((N : ℂ) * l) := by
      have hm : (m : ℂ) = (2 : ℝ) • ((N : ℂ) * l) := by simp [m, Complex.real_smul, mul_assoc]
      have h2t' : (2 : ℂ) * t = (2 : ℝ) • t := by simp [Complex.real_smul]
      rw [hm, h2t', map_smul, map_smul, LinearMap.smul_apply]
    rw [hE]
    exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨2 * t, h2t⟩ ⟨N * l, hNl⟩
  have hphase : exp ((π : ℂ) * I * (Dθ.riemannForm u m : ℂ)) = 1 := by
    have hDθ : Dθ.riemannForm = D.riemannForm := by ext x y; simp [Dθ]
    have hE : D.riemannForm u m = 2 * D.riemannForm ((N : ℂ) * u) l := by
      have hm : (m : ℂ) = (2 * N : ℝ) • l := by simp [m, Complex.real_smul, mul_assoc]
      have hNu : (N : ℂ) * u = (N : ℝ) • u := by simp [Complex.real_smul]
      rw [hm, hNu, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨k, hk⟩ := D.exists_riemannForm_eq_intCast ⟨N * u, hu⟩ ⟨l, hl⟩
    rw [hDθ, hE, hk, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  have hadd : u + 2 * (N : ℂ) * l = u + (m : ℂ) := by simp [m]
  have hsem : Dθ.semichar m = 1 := by
    simp only [Dθ, AppellHumbertData.semichar_add, AppellHumbertData.semichar_ofAddChar,
      Pi.mul_apply, hsig, hrc, mul_one]
  have hlaw' : Dθ.twistedTranslate (u + m) (L.translatedTheta t) =
      (exp ((π : ℂ) * I * (Dθ.riemannForm u m : ℂ)) * (Dθ.semichar m : ℂ)) •
        Dθ.twistedTranslate u (L.translatedTheta t) := hlaw
  rw [htw, htw, hadd, hlaw', hphase, hsem, Circle.coe_one, mul_one, one_smul]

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
`(n.natAbs ^ 2 • D_θ).thetaSpace`. -/
theorem twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace (L : PeriodPair) {t u : ℂ}
    (h2t : 2 * t ∈ L.lattice) {n : ℤ} (hu : (n : ℂ) * u ∈ L.lattice) :
    (fun z : ℂ ↦
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (n * z)) ∈
      (n.natAbs ^ 2 • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + AppellHumbertData.ofAddChar (D.riemannChar t)
  set Dtu := Dθ + AppellHumbertData.ofAddChar (Dθ.riemannChar u)
  have htw : D.twistedTranslate u (L.translatedTheta t) =
      Dθ.twistedTranslate u (L.translatedTheta t) :=
    LinearMap.congr_fun (D.twistedTranslate_eq_of_form_eq
      (AppellHumbertData.form_add_ofAddChar D (D.riemannChar t)).symm u) _
  have hmem : D.twistedTranslate u (L.translatedTheta t) ∈ Dtu.thetaSpace :=
    htw.symm ▸ AppellHumbertData.twistedTranslate_mem_thetaSpace
      (L.translatedTheta_mem_thetaSpace t) u
  have hdiff := AppellHumbertData.differentiable_of_mem_thetaSpace hmem
  refine (AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨by fun_prop, fun l z ↦ ?_⟩
  have hnl : (n : ℂ) * l ∈ L.lattice := by simpa [zsmul_eq_mul] using zsmul_mem l.property n
  have hlaw := AppellHumbertData.apply_add_of_mem_thetaSpace hmem ⟨n * l, hnl⟩ (n * z)
  rw [mul_add, hlaw]
  congr 1
  have hform (v w : ℂ) : (n.natAbs ^ 2 • Dθ).form v w = Dtu.form (n * v) (n * w) := by
    have hDθ : Dθ.form = D.form := by simp [Dθ]
    have hDtu : Dtu.form = D.form := by simp [Dtu, hDθ]
    have hD : D.form (n * v) (n * w) = (n : ℂ) ^ 2 * D.form v w := by
      simp only [D, ZLattice.form_sigmaSignData_apply, map_mul, map_intCast]; ring
    have hsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
      rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    simp only [AppellHumbertData.form_nsmul, hDθ, hDtu, FunLike.coe_smul, Pi.smul_apply, hD]
    simp only [nsmul_eq_mul, hsq]
  have hrcu : Dθ.riemannChar u ⟨n * l, hnl⟩ = 1 := by
    rw [AppellHumbertData.riemannChar_apply]
    have hDθ : Dθ.riemannForm = D.riemannForm := by ext x y; simp [Dθ]
    have hE : D.riemannForm u (n * l) = D.riemannForm (n * u) l := by
      have hn (x : ℂ) : (n : ℂ) * x = (n : ℝ) • x := by simp [Complex.real_smul]
      rw [hn, hn, map_smul, map_smul, LinearMap.smul_apply]
    rw [hDθ, hE]
    exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨n * u, hu⟩ l
  have hzn : (⟨n * l, hnl⟩ : L.lattice) = n • l := Subtype.ext (by simp [zsmul_eq_mul])
  have hsem : Dθ.semichar ⟨n * l, hnl⟩ = Dθ.semichar l ^ (n.natAbs ^ 2) :=
    hzn ▸ semichar_zsmul_eq_pow_natAbs_sq Dθ l (L.semichar_translatedTheta_sq_eq_one h2t l) n
  simp only [AppellHumbertData.factor_def, AppellHumbertData.semichar_nsmul, Pi.pow_apply, hform]
  simp [Dtu, hrcu, hsem]

/-- For `t ∉ L.lattice`, the dilated twisted translate `z ↦ (T_u (L.translatedTheta t)) (n * z)`
vanishes at `z` if and only if `n * z + u + t ∈ L.lattice`. -/
theorem twistedTranslate_translatedTheta_comp_intCast_mul_eq_zero_iff (L : PeriodPair) {t u : ℂ}
    (ht : t ∉ L.lattice) (n : ℤ) (z : ℂ) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) (n * z) = 0 ↔
      (n : ℂ) * z + u + t ∈ L.lattice := by
  simp [AppellHumbertData.twistedTranslate_apply, exp_ne_zero, L.translatedTheta_eq_zero_iff ht]

end PeriodPair
