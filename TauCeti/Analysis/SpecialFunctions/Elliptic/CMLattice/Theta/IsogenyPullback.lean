/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic

/-!
# Isogeny pullback of CM theta sections

For a lattice `Λ` (`PeriodPair`) with a CM point `t` for `d ≡ 7 mod 8` (`PeriodPair.IsCMPoint`),
the translated theta function `θ = L.translatedTheta t` lies in the theta space of the
Appell–Humbert datum `D_θ = D + ofAddChar (D.riemannChar t)`, where
`D = ZLattice.sigmaSignData L.lattice`.

This file computes the semicharacter of `D_θ` on `Λ` and proves that pulling back a degree-`k`
theta section along a multiplication map `z ↦ a z` carrying `Λ` into `Λ'` with covolume ratio
`‖a‖² area(Λ) = N area(Λ')` produces a degree-`(k * N)` theta section for `D_θ`:

* `PeriodPair.twistedTranslate_comp_mul_of_covolume_eq`: twisted translation commutes with
  pullback `z ↦ g (a * z)` under `‖a‖² area(Λ) = N area(Λ')`.
* `PeriodPair.IsCMPoint.semichar_translatedTheta_cmOmega_mul`: for `d ≡ 7 mod 8` and
  `a ∈ {ω, conj(ω)}`, the semicharacter of `D_θ` equals `1` on `a * l` for every `l ∈ Λ`.
* `PeriodPair.IsCMPoint.exists_int_semichar_translatedTheta_eq_neg_one_zpow`: for `d ≡ 7 mod 8`
  and `l ∈ Λ`, `n = ‖l‖² √d / (2 area(Λ))` is an integer and `χ_θ(l) = (-1) ^ n`.
* `PeriodPair.IsCMPoint.semichar_translatedTheta_mul_of_covolume_eq`: under a CM isogeny of
  degree `N`, `χ'_{θ'}(a * l) = χ_θ(l) ^ N`.
* `PeriodPair.IsCMPoint.comp_mul_mem_thetaSpace_of_covolume_eq`: pulling back a section in
  `(k • D'_{θ'}).thetaSpace` along `z ↦ a * z` yields a section in `((k * N) • D_θ).thetaSpace`.

## Provenance

Adapted from `New.CMLattice.twistedTranslate_comp_isogeny`, `New.CMLattice.multiplier_quadGen_mul`,
`New.CMLattice.multiplier_eq_canonicalMultiplier`,
`New.CMLattice.exists_int_twistedTranslate_theta_eq_neg_one_zpow`,
`New.CMLattice.multiplier_mul_of_isIsogeny`, and `New.CMLattice.comp_mul_mem_sections` in
`grh/src/Lib/CM/Sigma/ThetaSections.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to
`PeriodPair` and `PeriodPair.IsCMPoint`.
-/

public section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace PeriodPair

private theorem form_sigmaSignData_pullback {L L' : PeriodPair} {a : ℂ} {N : ℕ}
    (hcov : ‖a‖ ^ 2 * ZLattice.covolume L.lattice = N * ZLattice.covolume L'.lattice)
    (n : ℕ) (v w : ℂ) :
    ((n * N) • ZLattice.sigmaSignData L.lattice).form v w =
      (n • ZLattice.sigmaSignData L'.lattice).form (a * v) (a * w) := by
  have hA : (ZLattice.covolume L.lattice MeasureTheory.volume : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos L.lattice MeasureTheory.volume).ne'
  have hA' : (ZLattice.covolume L'.lattice MeasureTheory.volume : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos L'.lattice MeasureTheory.volume).ne'
  have hcovC : conj a * a * (ZLattice.covolume L.lattice MeasureTheory.volume : ℂ) =
      (N : ℂ) * (ZLattice.covolume L'.lattice MeasureTheory.volume : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) hcov
    simpa [← Complex.conj_mul'] using h
  simp only [AppellHumbertData.form_nsmul, FunLike.coe_smul, Pi.smul_apply,
    ZLattice.form_sigmaSignData_apply, map_mul]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  field_simp [hA, hA']
  linear_combination -(n : ℂ) * conj v * w * hcovC

/-- Twisted translation commutes with pullback `z ↦ g (a * z)` when
`‖a‖² * covolume L = N * covolume L'`. -/
theorem twistedTranslate_comp_mul_of_covolume_eq {L L' : PeriodPair} {a : ℂ} {N : ℕ}
    (hcov : ‖a‖ ^ 2 * ZLattice.covolume L.lattice = N * ZLattice.covolume L'.lattice)
    (n : ℕ) (g : ℂ → ℂ) (u : ℂ) :
    ((n * N) • ZLattice.sigmaSignData L.lattice).twistedTranslate u (fun z ↦ g (a * z)) =
      fun z ↦ (n • ZLattice.sigmaSignData L'.lattice).twistedTranslate (a * u) g (a * z) := by
  funext z
  simp only [AppellHumbertData.twistedTranslate_apply, form_sigmaSignData_pullback hcov, mul_add]

namespace IsCMPoint

variable {L L' : PeriodPair} {d : ℕ} {t t' : ℂ}

/-- For `d ≡ 7 mod 8` and `a ∈ {ω, conj(ω)}`, the translated-theta semicharacter equals `1` at
`a * l` for every `l ∈ Λ`. -/
theorem semichar_translatedTheta_cmOmega_mul (h : L.IsCMPoint d t) (hd : d % 8 = 7) {a l : ℂ}
    (ha : a = cmOmega d ∨ a = conj (cmOmega d)) (hl : l ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar
        ⟨a * l, by
          rcases ha with rfl | rfl; exacts [h.cmOmega_mul_mem hl, h.conj_cmOmega_mul_mem hl]⟩ =
      1 := by
  set D := ZLattice.sigmaSignData L.lattice
  have hmul {x : ℂ} (hx : x ∈ L.lattice) : a * x ∈ L.lattice := by
    rcases ha with rfl | rfl
    exacts [h.cmOmega_mul_mem hx, h.conj_cmOmega_mul_mem hx]
  have hnorm : a * (1 - a) = 2 * ((d + 1) / 8 : ℕ) := by
    have h8 : (d + 1 : ℂ) = 8 * (((d + 1) / 8 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : d + 1 = 8 * ((d + 1) / 8))
    have hsum := cmOmega_add_conj (d := d)
    have hprod := cmOmega_mul_conj (d := d)
    rcases ha with rfl | rfl
    · linear_combination -cmOmega d * hsum + hprod + h8 / 4
    · linear_combination -conj (cmOmega d) * hsum + hprod + h8 / 4
  have hnotMem : (2 * t + a * l) / 2 ∉ L.lattice := fun hx ↦ by
    have hdiff : (2 * t + a * l) / 2 - a * ((2 * t + a * l) / 2) - ((d + 1) / 8 : ℕ) • l =
        (1 - a) * t := by
      rw [nsmul_eq_mul]
      linear_combination (l / 2) * hnorm
    have h1a : (1 - a) * t ∈ L.lattice :=
      hdiff ▸ sub_mem (sub_mem hx (hmul hx)) (nsmul_mem hl ((d + 1) / 8))
    have hsum := cmOmega_add_conj (d := d)
    rcases ha with rfl | rfl
    · exact h.conj_cmOmega_mul_notMem (by convert h1a using 1; linear_combination t * hsum)
    · exact h.cmOmega_mul_notMem (by convert h1a using 1; linear_combination t * hsum)
  set x : L.lattice := ⟨2 * t, h.two_mul_mem⟩
  set y : L.lattice := ⟨a * l, hmul hl⟩
  have hcoc := D.semichar_add_eq_circleExp_mul x y
  have hsignx : D.semichar x = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    exact ZLattice.sigmaSign_of_div_two_notMem (by simpa [x] using h.notMem)
  have hsignxy : D.semichar (x + y) = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    exact ZLattice.sigmaSign_of_div_two_notMem (by simpa [x, y] using hnotMem)
  have hexp : Circle.exp (π * D.riemannForm x y) = D.riemannChar t y := by
    rw [AppellHumbertData.riemannChar_apply]
    congr 1
    simp only [x, two_mul, map_add, LinearMap.add_apply]
    ring
  rw [hsignx, hsignxy, hexp] at hcoc
  change (D + AppellHumbertData.ofAddChar (D.riemannChar t)).semichar y = 1
  rw [AppellHumbertData.semichar_add, AppellHumbertData.semichar_ofAddChar, Pi.mul_apply]
  apply mul_left_cancel (a := (-1 : Circle))
  rw [mul_one]
  exact (by ac_rfl : (-1 : Circle) * (D.semichar y * D.riemannChar t y) =
    D.riemannChar t y * (-1 : Circle) * D.semichar y).trans hcoc.symm

/-- For `d ≡ 7 mod 8` and `l ∈ Λ`, `n = ‖l‖² * √d / (2 * covolume L)` is an integer and the
translated-theta semicharacter satisfies `χ_θ(l) = (-1) ^ n`. -/
theorem exists_int_semichar_translatedTheta_eq_neg_one_zpow (h : L.IsCMPoint d t)
    (hd : d % 8 = 7) (l : L.lattice) :
    ∃ n : ℤ, (n : ℝ) = ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) / (2 * ZLattice.covolume L.lattice) ∧
      (((ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar l :
          Circle) : ℂ) = (-1 : ℂ) ^ n := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + AppellHumbertData.ofAddChar (D.riemannChar t)
  set l₁ : L.lattice := ⟨cmOmega d * l, h.cmOmega_mul_mem l.property⟩
  set l₂ : L.lattice := ⟨conj (cmOmega d) * l, h.conj_cmOmega_mul_mem l.property⟩
  have hsum : l₁ + l₂ = l := Subtype.ext <| by
    simp only [Submodule.coe_add, l₁, l₂]
    linear_combination (l : ℂ) * cmOmega_add_conj (d := d)
  have hcoc := Dθ.semichar_add_eq_circleExp_mul l₁ l₂
  rw [hsum,
    h.semichar_translatedTheta_cmOmega_mul hd (.inl rfl) l.property,
    h.semichar_translatedTheta_cmOmega_mul hd (.inr rfl) l.property, mul_one, mul_one] at hcoc
  have hEeq : Dθ.riemannForm l₁ l₂ = D.riemannForm l₁ l := by
    have hDθ : Dθ.riemannForm = D.riemannForm := by
      ext u v; simp [Dθ]
    rw [hDθ, ← hsum, Submodule.coe_add, map_add, D.riemannForm_self, zero_add]
  obtain ⟨n, hn⟩ := D.exists_riemannForm_eq_intCast l₁ l
  have hval : (n : ℝ) = ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) / (2 * ZLattice.covolume L.lattice) := by
    rw [← hn, ZLattice.riemannForm_sigmaSignData_apply]
    simp only [l₁, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.im_mul_ofReal,
      im_cmOmega]
    ring
  refine ⟨n, hval, ?_⟩
  rw [hcoc, hEeq, hn, Circle.coe_exp]
  push_cast
  rw [show (π : ℂ) * (n : ℂ) * I = (n : ℂ) * (π * I) by ring, exp_intCast_mul, exp_pi_mul_I]

/-- Under a CM isogeny `a : ℂ` of degree `N` between two CM points for `d ≡ 7 mod 8`, the
translated-theta semicharacters satisfy `χ'_{θ'}(a * l) = χ_θ(l) ^ N`. -/
theorem semichar_translatedTheta_mul_of_covolume_eq (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hd : d % 8 = 7) {a : ℂ} {N : ℕ} (hmap : ∀ l ∈ L.lattice, a * l ∈ L'.lattice)
    (hcov : ‖a‖ ^ 2 * ZLattice.covolume L.lattice = N * ZLattice.covolume L'.lattice)
    (l : L.lattice) :
    (ZLattice.sigmaSignData L'.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L'.lattice).riemannChar t')).semichar
        ⟨a * l, hmap l l.property⟩ =
      ((ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar
          l) ^ N := by
  obtain ⟨n, hn, hχ⟩ := h.exists_int_semichar_translatedTheta_eq_neg_one_zpow hd l
  obtain ⟨n', hn', hχ'⟩ :=
    h'.exists_int_semichar_translatedTheta_eq_neg_one_zpow hd ⟨a * l, hmap l l.property⟩
  have hA : ZLattice.covolume L.lattice MeasureTheory.volume ≠ 0 :=
    (ZLattice.covolume_pos L.lattice MeasureTheory.volume).ne'
  have hA' : ZLattice.covolume L'.lattice MeasureTheory.volume ≠ 0 :=
    (ZLattice.covolume_pos L'.lattice MeasureTheory.volume).ne'
  have hexp : (n' : ℝ) = n * N := by
    rw [hn, hn']
    simp only [norm_mul, mul_pow]
    field_simp [hA, hA']
    linear_combination ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) * hcov
  have hneq : n' = n * N := by exact_mod_cast hexp
  apply Subtype.ext
  rw [hχ', Circle.coe_pow, hχ, hneq, zpow_mul, zpow_natCast]

/-- Pulling back a degree-`k` theta section for `L'` along a CM isogeny `z ↦ a * z` of degree `N`
yields a degree-`(k * N)` theta section for `L`. -/
theorem comp_mul_mem_thetaSpace_of_covolume_eq (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hd : d % 8 = 7) {a : ℂ} {N k : ℕ} (hmap : ∀ l ∈ L.lattice, a * l ∈ L'.lattice)
    (hcov : ‖a‖ ^ 2 * ZLattice.covolume L.lattice = N * ZLattice.covolume L'.lattice)
    {g : ℂ → ℂ}
    (hg : g ∈ (k • (ZLattice.sigmaSignData L'.lattice +
      AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace) :
    (fun z : ℂ ↦ g (a * z)) ∈
      ((k * N) • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  set Dθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  set Dθ' := ZLattice.sigmaSignData L'.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L'.lattice).riemannChar t')
  have hg_diff := AppellHumbertData.differentiable_of_mem_thetaSpace hg
  refine (AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨by fun_prop, fun l z ↦ ?_⟩
  have hlaw := AppellHumbertData.apply_add_of_mem_thetaSpace hg ⟨a * l, hmap l l.property⟩ (a * z)
  have hsem := h.semichar_translatedTheta_mul_of_covolume_eq h' hd hmap hcov l
  have hform (v w : ℂ) :
      ((k * N) • Dθ).form v w = (k • Dθ').form (a * v) (a * w) := by
    have hDθ : Dθ.form = (ZLattice.sigmaSignData L.lattice).form := by simp [Dθ]
    have hDθ' : Dθ'.form = (ZLattice.sigmaSignData L'.lattice).form := by simp [Dθ']
    simpa only [AppellHumbertData.form_nsmul, hDθ, hDθ'] using
      form_sigmaSignData_pullback hcov k v w
  rw [mul_add, hlaw]
  congr 1
  simp only [AppellHumbertData.factor_def, AppellHumbertData.semichar_nsmul, Pi.pow_apply, hform]
  rw [hsem, ← pow_mul, mul_comm N k]

end IsCMPoint

end PeriodPair
