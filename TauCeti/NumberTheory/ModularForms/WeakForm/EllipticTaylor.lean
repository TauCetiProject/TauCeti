/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.TwistedDescent
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Elliptic Taylor support of weak modular forms

For an elliptic point `z`, the modified local expansion of a weight-`k` form is

`(1 - w) ^ (-k) * f ((z - conj z * w) / (1 - w))`.

Unlike ordinary higher derivatives of a modular form, this germ transforms by a constant
character under the stabilizer.  Its Taylor coefficients therefore occupy a single congruence
class.  This is the local input behind the elliptic vanishing factors in scalar and
vector-valued modular-form arguments.

## References

* E. Larson and L. Smith, *Congruence Properties of Taylor Coefficients of Modular Forms*,
  arXiv:1406.2999v1, equation (1) and Example 1.4.
* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Proposition 3.4.
-/

public section

open Complex Filter Matrix.SpecialLinearGroup Metric ModularGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups ModularForm Topology

namespace TauCeti

/-- The modified Taylor germ of a function on the upper half-plane at `z`.  On the unit disc,
the argument is the inverse of `UpperHalfPlane.discCoordinate z`. -/
noncomputable def ellipticTaylor (z : ℍ) (k : ℤ) (f : ℍ → ℂ) (w : ℂ) : ℂ :=
  (1 - w) ^ (-k) * f (ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)))

private lemma ellipticInv_I_neg {w : ℂ} (hw_one : w ≠ 1) (_hw_neg_one : w ≠ -1) :
    (((I : ℂ) - conj (I : ℂ) * (-w)) / (1 - (-w))) =
      -1 / (((I : ℂ) - conj (I : ℂ) * w) / (1 - w)) := by
  rw [show conj (I : ℂ) = -Complex.I by simp]
  field_simp
  simp [Complex.I_sq, div_eq_mul_inv]

private lemma ellipticInv_ρ_rotate {w : ℂ} (hw_one : w ≠ 1)
    (_hw_rot : ((ρ : ℂ) + 1) ^ (-2 : ℤ) * w ≠ 1)
    (_hden : (((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w)) + 1 ≠ 0)
    (hrhow : (ρ : ℂ) - w ≠ 0)
    (hpoly : 1 + (ρ : ℂ) - conj (ρ : ℂ) * w - w ≠ 0) :
    (((ρ : ℂ) - conj (ρ : ℂ) * (((ρ : ℂ) + 1) ^ (-2 : ℤ) * w)) /
        (1 - (((ρ : ℂ) + 1) ^ (-2 : ℤ) * w))) =
      -1 / ((((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w)) + 1) := by
  have hconj : conj (ρ : ℂ) = -(ρ : ℂ) - 1 := by
    apply Complex.ext <;> norm_num [ρ]
  have hrot : ((ρ : ℂ) + 1) ^ (-2 : ℤ) = -(ρ : ℂ) - 1 := by
    rw [show ((ρ : ℂ) + 1) ^ (-2 : ℤ) = (((ρ : ℂ) + 1) ^ 2)⁻¹ by norm_num]
    rw [show ((ρ : ℂ) + 1) ^ 2 = (ρ : ℂ) by linear_combination ρ_sq]
    rw [inv_eq_one_div]
    calc
      1 / (ρ : ℂ) = -(-1 / (ρ : ℂ)) := by ring
      _ = -((ρ : ℂ) + 1) := by rw [neg_one_div_ρ]
      _ = -(ρ : ℂ) - 1 := by ring
  field_simp [hw_one, _hw_rot, _hden]
  rw [show ((ρ : ℂ) + 1) ^ 2 = (ρ : ℂ) by linear_combination ρ_sq]
  rw [hconj]
  have hpoly' : 1 + (ρ : ℂ) + (ρ : ℂ) * w ≠ 0 := by
    rw [hconj] at hpoly
    rw [show 1 + (ρ : ℂ) + (ρ : ℂ) * w =
      1 + (ρ : ℂ) - (-(ρ : ℂ) - 1) * w - w by ring]
    exact hpoly
  have hrho : (ρ : ℂ) ≠ 0 := by
    intro h
    have hs := ρ_sq
    rw [h] at hs
    norm_num at hs
  have hdenom : (ρ : ℂ) - (-(ρ : ℂ) - 1) * w + (1 - w) ≠ 0 := by
    rw [show (ρ : ℂ) - (-(ρ : ℂ) - 1) * w + (1 - w) =
      1 + (ρ : ℂ) + (ρ : ℂ) * w by ring]
    exact hpoly'
  field_simp [hrho, hrhow, hdenom]
  have hcub : (ρ : ℂ) ^ 3 = 1 := by
    calc
      (ρ : ℂ) ^ 3 = (ρ : ℂ) * (ρ : ℂ) ^ 2 := by ring
      _ = 1 := by linear_combination (ρ : ℂ) * ρ_sq - ρ_sq
  ring_nf
  rw [hcub]
  linear_combination (1 + w + w ^ 2) * ρ_sq

private lemma ofComplex_ellipticInv {z : ℍ} {w : ℂ} (hw : ‖w‖ < 1) :
    ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) =
      (discCoordinateHomeomorph z).symm (Complex.UnitDisc.mk w hw) := by
  let τ := (discCoordinateHomeomorph z).symm (Complex.UnitDisc.mk w hw)
  have hτ := congrArg ((↑) : ℍ → ℂ) (ofComplex_apply τ)
  apply UpperHalfPlane.ext
  simpa only [τ, coe_discCoordinateHomeomorph_symm_apply, Complex.UnitDisc.coe_mk] using hτ

private lemma IsWeakForm.apply_S_eq {k : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (τ : ℍ) :
    f (S • τ) = (τ : ℂ) ^ k * f τ := by
  have hslash := congrFun (hf.slash_eq S (by simp)) τ
  rw [ModularForm.SL_slash_apply] at hslash
  have hden :
      denom (toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) S)) τ = (τ : ℂ) := by
    simp [denom, coe_S]
  rw [hden] at hslash
  have hτ0 : (τ : ℂ) ≠ 0 := ne_zero τ
  calc
    f (S • τ) = f (S • τ) * (τ : ℂ) ^ (-k) * (τ : ℂ) ^ k := by
      rw [mul_assoc, zpow_neg_mul_zpow_self k hτ0, mul_one]
    _ = (τ : ℂ) ^ k * f τ := by rw [hslash]; ring

private lemma IsWeakForm.apply_ST_eq {k : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (τ : ℍ) :
    f ((S * T) • τ) = ((τ : ℂ) + 1) ^ k * f τ := by
  have hslash := congrFun (hf.slash_eq (S * T) (by simp)) τ
  rw [ModularForm.SL_slash_apply] at hslash
  have hden :
      denom (toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (S * T))) τ =
        (τ : ℂ) + 1 := by
    norm_num [denom, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hden] at hslash
  have hτp1 : (τ : ℂ) + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have him0 : τ.im = 0 := by simpa using him
    exact τ.im_pos.ne' him0
  calc
    f ((S * T) • τ) = f ((S * T) • τ) * ((τ : ℂ) + 1) ^ (-k) *
        ((τ : ℂ) + 1) ^ k := by
      rw [mul_assoc, zpow_neg_mul_zpow_self k hτp1, mul_one]
    _ = ((τ : ℂ) + 1) ^ k * f τ := by rw [hslash]; ring

private lemma ellipticInv_I_add {w : ℂ} :
    ((I : ℂ) - conj (I : ℂ) * w) / (1 - w) = Complex.I * (1 + w) / (1 - w) := by
  rw [show conj (I : ℂ) = -Complex.I by simp]
  ring

private lemma ellipticInv_ρ_add_one {w : ℂ} (hw_one : w ≠ 1) :
    ((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w) + 1 = ((ρ : ℂ) + 1) *
      (1 - ((ρ : ℂ) + 1) ^ (-2 : ℤ) * w) / (1 - w) := by
  have hconj : conj (ρ : ℂ) = -(ρ : ℂ) - 1 := by
    apply Complex.ext <;> norm_num [ρ]
  rw [hconj]
  have hsq : ((ρ : ℂ) + 1) ^ 2 = (ρ : ℂ) := by linear_combination ρ_sq
  have hrot : ((ρ : ℂ) + 1) ^ (-2 : ℤ) = -(ρ : ℂ) - 1 := by
    rw [show ((ρ : ℂ) + 1) ^ (-2 : ℤ) = (((ρ : ℂ) + 1) ^ 2)⁻¹ by norm_num,
      hsq, inv_eq_one_div]
    calc
      1 / (ρ : ℂ) = -(-1 / (ρ : ℂ)) := by ring
      _ = -((ρ : ℂ) + 1) := by rw [neg_one_div_ρ]
      _ = -(ρ : ℂ) - 1 := by ring
  rw [hrot]
  field_simp [hw_one]
  linear_combination -w * ρ_sq

private lemma ellipticInv_ρ_nondegenerate {w : ℂ} (hw : ‖w‖ < 1) :
    w ≠ 1 ∧ ‖((ρ : ℂ) + 1) ^ (-2 : ℤ) * w‖ < 1 ∧
      ((ρ : ℂ) + 1) ^ (-2 : ℤ) * w ≠ 1 ∧
      (((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w)) + 1 ≠ 0 ∧
      (ρ : ℂ) - w ≠ 0 ∧ 1 + (ρ : ℂ) - conj (ρ : ℂ) * w - w ≠ 0 := by
  have hw_one : w ≠ 1 := fun h ↦ by simp [h] at hw
  have hrot_norm : ‖((ρ : ℂ) + 1) ^ (-2 : ℤ)‖ = 1 := by
    rw [norm_zpow, norm_ρ_add_one, one_zpow]
  have hwr_norm : ‖((ρ : ℂ) + 1) ^ (-2 : ℤ) * w‖ < 1 := by
    rw [norm_mul, hrot_norm, one_mul]
    exact hw
  have hwr_one : ((ρ : ℂ) + 1) ^ (-2 : ℤ) * w ≠ 1 := fun h ↦ by
    rw [h] at hwr_norm
    simp at hwr_norm
  let τ : ℍ := (discCoordinateHomeomorph ρ).symm (Complex.UnitDisc.mk w hw)
  have hden : (((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w)) + 1 ≠ 0 := by
    rw [show ((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w) = (τ : ℂ) by
      simp only [τ, coe_discCoordinateHomeomorph_symm_apply, Complex.UnitDisc.coe_mk]]
    intro h
    have him := congrArg Complex.im h
    have him0 : τ.im = 0 := by simpa using him
    exact τ.im_pos.ne' him0
  have hrhow : (ρ : ℂ) - w ≠ 0 := by
    intro h
    have heq : w = (ρ : ℂ) := (sub_eq_zero.mp h).symm
    rw [heq, norm_ρ] at hw
    exact lt_irrefl 1 hw
  have hpoly : 1 + (ρ : ℂ) - conj (ρ : ℂ) * w - w ≠ 0 := by
    rw [show 1 + (ρ : ℂ) - conj (ρ : ℂ) * w - w =
      (1 - w) * ((((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w)) + 1) by
      field_simp [hw_one]
      ring]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hw_one)) hden
  exact ⟨hw_one, hwr_norm, hwr_one, hden, hrhow, hpoly⟩

private lemma ellipticTaylor_I_character {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) :
    (fun w ↦ ellipticTaylor UpperHalfPlane.I k f (-w)) =ᶠ[𝓝 0]
      fun w ↦ Complex.I ^ k * ellipticTaylor UpperHalfPlane.I k f w := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  simp only [Metric.mem_ball, dist_zero_right] at hw
  have hw_one : w ≠ 1 := fun h ↦ by simp [h] at hw
  have hw_neg_one : w ≠ -1 := fun h ↦ by simp [h] at hw
  have hnw : ‖-w‖ < 1 := by simpa using hw
  let τ : ℍ := (discCoordinateHomeomorph UpperHalfPlane.I).symm
    (Complex.UnitDisc.mk w hw)
  let τn : ℍ := (discCoordinateHomeomorph UpperHalfPlane.I).symm
    (Complex.UnitDisc.mk (-w) hnw)
  have hτ : ofComplex (((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * w) /
      (1 - w)) = τ :=
    ofComplex_ellipticInv hw
  have hτn : ofComplex (((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * (-w)) /
      (1 - (-w))) = τn :=
    ofComplex_ellipticInv hnw
  have hact : τn = S • τ := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul]
    dsimp only [τ, τn]
    rw [coe_discCoordinateHomeomorph_symm_apply, coe_discCoordinateHomeomorph_symm_apply]
    simp only [Complex.UnitDisc.coe_mk]
    rw [UpperHalfPlane.coe_I]
    simpa only [neg_div, one_div, inv_neg] using
      ellipticInv_I_neg hw_one hw_neg_one
  have hftrans : f τn = (τ : ℂ) ^ k * f τ := hact ▸ hf.apply_S_eq τ
  rw [ellipticTaylor, ellipticTaylor, hτn, hτ, hftrans]
  have hτcoe : (τ : ℂ) = Complex.I * (1 + w) / (1 - w) := by
    simp only [τ]
    rw [coe_discCoordinateHomeomorph_symm_apply]
    simp only [Complex.UnitDisc.coe_mk]
    change ((I : ℂ) - conj (I : ℂ) * w) / (1 - w) =
      Complex.I * (1 + w) / (1 - w)
    exact ellipticInv_I_add
  rw [hτcoe, div_zpow, mul_zpow]
  have hp : 1 + w ≠ 0 := by
    intro h
    apply hw_neg_one
    linear_combination h
  have hm : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw_one)
  rw [show 1 - -w = 1 + w by ring]
  simp only [zpow_neg]
  field_simp [hp, hm]

private lemma ellipticTaylor_ρ_character {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) :
    (fun w ↦ ellipticTaylor ρ k f (((ρ : ℂ) + 1) ^ (-2 : ℤ) * w)) =ᶠ[𝓝 0]
      fun w ↦ ((ρ : ℂ) + 1) ^ k * ellipticTaylor ρ k f w := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  simp only [Metric.mem_ball, dist_zero_right] at hw
  rcases ellipticInv_ρ_nondegenerate hw with
    ⟨hw_one, hwr_norm, hwr_one, hden, hrhow, hpoly⟩
  let τ : ℍ := (discCoordinateHomeomorph ρ).symm (Complex.UnitDisc.mk w hw)
  let τr : ℍ := (discCoordinateHomeomorph ρ).symm
    (Complex.UnitDisc.mk (((ρ : ℂ) + 1) ^ (-2 : ℤ) * w) hwr_norm)
  have hτ : ofComplex (((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w)) = τ :=
    ofComplex_ellipticInv hw
  have hτr : ofComplex (((ρ : ℂ) - conj (ρ : ℂ) *
      (((ρ : ℂ) + 1) ^ (-2 : ℤ) * w)) /
      (1 - (((ρ : ℂ) + 1) ^ (-2 : ℤ) * w))) = τr :=
    ofComplex_ellipticInv hwr_norm
  have hact : τr = (S * T) • τ := by
    apply UpperHalfPlane.ext
    rw [mul_smul, modular_T_smul, modular_S_smul]
    change (τr : ℂ) = (-((((1 : ℝ) +ᵥ τ : ℍ) : ℂ)))⁻¹
    rw [UpperHalfPlane.coe_vadd]
    simp only [ofReal_one]
    dsimp only [τ, τr]
    rw [coe_discCoordinateHomeomorph_symm_apply,
      coe_discCoordinateHomeomorph_symm_apply]
    simp only [Complex.UnitDisc.coe_mk]
    rw [show 1 + ((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w) =
      ((ρ : ℂ) - conj (ρ : ℂ) * w) / (1 - w) + 1 by ring]
    rw [inv_neg]
    simpa only [neg_div, one_div] using
      ellipticInv_ρ_rotate hw_one hwr_one hden hrhow hpoly
  have hftrans : f τr = ((τ : ℂ) + 1) ^ k * f τ := hact ▸ hf.apply_ST_eq τ
  rw [ellipticTaylor, ellipticTaylor, hτr, hτ, hftrans]
  have hτp1coe : (τ : ℂ) + 1 = ((ρ : ℂ) + 1) *
      (1 - ((ρ : ℂ) + 1) ^ (-2 : ℤ) * w) / (1 - w) := by
    simp only [τ]
    rw [coe_discCoordinateHomeomorph_symm_apply]
    simp only [Complex.UnitDisc.coe_mk]
    exact ellipticInv_ρ_add_one hw_one
  rw [hτp1coe, div_zpow, mul_zpow]
  have hm : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw_one)
  have hmr : 1 - ((ρ : ℂ) + 1) ^ (-2 : ℤ) * w ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hwr_one)
  have hmr' : 1 - w / ((ρ : ℂ) + 1) ^ 2 ≠ 0 := by
    rw [show ((ρ : ℂ) + 1) ^ (-2 : ℤ) = (((ρ : ℂ) + 1) ^ 2)⁻¹ by norm_num] at hmr
    rw [div_eq_mul_inv]
    simpa only [mul_comm] using hmr
  simp only [zpow_neg]
  field_simp [hm, hmr']

/-- The `n`-th modified Taylor coefficient of a level-one weak form at `i` vanishes unless its
stabilizer character agrees with the local rotation character. -/
theorem IsWeakForm.iteratedDeriv_ellipticTaylor_I_eq_zero_of_pow_ne {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : (-1 : ℂ) ^ n ≠ Complex.I ^ k) :
    iteratedDeriv n (ellipticTaylor UpperHalfPlane.I k f) 0 = 0 := by
  apply iteratedDeriv_zero_eq_zero_of_eventuallyEq_rotationCharacter
    (ζ := (-1 : ℂ)) (χ := Complex.I ^ k) (n := n)
  · simpa only [neg_one_mul] using ellipticTaylor_I_character hf
  · exact hn

/-- **Taylor support at `i`.** The `n`-th modified Taylor coefficient of a level-one weight-`k`
weak form vanishes unless `k - 2n` is divisible by `4`. -/
theorem IsWeakForm.iteratedDeriv_ellipticTaylor_I_eq_zero {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(4 : ℤ) ∣ k - 2 * (n : ℤ)) :
    iteratedDeriv n (ellipticTaylor UpperHalfPlane.I k f) 0 = 0 := by
  apply hf.iteratedDeriv_ellipticTaylor_I_eq_zero_of_pow_ne
  intro heq
  have heqz : Complex.I ^ (2 * (n : ℤ)) = Complex.I ^ k := by
    rw [← heq]
    rw [show (-1 : ℂ) = Complex.I ^ (2 : ℤ) by norm_num [Complex.I_sq],
      ← zpow_natCast, ← zpow_mul]
  have hroot : Complex.I ^ (2 * (n : ℤ) - k) = 1 := by
    rw [zpow_sub₀ (Complex.isPrimitiveRoot_I.ne_zero (by norm_num)), heqz,
      div_self (zpow_ne_zero _ Complex.I_ne_zero)]
  have hd := (Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd _).mp hroot
  apply hn
  rcases hd with ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  linear_combination -hc

/-- The `n`-th modified Taylor coefficient of a level-one weak form at `ρ` vanishes unless its
stabilizer character agrees with the local rotation character. -/
theorem IsWeakForm.iteratedDeriv_ellipticTaylor_ρ_eq_zero_of_pow_ne {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ}
    (hn : (((ρ : ℂ) + 1) ^ (-2 : ℤ)) ^ n ≠ ((ρ : ℂ) + 1) ^ k) :
    iteratedDeriv n (ellipticTaylor ρ k f) 0 = 0 :=
  iteratedDeriv_zero_eq_zero_of_eventuallyEq_rotationCharacter
    (ellipticTaylor_ρ_character hf) hn

/-- **Taylor support at `ρ`.** The `n`-th modified Taylor coefficient of a level-one weight-`k`
weak form vanishes unless `k + 2n` is divisible by `6`. -/
theorem IsWeakForm.iteratedDeriv_ellipticTaylor_ρ_eq_zero {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(6 : ℤ) ∣ k + 2 * (n : ℤ)) :
    iteratedDeriv n (ellipticTaylor ρ k f) 0 = 0 := by
  apply hf.iteratedDeriv_ellipticTaylor_ρ_eq_zero_of_pow_ne
  intro heq
  have heqz : ((ρ : ℂ) + 1) ^ (-2 * (n : ℤ)) = ((ρ : ℂ) + 1) ^ k := by
    rw [← heq]
    rw [← zpow_natCast, ← zpow_mul]
  have hroot : ((ρ : ℂ) + 1) ^ (-2 * (n : ℤ) - k) = 1 := by
    rw [zpow_sub₀ (isPrimitiveRoot_ρ_add_one.ne_zero (by norm_num)), heqz,
      div_self (zpow_ne_zero _ (isPrimitiveRoot_ρ_add_one.ne_zero (by norm_num)))]
  have hd := (isPrimitiveRoot_ρ_add_one.zpow_eq_one_iff_dvd _).mp hroot
  apply hn
  rcases hd with ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  linear_combination -hc

end TauCeti

end
