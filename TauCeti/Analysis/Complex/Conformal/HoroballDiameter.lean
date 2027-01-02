/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Disc diameter of a transformed horoball

For a real determinant-one matrix `g = [a b; c d]` and `D > 0`, the inverse Cayley image of the
horoball `{τ : Im τ ≥ D}` under `g` is an explicit Euclidean disc in the unit disc, tangent to the
unit circle at `(a - c i) / (a + c i)` and of diameter `2 / (1 + D (a² + c²))`.

This is a small geometric target on the disc diameter of a transformed horoball.  The proof is pure
complex algebra in the Cayley coordinate; it does not use a roots cover.
-/

public section

open Complex Matrix

namespace TauCeti

/-- The Cayley map `C(w) = i (1 + w) / (1 - w)` from the unit disc to the upper half-plane. -/
public noncomputable def cayleyToUpper (w : ℂ) : ℂ :=
  I * (1 + w) / (1 - w)

/-- The inverse Cayley map `C⁻¹(τ) = (τ - i) / (τ + i)` from the upper half-plane to the unit
disc. -/
public noncomputable def cayleyToDisc (τ : ℂ) : ℂ :=
  (τ - I) / (τ + I)

/-- The Möbius map of a real matrix `[a b; c d]`, acting on `ℂ`. -/
public noncomputable def mobius (a b c d : ℝ) (τ : ℂ) : ℂ :=
  ((a : ℂ) * τ + (b : ℂ)) / ((c : ℂ) * τ + (d : ℂ))

/-- The tangency point on the unit circle of the transformed horoball. -/
public noncomputable def horoballTangency (a c : ℝ) : ℂ :=
  ((a : ℂ) - (c : ℂ) * I) / ((a : ℂ) + (c : ℂ) * I)

/-- The Euclidean diameter of the transformed horoball in the unit disc. -/
public noncomputable def horoballDiameter (a c D : ℝ) : ℝ :=
  2 / (1 + D * (a ^ 2 + c ^ 2))

/-- The Euclidean centre of the transformed horoball in the unit disc. -/
public noncomputable def horoballCenter (a c D : ℝ) : ℂ :=
  (1 - horoballDiameter a c D / 2) * horoballTangency a c

/-- The inverse Cayley image of the horoball `{τ : Im τ ≥ D}` under the Möbius map of
`[a b; c d]`. -/
public noncomputable def horoballImage (a b c d D : ℝ) : Set ℂ :=
  {w : ℂ | ∃ τ : ℂ, D ≤ τ.im ∧ mobius a b c d τ = cayleyToUpper w}

/-! ### Matrix packaging -/

/-- The determinant-one matrix `[a b; c d]` as an element of `SL(2, ℝ)`. -/
private noncomputable def sl2 (a b c d : ℝ) (hdet : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mk !![a, b; c, d] (by rwa [Matrix.det_fin_two_of])

/-- The same matrix viewed in `GL(2, ℝ)`, as `UpperHalfPlane.moebius_im` expects. -/
private noncomputable def gl2 (a b c d : ℝ) (hdet : a * d - b * c = 1) :
    Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ (sl2 a b c d hdet)

private lemma num_gl2 (a b c d : ℝ) (hdet : a * d - b * c = 1) (z : ℂ) :
    UpperHalfPlane.num (gl2 a b c d hdet) z = (a : ℂ) * z + b := by
  simp [gl2, sl2, UpperHalfPlane.num]

private lemma denom_gl2 (a b c d : ℝ) (hdet : a * d - b * c = 1) (z : ℂ) :
    UpperHalfPlane.denom (gl2 a b c d hdet) z = (c : ℂ) * z + d := by
  simp [gl2, sl2, UpperHalfPlane.denom]

private lemma mobius_eq_num_denom (a b c d : ℝ) (hdet : a * d - b * c = 1) (z : ℂ) :
    mobius a b c d z =
      UpperHalfPlane.num (gl2 a b c d hdet) z /
        UpperHalfPlane.denom (gl2 a b c d hdet) z := by
  rw [num_gl2, denom_gl2]
  rfl

/-! ### Elementary complex-algebra helpers -/

private lemma normSq_pos_of_det_one {a b c d : ℝ} (hdet : a * d - b * c = 1) :
    0 < a ^ 2 + c ^ 2 := by
  have hne : a ^ 2 + c ^ 2 ≠ 0 := by
    simpa [sl2] using ((sl2 a b c d hdet).isCoprime_col 0).sq_add_sq_ne_zero
  exact lt_of_le_of_ne (by positivity) (Ne.symm hne)

/-- The tangency point lies on the unit circle. -/
public theorem norm_horoballTangency {a b c d : ℝ} (hdet : a * d - b * c = 1) :
    ‖horoballTangency a c‖ = 1 := by
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  have hnum : Complex.normSq ((a : ℂ) - (c : ℂ) * I) = a ^ 2 + c ^ 2 := by
    rw [show (a : ℂ) - (c : ℂ) * I = (a : ℂ) + ((-c : ℝ) : ℂ) * I by
      rw [Complex.ofReal_neg]; ring, Complex.normSq_add_mul_I, neg_sq]
  have hz : ((a : ℂ) - (c : ℂ) * I) ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero] at hnum
    exact hu.ne' hnum.symm
  have hconj : ((a : ℂ) + (c : ℂ) * I) = starRingEnd ℂ ((a : ℂ) - (c : ℂ) * I) := by
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [horoballTangency, hconj, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hz)]

private lemma horoballTangency_normSq {a b c d : ℝ} (hdet : a * d - b * c = 1) :
    Complex.normSq (horoballTangency a c) = 1 := by
  rw [← Complex.sq_norm, norm_horoballTangency hdet, one_pow]

private lemma im_cayleyToUpper (w : ℂ) :
    (cayleyToUpper w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  simpa [cayleyToUpper, sub_eq_add_neg] using TauCeti.im_I_mul_sub_div_add 1 (-w)

private lemma im_mobius_inv (a b c d : ℝ) (hdet : a * d - b * c = 1) (z : ℂ) :
    (mobius d (-b) (-c) a z).im =
      z.im / Complex.normSq ((a : ℂ) - (c : ℂ) * z) := by
  have hdet' : d * a - (-b) * (-c) = 1 := by linarith [hdet]
  rw [mobius_eq_num_denom d (-b) (-c) a hdet', UpperHalfPlane.moebius_im]
  have hdetv : (gl2 d (-b) (-c) a hdet').det.val = 1 := by simp [gl2]
  rw [hdetv, one_mul, denom_gl2]
  have harg : ((-c : ℝ) : ℂ) * z + (a : ℂ) = (a : ℂ) - (c : ℂ) * z := by
    simp only [Complex.ofReal_neg]
    ring
  rw [harg]

private lemma normSq_a_sub_c_cayley {a b c d : ℝ} (hdet : a * d - b * c = 1) {w : ℂ}
    (hw : w ≠ 1) :
    Complex.normSq ((a : ℂ) - (c : ℂ) * cayleyToUpper w) =
      (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) /
        Complex.normSq (1 - w) := by
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  have hden : (1 - w) ≠ 0 := sub_ne_zero.mpr hw.symm
  have hden' : ((a : ℂ) + (c : ℂ) * I) ≠ 0 := by
    intro h
    have hns := congrArg Complex.normSq h
    rw [Complex.normSq_add_mul_I, Complex.normSq_zero] at hns
    exact hu.ne' hns
  have hid : ((a : ℂ) - (c : ℂ) * cayleyToUpper w) =
      (((a : ℂ) + (c : ℂ) * I) * (horoballTangency a c - w)) / (1 - w) := by
    rw [horoballTangency, cayleyToUpper]
    field_simp [hden, hden']
    ring
  rw [hid, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_add_mul_I]
  have hsub : Complex.normSq (w - horoballTangency a c) =
      Complex.normSq (horoballTangency a c - w) := by
    rw [show w - horoballTangency a c = -(horoballTangency a c - w) by ring,
      Complex.normSq_neg]
  rw [hsub]

private lemma im_inverse_cayley {a b c d : ℝ} (hdet : a * d - b * c = 1) {w : ℂ}
    (hw : w ≠ 1) :
    (mobius d (-b) (-c) a (cayleyToUpper w)).im =
      (1 - Complex.normSq w) /
        ((a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c)) := by
  have h1w : Complex.normSq (1 - w) ≠ 0 := by
    have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    exact (Complex.normSq_pos.mpr hne).ne'
  rw [im_mobius_inv a b c d hdet, im_cayleyToUpper w, normSq_a_sub_c_cayley hdet hw]
  rw [div_div_div_cancel_right₀ h1w]

/-! ### The disc inequality -/

private lemma normSq_sub_mul_tangency {a b c d : ℝ} (hdet : a * d - b * c = 1)
    (k : ℝ) (w : ℂ) :
    Complex.normSq (w - ((k : ℝ) : ℂ) * horoballTangency a c) =
      Complex.normSq w - 2 * k *
        Complex.re (w * starRingEnd ℂ (horoballTangency a c)) + k ^ 2 := by
  have hζ : Complex.normSq (horoballTangency a c) = 1 := horoballTangency_normSq hdet
  rw [Complex.normSq_sub, Complex.normSq_mul, hζ]
  have hk : Complex.normSq ((k : ℝ) : ℂ) = k ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [hk]
  have hstar : starRingEnd ℂ (((k : ℝ) : ℂ) * horoballTangency a c) =
      ((k : ℝ) : ℂ) * starRingEnd ℂ (horoballTangency a c) := by
    simp only [map_mul, Complex.conj_ofReal]
  rw [hstar]
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma disk_ineq_sq {a b c d D : ℝ} (hdet : a * d - b * c = 1) (hD : 0 < D) (w : ℂ) :
    D * (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) ≤
        1 - Complex.normSq w ↔
      Complex.normSq (w - horoballCenter a c D) ≤ (horoballDiameter a c D / 2) ^ 2 := by
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  have hlam : 0 < D * (a ^ 2 + c ^ 2) := mul_pos hD hu
  set lam : ℝ := D * (a ^ 2 + c ^ 2) with hlamdef
  set q : ℝ := 1 / (1 + lam) with hqdef
  have hE : horoballDiameter a c D / 2 = q := by
    rw [hqdef, hlamdef, horoballDiameter]
    field_simp [hlam.ne']
  have hE' : ((horoballDiameter a c D : ℂ) / 2) = (q : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
    exact_mod_cast hE
  have hC : horoballCenter a c D = (1 - q) * horoballTangency a c := by
    rw [horoballCenter, hE']
  have h1e : 1 - q = lam / (1 + lam) := by
    rw [hqdef]
    field_simp [hlam.ne']
    ring
  have hlamq : ((lam / (1 + lam) : ℝ) : ℂ) = lam * (q : ℂ) := by
    rw [hqdef]
    push_cast
    field_simp [hlam.ne']
  have h1eC : horoballCenter a c D = (lam * (q : ℂ)) * horoballTangency a c := by
    rw [hC]
    congr 1
    rw [← hlamq]
    exact_mod_cast h1e
  have hlam1 : 0 < 1 + lam := by linarith
  have hns_center : Complex.normSq (w - (lam * (q : ℂ)) * horoballTangency a c) =
      Complex.normSq w - 2 * (lam * q) *
        Complex.re (w * starRingEnd ℂ (horoballTangency a c)) + (lam * q) ^ 2 := by
    simpa [mul_assoc] using normSq_sub_mul_tangency hdet (lam * q) w
  have hns_zeta : Complex.normSq (w - horoballTangency a c) =
      Complex.normSq w - 2 * Complex.re (w * starRingEnd ℂ (horoballTangency a c)) + 1 := by
    simpa using normSq_sub_mul_tangency hdet 1 w
  have hkey : (1 + lam) *
      (Complex.normSq (w - (lam * (q : ℂ)) * horoballTangency a c) - q ^ 2) =
      lam * Complex.normSq (w - horoballTangency a c) - (1 - Complex.normSq w) := by
    rw [hns_center, hns_zeta]
    rw [hqdef]
    field_simp [hlam1.ne']
    ring
  have hqpos : 0 < q := by rw [hqdef]; positivity
  rw [hE, h1eC]
  change lam * Complex.normSq (w - horoballTangency a c) ≤ 1 - Complex.normSq w ↔
    Complex.normSq (w - (lam * (q : ℂ)) * horoballTangency a c) ≤ q ^ 2
  constructor
  · intro h
    nlinarith [hkey, hlam1, hqpos]
  · intro h
    nlinarith [hkey, hlam1, hqpos]

private lemma disk_ineq_iff {a b c d D : ℝ} (hdet : a * d - b * c = 1) (hD : 0 < D) (w : ℂ) :
    D * (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) ≤
        1 - Complex.normSq w ↔
      ‖w - horoballCenter a c D‖ ≤ horoballDiameter a c D / 2 := by
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  have hEpos : 0 ≤ horoballDiameter a c D / 2 := by
    rw [horoballDiameter]
    positivity
  refine (disk_ineq_sq hdet hD w).trans ?_
  rw [← Complex.sq_norm (w - horoballCenter a c D)]
  exact sq_le_sq₀ (norm_nonneg _) hEpos

private lemma closedBall_sdiff_subset_ball_one {a b c d D : ℝ} (hdet : a * d - b * c = 1)
    (hD : 0 < D) {w : ℂ} (hζ : w ≠ horoballTangency a c)
    (hball : ‖w - horoballCenter a c D‖ ≤ horoballDiameter a c D / 2) :
    ‖w‖ < 1 := by
  have hineq : D * (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) ≤
      1 - Complex.normSq w := (disk_ineq_iff hdet hD w).mpr hball
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  have hlam : 0 < D * (a ^ 2 + c ^ 2) := mul_pos hD hu
  have hns_le : Complex.normSq w ≤ 1 := by
    nlinarith [normSq_nonneg (w - horoballTangency a c), hineq, hlam]
  have hns_ne : Complex.normSq w ≠ 1 := by
    intro h1
    have hzero : Complex.normSq (w - horoballTangency a c) = 0 := by
      have : D * (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) ≤ 0 := by
        nlinarith [hineq, h1]
      have hnneg : 0 ≤ Complex.normSq (w - horoballTangency a c) := normSq_nonneg _
      nlinarith [hineq, h1, hnneg, hlam]
    have : w - horoballTangency a c = 0 := Complex.normSq_eq_zero.mp hzero
    exact hζ (sub_eq_zero.mp this)
  have hns_lt : Complex.normSq w < 1 := lt_of_le_of_ne hns_le hns_ne
  have hsq : ‖w‖ ^ 2 < 1 := by
    rw [Complex.sq_norm]
    exact hns_lt
  nlinarith [norm_nonneg w]

private lemma mobius_inv_cancel {a b c d : ℝ} (hdet : a * d - b * c = 1) {z : ℂ}
    (hden : ((a : ℂ) - (c : ℂ) * z) ≠ 0) :
    mobius a b c d (mobius d (-b) (-c) a z) = z := by
  have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) ≠ 0 := by
    have h : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
    rw [h]
    norm_num
  have hden' : (-(c : ℂ)) * z + (a : ℂ) ≠ 0 := by
    have h : (-(c : ℂ)) * z + (a : ℂ) = (a : ℂ) - (c : ℂ) * z := by ring
    rwa [h]
  have h := TauCeti.moebius_moebius_inv (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (d := (d : ℂ)) (t := z) hdetC hden'
  simpa [mobius, Complex.ofReal_neg, sub_eq_add_neg] using h

private lemma im_inverse_cayley_all {a b c d : ℝ} (hdet : a * d - b * c = 1) (w : ℂ) :
    (mobius d (-b) (-c) a (cayleyToUpper w)).im =
      (1 - Complex.normSq w) /
        ((a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c)) := by
  by_cases hw : w = 1
  · subst w
    have h0 : cayleyToUpper 1 = 0 := by simp [cayleyToUpper]
    rw [h0, mobius]
    simp [Complex.div_im, Complex.ofReal_neg, Complex.normSq_apply]
  · exact im_inverse_cayley hdet hw

private lemma mobius_denom_ne_zero_of_im_pos {a b c d : ℝ} (hdet : a * d - b * c = 1)
    {τ : ℂ} (hτ : 0 < τ.im) : ((c : ℂ) * τ + (d : ℂ)) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero_of_im (gl2 a b c d hdet) (z := τ) (ne_of_gt hτ)
  simpa [gl2, sl2, UpperHalfPlane.denom] using h

private lemma forward_data_of_mem_horoballImage {a b c d D : ℝ} (hdet : a * d - b * c = 1)
    (hD : 0 < D) {w : ℂ} (hw : w ∈ horoballImage a b c d D) :
    w ≠ horoballTangency a c ∧
      D ≤ (1 - Complex.normSq w) /
        ((a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c)) ∧
      0 < Complex.normSq (w - horoballTangency a c) := by
  obtain ⟨τ, hDτ, hτ⟩ := hw
  have hτpos : 0 < τ.im := lt_of_lt_of_le hD hDτ
  have hden : ((c : ℂ) * τ + (d : ℂ)) ≠ 0 := mobius_denom_ne_zero_of_im_pos hdet hτpos
  have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) ≠ 0 := by
    have h : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
    rw [h]
    norm_num
  have hτ' : ((a : ℂ) * τ + (b : ℂ)) / ((c : ℂ) * τ + (d : ℂ)) = cayleyToUpper w := by
    simpa [mobius] using hτ
  have hden2 : ((a : ℂ) - (c : ℂ) * cayleyToUpper w) ≠ 0 := by
    have h := TauCeti.neg_mul_moebius_add_ne_zero (a := (a : ℂ)) (b := (b : ℂ))
      (c := (c : ℂ)) (d := (d : ℂ)) hdetC hden
    rw [hτ'] at h
    simpa [sub_eq_add_neg, add_comm, neg_mul] using h
  have hinv : mobius d (-b) (-c) a (cayleyToUpper w) = τ := by
    have h := TauCeti.moebius_inv_moebius (a := (a : ℂ)) (b := (b : ℂ))
      (c := (c : ℂ)) (d := (d : ℂ)) (t := τ) hdetC hden
    rw [hτ'] at h
    simpa [mobius, Complex.ofReal_neg, sub_eq_add_neg] using h
  have hfrac : D ≤ (1 - Complex.normSq w) /
      ((a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c)) := by
    rw [← im_inverse_cayley_all hdet w]
    rw [hinv]
    exact hDτ
  have hm : 0 < Complex.normSq (w - horoballTangency a c) := by
    by_contra hle
    have hle' : Complex.normSq (w - horoballTangency a c) ≤ 0 := le_of_not_gt hle
    have hzero : Complex.normSq (w - horoballTangency a c) = 0 :=
      le_antisymm hle' (normSq_nonneg _)
    have hden0 : (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) = 0 := by
      rw [hzero, mul_zero]
    rw [hden0, div_zero] at hfrac
    linarith
  have hwζ : w ≠ horoballTangency a c := by
    rintro rfl
    simp at hm
  exact ⟨hwζ, hfrac, hm⟩

private lemma mem_horoballImage_of_closedBall {a b c d D : ℝ} (hdet : a * d - b * c = 1)
    (hD : 0 < D) {w : ℂ} (hwζ : w ≠ horoballTangency a c)
    (hball : ‖w - horoballCenter a c D‖ ≤ horoballDiameter a c D / 2) :
    w ∈ horoballImage a b c d D := by
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  have hw1 : w ≠ 1 := by
    have hwball := closedBall_sdiff_subset_ball_one hdet hD hwζ hball
    intro h; rw [h] at hwball; simp at hwball
  have hm : 0 < Complex.normSq (w - horoballTangency a c) := by
    have hne : w - horoballTangency a c ≠ 0 := sub_ne_zero.mpr hwζ
    exact Complex.normSq_pos.mpr hne
  have hineq : D * (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) ≤
      1 - Complex.normSq w := (disk_ineq_iff hdet hD w).mpr hball
  have hden2 : ((a : ℂ) - (c : ℂ) * cayleyToUpper w) ≠ 0 := by
    have hns := normSq_a_sub_c_cayley hdet hw1
    have h1w : Complex.normSq (1 - w) ≠ 0 := by
      have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
      exact (Complex.normSq_pos.mpr hne).ne'
    intro h0
    have hns0 : Complex.normSq ((a : ℂ) - (c : ℂ) * cayleyToUpper w) = 0 := by
      rw [h0, Complex.normSq_zero]
    rw [hns] at hns0
    exact (div_ne_zero (mul_ne_zero hu.ne' hm.ne') h1w) hns0
  refine ⟨mobius d (-b) (-c) a (cayleyToUpper w), ?_, ?_⟩
  · rw [im_inverse_cayley_all hdet w]
    have hdenpos : 0 < (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) :=
      mul_pos hu hm
    rw [le_div_iff₀ hdenpos]
    linarith
  · exact mobius_inv_cancel hdet hden2

/-- **Disc diameter of a transformed horoball.**  For a real determinant-one matrix
`[a b; c d]` and `D > 0`, the inverse Cayley image of `{τ : Im τ ≥ D}` is the closed Euclidean
disc in the unit disc with centre `(1 - E/2) ζ` and radius `E/2`, minus the boundary tangency point
`ζ = (a - c i) / (a + c i)`, where `E = 2 / (1 + D (a² + c²))`. -/
public theorem horoballImage_eq_closedBall_sdiff {a b c d D : ℝ} (hdet : a * d - b * c = 1)
    (hD : 0 < D) :
    horoballImage a b c d D =
      {w : ℂ | w ≠ horoballTangency a c ∧
        ‖w - horoballCenter a c D‖ ≤ horoballDiameter a c D / 2} := by
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  ext w
  constructor
  · intro hw
    obtain ⟨hwζ, hfrac, hm⟩ := forward_data_of_mem_horoballImage hdet hD hw
    have hineq : D * (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) ≤
        1 - Complex.normSq w := by
      have hdenpos : 0 < (a ^ 2 + c ^ 2) * Complex.normSq (w - horoballTangency a c) :=
        mul_pos hu hm
      rw [le_div_iff₀ hdenpos] at hfrac
      linarith
    exact ⟨hwζ, (disk_ineq_iff hdet hD w).mp hineq⟩
  · rintro ⟨hwζ, hball⟩
    exact mem_horoballImage_of_closedBall hdet hD hwζ hball

/-- The diameter is at most `2 / (D (a² + c²))`. -/
public theorem horoballDiameter_le {a b c d D : ℝ} (hdet : a * d - b * c = 1) (hD : 0 < D) :
    horoballDiameter a c D ≤ 2 / (D * (a ^ 2 + c ^ 2)) := by
  have hu : 0 < a ^ 2 + c ^ 2 := normSq_pos_of_det_one hdet
  have hlam : 0 < D * (a ^ 2 + c ^ 2) := mul_pos hD hu
  unfold horoballDiameter
  rw [div_le_div_iff₀ (by positivity) hlam]
  nlinarith [hlam]

/-- The transformed horoball is contained in the open unit disc. -/
public theorem horoballImage_subset_ball_one {a b c d D : ℝ} (hdet : a * d - b * c = 1)
    (hD : 0 < D) : horoballImage a b c d D ⊆ Metric.ball (0 : ℂ) 1 := by
  intro w hw
  rw [horoballImage_eq_closedBall_sdiff hdet hD] at hw
  have hwball := closedBall_sdiff_subset_ball_one hdet hD hw.1 hw.2
  simpa [Metric.mem_ball, dist_zero_right] using hwball

end TauCeti
