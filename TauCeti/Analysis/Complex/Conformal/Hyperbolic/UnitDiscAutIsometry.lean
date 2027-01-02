/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.UnitDiscMetric
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic

/-!
# Disc automorphisms are isometries of the standard disc metric

A standard unit-disc automorphism `z ↦ u (z - a) / (1 - conj a z)` is conjugated by the Cayley
transform to an upper-half-plane Möbius transformation with real coefficients. This gives a
`GL(2, ℝ)` matrix whose action on `ℍ` is a Riemannian isometry of the Poincaré metric. Since the
standard disc metric is defined by pulling back the upper-half-plane metric along the Cayley map,
every unit-disc automorphism is an isometry of the standard disc metric.

## Main results

* `TauCeti.UnitDiscHyperbolic.moebiusMatrix`: the real Möbius matrix of the disc Möbius factor
  `z ↦ (z - a) / (1 - conj a z)`.
* `TauCeti.UnitDiscHyperbolic.rotationMatrix`: the real Möbius matrix of the disc rotation
  `z ↦ u z`.
* `TauCeti.UnitDiscHyperbolic.unitDiscStandardAutomorphism_isometry`: each standard disc
  automorphism preserves `unitDiscHyperbolicMetric`.
-/

public section

open Bundle Manifold Matrix TauCeti.Manifold
open scoped ContDiff Manifold Complex.UnitDisc ComplexConjugate Topology Matrix MatrixGroups
open _root_.UpperHalfPlane

noncomputable section

namespace TauCeti

namespace UnitDiscHyperbolic

private lemma det_moebiusMatrix_pos (a : Complex.UnitDisc) :
    0 < (Matrix.of ![![1 - (a : ℂ).re, (a : ℂ).im],
        ![(a : ℂ).im, 1 + (a : ℂ).re]]).det := by
  have hnorm : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = ‖(a : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpos : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by
    have := a.norm_lt_one
    nlinarith [norm_nonneg (a : ℂ)]
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show (1 - (a : ℂ).re) * (1 + (a : ℂ).re) - (a : ℂ).im * (a : ℂ).im =
    1 - ‖(a : ℂ)‖ ^ 2 by rw [← hnorm]; ring]
  exact hpos

/-- The real Möbius matrix of the disc Möbius factor `z ↦ (z - a) / (1 - conj a z)`. -/
def moebiusMatrix (a : Complex.UnitDisc) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![1 - (a : ℂ).re, (a : ℂ).im], ![(a : ℂ).im, 1 + (a : ℂ).re]])
    (det_moebiusMatrix_pos a).ne'

lemma moebiusMatrix_det_pos (a : Complex.UnitDisc) : 0 < (moebiusMatrix a).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, moebiusMatrix,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  exact det_moebiusMatrix_pos a

lemma cayley_moebius (a z : Complex.UnitDisc) :
    cayleyHomeomorphInv (unitDiscMoebiusEquiv a z) =
      moebiusMatrix a • cayleyHomeomorphInv z := by
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (moebiusMatrix_det_pos a)]
  have hden : (UpperHalfPlane.denom (moebiusMatrix a) (cayleyHomeomorphInv z)) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have ha : (1 : ℂ) - conj (a : ℂ) * (z : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_unitDisc z a
  have ha' : (1 : ℂ) - (z : ℂ) * conj (a : ℂ) ≠ 0 := by
    rwa [mul_comm]
  have hz : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.coe_ne_one.symm
  have hm : (1 : ℂ) - (unitDiscMoebius a z : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (unitDiscMoebius a z).coe_ne_one.symm
  have hL : ((cayleyHomeomorphInv (unitDiscMoebiusEquiv a z) : ℍ) : ℂ) =
      Complex.I * (1 + (unitDiscMoebius a z : ℂ)) /
        (1 - (unitDiscMoebius a z : ℂ)) := by
    rw [coe_cayleyHomeomorphInv, unitDiscMoebiusEquiv_apply]
  rw [hL, div_eq_div_iff hm hden]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, moebiusMatrix,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [coe_cayleyHomeomorphInv]
  rw [coe_unitDiscMoebius]
  field_simp [ha, ha', hz]
  have hconj : (starRingEnd ℂ) (a : ℂ) = ((a : ℂ).re : ℂ) - ((a : ℂ).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  apply Complex.ext <;> simp [hconj] <;> ring

private lemma det_rotationMatrix_special_pos :
    0 < (Matrix.of ![![0, -1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [Matrix.det_fin_two]
  norm_num

private lemma det_rotationMatrix_general_pos (u : Circle) (h : (u : ℂ).re ≠ -1) :
    0 < (Matrix.of ![![((1 + (u : ℂ).re : ℝ)), ((u : ℂ).im : ℝ)],
      ![((-(u : ℂ).im) : ℝ), ((1 + (u : ℂ).re) : ℝ)]]).det := by
  have hsq := Circle.re_sq_add_im_sq u
  have hre : -1 ≤ (u : ℂ).re := by nlinarith [sq_nonneg ((u : ℂ).im)]
  have hne0 : 1 + (u : ℂ).re ≠ 0 := by intro h0; exact h (by linarith)
  have hpos : 0 < 1 + (u : ℂ).re :=
    lt_of_le_of_ne (by linarith) (Ne.symm hne0)
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show (1 + (u : ℂ).re) * (1 + (u : ℂ).re) -
      (u : ℂ).im * (-(u : ℂ).im) = 2 + 2 * (u : ℂ).re by
        nlinarith [hsq]]
  nlinarith

/-- The real Möbius matrix of the disc rotation `z ↦ u z`. -/
def rotationMatrix (u : Circle) : GL (Fin 2) ℝ :=
  if h : (u : ℂ).re = -1 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![0, -1], ![1, 0]])
      det_rotationMatrix_special_pos.ne'
  else
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of ![![(1 + (u : ℂ).re : ℝ), ((u : ℂ).im : ℝ)],
        ![((-(u : ℂ).im) : ℝ), ((1 + (u : ℂ).re) : ℝ)]])
      (det_rotationMatrix_general_pos u h).ne'

lemma rotationMatrix_det_pos (u : Circle) : 0 < (rotationMatrix u).det.val := by
  by_cases h : (u : ℂ).re = -1
  · rw [rotationMatrix, dite_eq_left h]
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
    exact det_rotationMatrix_special_pos
  · rw [rotationMatrix, dite_eq_right h]
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
    exact det_rotationMatrix_general_pos u h

lemma cayley_rotation (u : Circle) (z : Complex.UnitDisc) :
    cayleyHomeomorphInv (u • z) = rotationMatrix u • cayleyHomeomorphInv z := by
  have hz1 : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.coe_ne_one.symm
  have hzneg : (1 : ℂ) + (z : ℂ) ≠ 0 := by
    intro h0
    have hz_eq : (z : ℂ) = -1 := by linear_combination h0
    have hnorm : ‖(z : ℂ)‖ = 1 := by rw [hz_eq]; norm_num
    linarith [z.norm_lt_one]
  have hden : (UpperHalfPlane.denom (rotationMatrix u) (cayleyHomeomorphInv z)) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  by_cases h : (u : ℂ).re = -1
  · have huc : (u : ℂ) = -1 := by
      apply Complex.ext
      · simpa using h
      · have him : (u : ℂ).im = 0 := by
          have hsq := Circle.re_sq_add_im_sq u
          rw [h] at hsq
          nlinarith
        simpa using him
    ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (rotationMatrix_det_pos u)]
    have hm : (1 : ℂ) - -((z : ℂ)) ≠ 0 := by
      rw [sub_neg_eq_add]
      exact hzneg
    rw [coe_cayleyHomeomorphInv]
    simp only [Complex.UnitDisc.coe_circle_smul, huc, neg_one_mul]
    rw [div_eq_div_iff hm hden]
    rw [rotationMatrix, dite_eq_left h]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [coe_cayleyHomeomorphInv]
    field_simp [hz1, hzneg]
    apply Complex.ext <;> simp <;> ring
  · have hm : (1 : ℂ) - ((u • z : Complex.UnitDisc) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (u • z).coe_ne_one.symm
    ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (rotationMatrix_det_pos u)]
    rw [coe_cayleyHomeomorphInv (u • z), div_eq_div_iff hm hden]
    rw [rotationMatrix, dite_eq_right h]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [coe_cayleyHomeomorphInv]
    simp only [Complex.UnitDisc.coe_circle_smul]
    field_simp [hz1, hm]
    apply Complex.ext <;> simp
    · ring_nf
      linear_combination (-2 * z.im) * Circle.re_sq_add_im_sq u
    · ring_nf
      linear_combination (2 * z.re) * Circle.re_sq_add_im_sq u

lemma cayley_standardAutomorphism (u : Circle) (a : Complex.UnitDisc)
    (z : Complex.UnitDisc) :
    cayleyHomeomorphInv (unitDiscStandardAutomorphismEquiv u a z) =
      (rotationMatrix u * moebiusMatrix a) • cayleyHomeomorphInv z := by
  rw [unitDiscStandardAutomorphismEquiv_apply, ← unitDiscMoebiusEquiv_apply,
    cayley_rotation, cayley_moebius, mul_smul]

lemma unitDiscStandardAutomorphism_mdifferentiableAt (u : Circle) (a : Complex.UnitDisc)
    (z : Complex.UnitDisc) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z := by
  let G : GL (Fin 2) ℝ := rotationMatrix u * moebiusMatrix a
  let Gd : _root_.UpperHalfPlane → _root_.UpperHalfPlane := fun w => G • w
  let e : Complex.UnitDisc → _root_.UpperHalfPlane := cayleyHomeomorphInv
  let einv : _root_.UpperHalfPlane → Complex.UnitDisc := cayleyHomeomorph
  have hg_eq : (fun z : Complex.UnitDisc => unitDiscStandardAutomorphismEquiv u a z) =
      fun z => einv (Gd (e z)) := by
    funext x
    apply cayleyHomeomorphInv.injective
    have h2 : e (einv (Gd (e x))) = Gd (e x) := by
      simp [e, einv, cayleyHomeomorph, cayleyHomeomorphInv]
    exact (cayley_standardAutomorphism u a x).trans h2.symm
  have hmd_e : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z := by
    simpa [e] using
      (contMDiff_cayleyHomeomorph_inv.mdifferentiable (by simp) |>.mdifferentiableAt (x := z))
  have hmd_einv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) einv (Gd (e z)) := by
    simpa [einv] using
      (contMDiff_cayleyHomeomorph.mdifferentiable (by simp) |>.mdifferentiableAt
        (x := Gd (e z)))
  have hmd_G : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Gd (e z) := by
    have hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Gd := by
      simpa [Gd] using (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := 1) G)
    exact hG.mdifferentiableAt one_ne_zero
  rw [show (⇑(unitDiscStandardAutomorphismEquiv u a) : Complex.UnitDisc → Complex.UnitDisc) =
      fun z => einv (Gd (e z)) from hg_eq]
  exact hmd_einv.comp z (hmd_G.comp z hmd_e)

lemma unitDiscAut_mdifferentiableAt (g : unitDiscAut) (z : Complex.UnitDisc) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g : Equiv.Perm Complex.UnitDisc) z := by
  obtain ⟨u, a, hg⟩ := mem_unitDiscAut_iff.mp g.property
  rw [show (g : Equiv.Perm Complex.UnitDisc) = unitDiscStandardAutomorphismEquiv u a from hg]
  exact unitDiscStandardAutomorphism_mdifferentiableAt u a z

lemma upperHalfPlane_hyperbolicMetric_inner_eq (z : _root_.UpperHalfPlane)
    (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    TauCeti.UpperHalfPlane.hyperbolicMetric.metric.inner z v w = inner ℝ v w := by
  rw [TauCeti.UpperHalfPlane.hyperbolicMetric_metric,
    _root_.UpperHalfPlane.poincareRiemannianMetric_inner,
    _root_.UpperHalfPlane.inner_tangentSpace]

/-- The derivative of the Cayley transform composed with a standard disc automorphism. -/
private lemma mfderiv_cayleyHomeomorphInv_standardAutomorphism (u : Circle) (a : Complex.UnitDisc)
    (z : Complex.UnitDisc) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane)
        (unitDiscStandardAutomorphismEquiv u a z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun w : _root_.UpperHalfPlane => (rotationMatrix u * moebiusMatrix a) • w)
        (cayleyHomeomorphInv z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) z v) := by
  let G : GL (Fin 2) ℝ := rotationMatrix u * moebiusMatrix a
  let Gd : _root_.UpperHalfPlane → _root_.UpperHalfPlane := fun w => G • w
  let e : Complex.UnitDisc → _root_.UpperHalfPlane := cayleyHomeomorphInv
  have hmd_e : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z := by
    simpa [e] using
      (contMDiff_cayleyHomeomorph_inv.mdifferentiable (by simp) |>.mdifferentiableAt (x := z))
  have hmd_e_g : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e
      (unitDiscStandardAutomorphismEquiv u a z) := by
    simpa [e] using
      (contMDiff_cayleyHomeomorph_inv.mdifferentiable (by simp) |>.mdifferentiableAt
        (x := unitDiscStandardAutomorphismEquiv u a z))
  have hmd_G : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Gd (e z) := by
    have hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Gd := by
      simpa [Gd] using (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := 1) G)
    exact hG.mdifferentiableAt one_ne_zero
  have hmd_g : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (unitDiscStandardAutomorphismEquiv u a) z :=
    unitDiscStandardAutomorphism_mdifferentiableAt u a z
  have hderiv_e_g :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (unitDiscStandardAutomorphismEquiv u a z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z v) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Gd ∘ e) z v := by
    rw [← mfderiv_comp_apply (x := z) hmd_e_g hmd_g v]
    exact congrArg (fun f : Complex.UnitDisc → _root_.UpperHalfPlane =>
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v)
      (funext fun x => cayley_standardAutomorphism u a x)
  exact hderiv_e_g.trans (mfderiv_comp_apply (x := z) hmd_G hmd_e v)

/-- Every standard disc automorphism is a Riemannian isometry of the standard disc metric. -/
theorem unitDiscStandardAutomorphism_isometry (u : Circle) (a : Complex.UnitDisc) :
    ∀ (z : Complex.UnitDisc) (v w : TangentSpace 𝓘(ℝ, ℂ) z),
      unitDiscHyperbolicMetric.metric.inner (unitDiscStandardAutomorphismEquiv u a z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z w) =
      unitDiscHyperbolicMetric.metric.inner z v w := by
  intro z v w
  let G : GL (Fin 2) ℝ := rotationMatrix u * moebiusMatrix a
  let Gd : _root_.UpperHalfPlane → _root_.UpperHalfPlane := fun w => G • w
  let e : Complex.UnitDisc → _root_.UpperHalfPlane := cayleyHomeomorphInv
  have hGz : e (unitDiscStandardAutomorphismEquiv u a z) = Gd (e z) := by
    simpa [Gd, G] using cayley_standardAutomorphism u a z
  calc
    unitDiscHyperbolicMetric.metric.inner (unitDiscStandardAutomorphismEquiv u a z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z w)
      = TauCeti.UpperHalfPlane.hyperbolicMetric.metric.inner
          (e (unitDiscStandardAutomorphismEquiv u a z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (unitDiscStandardAutomorphismEquiv u a z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z v))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (unitDiscStandardAutomorphismEquiv u a z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (unitDiscStandardAutomorphismEquiv u a) z w)) := by
        rw [unitDiscHyperbolicMetric_inner]
    _ = TauCeti.UpperHalfPlane.hyperbolicMetric.metric.inner (Gd (e z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Gd (e z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z v))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Gd (e z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z w)) := by
        rw [mfderiv_cayleyHomeomorphInv_standardAutomorphism u a z v,
          mfderiv_cayleyHomeomorphInv_standardAutomorphism u a z w, hGz]
    _ = TauCeti.UpperHalfPlane.hyperbolicMetric.metric.inner (e z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z w) := by
        rw [upperHalfPlane_hyperbolicMetric_inner_eq, upperHalfPlane_hyperbolicMetric_inner_eq]
        simpa only [Gd] using
          (_root_.UpperHalfPlane.inner_mfderiv_smul G (e z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z w))
    _ = unitDiscHyperbolicMetric.metric.inner z v w := by
        rw [unitDiscHyperbolicMetric_inner]

/-- Every holomorphic automorphism of the unit disc is a Riemannian isometry of the standard disc
metric. -/
theorem unitDiscAut_isometry (g : unitDiscAut) :
    ∀ (z : Complex.UnitDisc) (v w : TangentSpace 𝓘(ℝ, ℂ) z),
      unitDiscHyperbolicMetric.metric.inner (((g : Equiv.Perm Complex.UnitDisc) z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g : Equiv.Perm Complex.UnitDisc) z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g : Equiv.Perm Complex.UnitDisc) z w) =
      unitDiscHyperbolicMetric.metric.inner z v w := by
  intro z v w
  obtain ⟨u, a, hg⟩ := mem_unitDiscAut_iff.mp g.property
  rw [show (g : Equiv.Perm Complex.UnitDisc) = unitDiscStandardAutomorphismEquiv u a from hg]
  exact unitDiscStandardAutomorphism_isometry u a z v w

/-- The real `GL(2, ℝ)` matrix attached to a disc automorphism via its standard parameters. -/
noncomputable def discAutMatrix (e : unitDiscAut) : GL (Fin 2) ℝ :=
  rotationMatrix (unitDiscAutEquivProd e).1 * moebiusMatrix (unitDiscAutEquivProd e).2

lemma cayley_discAutMatrix (e : unitDiscAut) (z : Complex.UnitDisc) :
    cayleyHomeomorphInv ((e : Equiv.Perm Complex.UnitDisc) z) =
      discAutMatrix e • cayleyHomeomorphInv z := by
  let p := unitDiscAutEquivProd e
  have he : e = unitDiscAutEquivProd.symm p :=
    (unitDiscAutEquivProd.symm_apply_apply e).symm
  rw [he, coe_unitDiscAutEquivProd_symm_apply]
  simpa [discAutMatrix, p] using cayley_standardAutomorphism p.1 p.2 z

lemma discAutMatrix_det_pos (e : unitDiscAut) : 0 < (discAutMatrix e).det.val := by
  unfold discAutMatrix
  rw [map_mul, Units.val_mul]
  exact mul_pos (rotationMatrix_det_pos _) (moebiusMatrix_det_pos _)

/-- The projective action of `Aut(𝔻)` on the upper half-plane as a monoid homomorphism into
`PGL(2, ℝ)`. -/
noncomputable def unitDiscAutToPGL : unitDiscAut →* PGL(2, ℝ) where
  toFun e := Matrix.ProjGenLinGroup.mk (discAutMatrix e)
  map_one' := by
    apply TauCeti.UpperHalfPlane.pglToIsom_injective
    simp only [TauCeti.UpperHalfPlane.pglToIsom_mk, map_one]
    refine RiemannianIsometry.ext fun w => ?_
    obtain ⟨z, rfl⟩ := cayleyHomeomorphInv.surjective w
    rw [TauCeti.UpperHalfPlane.glToIsom_apply, RiemannianIsometry.one_apply]
    have h := cayley_discAutMatrix (1 : unitDiscAut) z
    simpa using h.symm
  map_mul' e₁ e₂ := by
    apply TauCeti.UpperHalfPlane.pglToIsom_injective
    simp only [TauCeti.UpperHalfPlane.pglToIsom_mk, map_mul]
    refine RiemannianIsometry.ext fun w => ?_
    obtain ⟨z, rfl⟩ := cayleyHomeomorphInv.surjective w
    rw [TauCeti.UpperHalfPlane.glToIsom_apply]
    have hcomp : (TauCeti.UpperHalfPlane.glToIsom (discAutMatrix e₁) *
        TauCeti.UpperHalfPlane.glToIsom (discAutMatrix e₂)) (cayleyHomeomorphInv z) =
        TauCeti.UpperHalfPlane.glToIsom (discAutMatrix e₁)
          (TauCeti.UpperHalfPlane.glToIsom (discAutMatrix e₂) (cayleyHomeomorphInv z)) :=
      RiemannianIsometry.mul_apply _ _ _
    rw [hcomp]
    rw [TauCeti.UpperHalfPlane.glToIsom_apply, TauCeti.UpperHalfPlane.glToIsom_apply]
    change discAutMatrix (e₁ * e₂) • cayleyHomeomorphInv z =
      discAutMatrix e₁ • (discAutMatrix e₂ • cayleyHomeomorphInv z)
    have hmul : ((e₁ * e₂ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z =
        (e₁ : Equiv.Perm Complex.UnitDisc)
          ((e₂ : Equiv.Perm Complex.UnitDisc) z) := by
      change ((e₁ : Equiv.Perm Complex.UnitDisc) *
        (e₂ : Equiv.Perm Complex.UnitDisc)) z =
        (e₁ : Equiv.Perm Complex.UnitDisc)
          ((e₂ : Equiv.Perm Complex.UnitDisc) z)
      exact Equiv.Perm.mul_apply e₁ e₂ z
    rw [← cayley_discAutMatrix e₂ z,
      ← cayley_discAutMatrix e₁ (((e₂ : Equiv.Perm Complex.UnitDisc) z)), ← hmul]
    exact (cayley_discAutMatrix (e₁ * e₂) z).symm

/-- The projective `PSL(2, ℝ)` matrix realization of the disc automorphism group. -/
noncomputable def unitDiscAutToPSL : unitDiscAut →* PSL(2, ℝ) where
  toFun e := Matrix.GLPos.toPSL (n := Fin 2) ⟨discAutMatrix e, discAutMatrix_det_pos e⟩
  map_one' := by
    apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    simp only [Matrix.GLPos.toPGL_toPSL, map_one]
    change Matrix.ProjGenLinGroup.mk (discAutMatrix 1) = 1
    simpa [unitDiscAutToPGL] using map_one unitDiscAutToPGL
  map_mul' e₁ e₂ := by
    apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    simp only [Matrix.GLPos.toPGL_toPSL, map_mul]
    change Matrix.ProjGenLinGroup.mk (discAutMatrix (e₁ * e₂)) =
      Matrix.ProjGenLinGroup.mk (discAutMatrix e₁) *
        Matrix.ProjGenLinGroup.mk (discAutMatrix e₂)
    simpa [unitDiscAutToPGL] using map_mul unitDiscAutToPGL e₁ e₂

private lemma toPGL_unitDiscAutToPSL (e : unitDiscAut) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (unitDiscAutToPSL e) = unitDiscAutToPGL e := by
  change Matrix.ProjectiveSpecialLinearGroup.toPGL
      (Matrix.GLPos.toPSL (n := Fin 2) ⟨discAutMatrix e, discAutMatrix_det_pos e⟩) =
    Matrix.ProjGenLinGroup.mk (discAutMatrix e)
  rw [Matrix.GLPos.toPGL_toPSL]

/-- The projective `GL(2, ℝ)` action of a disc automorphism on the upper half-plane is its action
after the Cayley transform. -/
lemma unitDiscAutToPGL_smul_cayley (e : unitDiscAut) (z : Complex.UnitDisc) :
    (unitDiscAutToPGL e) • cayleyHomeomorphInv z =
      cayleyHomeomorphInv ((e : Equiv.Perm Complex.UnitDisc) z) := by
  rw [← TauCeti.UpperHalfPlane.pglToIsom_apply]
  rw [show unitDiscAutToPGL e = Matrix.ProjGenLinGroup.mk (discAutMatrix e) from rfl]
  rw [TauCeti.UpperHalfPlane.pglToIsom_mk, TauCeti.UpperHalfPlane.glToIsom_apply]
  exact (cayley_discAutMatrix e z).symm

/-- The `PSL(2, ℝ)` action of a disc automorphism on the upper half-plane is its action after the
Cayley transform. -/
lemma unitDiscAutToPSL_smul_cayley (e : unitDiscAut) (z : Complex.UnitDisc) :
    (unitDiscAutToPSL e) • cayleyHomeomorphInv z =
      cayleyHomeomorphInv ((e : Equiv.Perm Complex.UnitDisc) z) := by
  rw [← TauCeti.UpperHalfPlane.pslToIsom_apply]
  have h : TauCeti.UpperHalfPlane.pslToIsom (unitDiscAutToPSL e) =
      TauCeti.UpperHalfPlane.pglToIsom (unitDiscAutToPGL e) := by
    rw [← TauCeti.UpperHalfPlane.pglToIsom_toPGL]
    rw [toPGL_unitDiscAutToPSL]
  rw [h, TauCeti.UpperHalfPlane.pglToIsom_apply]
  exact unitDiscAutToPGL_smul_cayley e z

lemma unitDiscAutToPGL_injective : Function.Injective unitDiscAutToPGL := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Equiv.ext
  intro z
  have hz := congrArg (fun q : PGL(2, ℝ) => q • cayleyHomeomorphInv z) h
  rw [unitDiscAutToPGL_smul_cayley e₁ z, unitDiscAutToPGL_smul_cayley e₂ z] at hz
  exact cayleyHomeomorphInv.injective hz

lemma unitDiscAutToPSL_injective : Function.Injective unitDiscAutToPSL := by
  intro e₁ e₂ h
  apply unitDiscAutToPGL_injective
  rw [← toPGL_unitDiscAutToPSL e₁, ← toPGL_unitDiscAutToPSL e₂]
  exact congrArg Matrix.ProjectiveSpecialLinearGroup.toPGL h

end UnitDiscHyperbolic

end TauCeti

end

end
