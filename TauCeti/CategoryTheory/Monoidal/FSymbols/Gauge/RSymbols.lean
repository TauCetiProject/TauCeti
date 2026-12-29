/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal

/-!
# Normalized changes of fusion basis on R-symbols

A normalized gauge `g` changes the chosen bases of the fusion spaces, and with them the matrices of
a braiding: `R'^{ab}_c = g^{ab}_c R^{ab}_c (g^{ba}_c)⁻¹`. The result is a system of R-symbols for
the changed F-symbols `g • P`, because each hexagon equation for the changed matrices is the
original one multiplied on the left and on the right by invertible matrices.

R-symbols for different F-symbols have different types, so the gauge group does not act on
`TauCeti.RSymbols P` for one `P`. It acts on the pairs of F-symbols and R-symbols for them.

## Main definitions

* `TauCeti.PreRSymbols.changeGauge` and `TauCeti.RSymbols.changeGauge`: the changed pre-R-symbols
  and R-symbols, for the F-symbols `g • P`.
* `TauCeti.FusionRules.gaugeGroup.instMulActionSigmaRSymbols`: the action of the gauge group on
  pairs `⟨P, Q⟩` with `Q : TauCeti.RSymbols P`.

## Main results

* `TauCeti.PreRSymbols.hexagonForwardAt_changeGauge_iff` and
  `TauCeti.PreRSymbols.hexagonReverseAt_changeGauge_iff`: a gauge change preserves and reflects each
  hexagon equation at fixed outer indices.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eqs. (239)–(242), pp. 90–91.
-/

public section

open Matrix

open scoped Kronecker

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N}

open FusionRules.gaugeGroup

namespace PreRSymbols

variable (g h : N.gaugeGroup R) (X : PreRSymbols P)

/-- Pre-R-symbols after the change of fusion basis by the normalized gauge `g`: the matrix
`R^{ab}_c` becomes `g^{ab}_c R^{ab}_c (g^{ba}_c)⁻¹`. -/
def changeGauge : PreRSymbols (g • P) where
  R a b c := (g.val a b c).val * X.R a b c * (g.val b a c).inv
  Rinv a b c := (g.val b a c).val * X.Rinv a b c * (g.val a b c).inv
  R_mul_Rinv a b c :=
    mul_mul_mul_mul_mul_eq_one (g.val a b c).val_inv (g.val b a c).inv_val (X.R_mul_Rinv a b c)
  Rinv_mul_R a b c :=
    mul_mul_mul_mul_mul_eq_one (g.val b a c).val_inv (g.val a b c).inv_val (X.Rinv_mul_R a b c)

@[simp]
theorem changeGauge_R (a b c : ι) :
    (X.changeGauge g).R a b c = (g.val a b c).val * X.R a b c * (g.val b a c).inv := (rfl)

@[simp]
theorem changeGauge_Rinv (a b c : ι) :
    (X.changeGauge g).Rinv a b c = (g.val b a c).val * X.Rinv a b c * (g.val a b c).inv := (rfl)

/-- The identity gauge does not change the R-matrices. -/
@[simp]
theorem changeGauge_one_R : (X.changeGauge 1).R = X.R := by
  funext a b c
  simp only [changeGauge_R, Units.inv_eq_val_inv, OneMemClass.coe_one, Pi.one_apply, inv_one,
    Units.val_one, Matrix.mul_one, Matrix.one_mul]

/-- Successive changes of fusion basis multiply the gauges in order. -/
theorem changeGauge_mul_R : (X.changeGauge (g * h)).R = ((X.changeGauge h).changeGauge g).R := by
  funext a b c
  simp only [changeGauge_R, Units.inv_eq_val_inv, Subgroup.coe_mul, Pi.mul_apply,
    _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

private theorem changeGauge_R_mul (a b c : ι) :
    (X.changeGauge g).R a b c * (g.val b a c).val = (g.val a b c).val * X.R a b c := by
  rw [changeGauge_R, Matrix.mul_assoc, (g.val b a c).inv_val, Matrix.mul_one]

/-- The gauge change of the matrix of `β_{a,b} ▷ c`. -/
private theorem braidWhiskerRight_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidWhiskerRight a b c d * (left g b a c d).val =
      (left g a b c d).val * X.braidWhiskerRight a b c d := by
  rw [braidWhiskerRight_eq, braidWhiskerRight_eq, left_val, left_val]
  exact blockDiagonal'_kronecker_mul_eq_mul (fun _ ↦ X.changeGauge_R_mul g _ _ _)
    (fun _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm)

/-- The gauge change of the matrix of `a ◁ β_{b,c}`. -/
private theorem braidWhiskerLeft_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidWhiskerLeft a b c d * (right g a c b d).val =
      (right g a b c d).val * X.braidWhiskerLeft a b c d := by
  rw [braidWhiskerLeft_eq, braidWhiskerLeft_eq, right_val, right_val]
  exact blockDiagonal'_kronecker_mul_eq_mul (fun _ ↦ X.changeGauge_R_mul g _ _ _)
    (fun _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm)

/-- The gauge change of the matrix of `β_{a, b ⊗ c}`. -/
private theorem braidTensorRight_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidTensorRight a b c d * (left g b c a d).val =
      (right g a b c d).val * X.braidTensorRight a b c d := by
  rw [braidTensorRight_eq, braidTensorRight_eq, right_val, left_val]
  exact blockDiagonal'_kronecker_mul_eq_mul
    (fun _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm) (fun _ ↦ X.changeGauge_R_mul g _ _ _)

/-- The gauge change of the matrix of `β_{a ⊗ b, c}`. -/
private theorem braidTensorLeft_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidTensorLeft a b c d * (right g c a b d).val =
      (left g a b c d).val * X.braidTensorLeft a b c d := by
  rw [braidTensorLeft_eq, braidTensorLeft_eq, left_val, right_val]
  exact blockDiagonal'_kronecker_mul_eq_mul
    (fun _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm) (fun _ ↦ X.changeGauge_R_mul g _ _ _)

/-- A gauge change preserves and reflects the forward hexagon at fixed outer indices. -/
@[simp]
theorem hexagonForwardAt_changeGauge_iff {a b c : ι} :
    (X.changeGauge g).HexagonForwardAt a b c ↔ X.HexagonForwardAt a b c := by
  rw [hexagonForwardAt_iff_mul, hexagonForwardAt_iff_mul, smul_fSymbols_toPreFSymbols]
  exact forall_congr' fun d ↦ eq_iff_eq_of_mul_units_eq_units_mul (left g a b c d) (right g b c a d)
    (mul_mul_mul_eq_mul_mul_mul_of_mul_eq_mul
      (smul_preFSymbols_F_mul_right g _ a b c d)
      (X.braidTensorRight_changeGauge g a b c d)
      (smul_preFSymbols_F_mul_right g _ b c a d))
    (mul_mul_mul_eq_mul_mul_mul_of_mul_eq_mul
      (X.braidWhiskerRight_changeGauge g a b c d)
      (smul_preFSymbols_F_mul_right g _ b a c d)
      (X.braidWhiskerLeft_changeGauge g b a c d))

/-- A gauge change preserves and reflects the reverse hexagon at fixed outer indices. -/
@[simp]
theorem hexagonReverseAt_changeGauge_iff {a b c : ι} :
    (X.changeGauge g).HexagonReverseAt a b c ↔ X.HexagonReverseAt a b c := by
  rw [hexagonReverseAt_iff_mul, hexagonReverseAt_iff_mul, smul_fSymbols_toPreFSymbols]
  exact forall_congr' fun d ↦ eq_iff_eq_of_mul_units_eq_units_mul (right g a b c d) (left g c a b d)
    (mul_mul_mul_eq_mul_mul_mul_of_mul_eq_mul
      (smul_preFSymbols_Finv_mul_left g _ a b c d)
      (X.braidTensorLeft_changeGauge g a b c d)
      (smul_preFSymbols_Finv_mul_left g _ c a b d))
    (mul_mul_mul_eq_mul_mul_mul_of_mul_eq_mul
      (X.braidWhiskerLeft_changeGauge g a b c d)
      (smul_preFSymbols_Finv_mul_left g _ a c b d)
      (X.braidWhiskerRight_changeGauge g a c b d))

end PreRSymbols

namespace RSymbols

/-- Pairs of F-symbols and R-symbols for them are equal when their F-symbols and their R-matrices
are. -/
theorem sigma_ext {P' : FSymbols R N} {Q : RSymbols P} {Q' : RSymbols P'} (h : P = P')
    (hR : Q.R = Q'.R) : (⟨P, Q⟩ : Σ P : FSymbols R N, RSymbols P) = ⟨P', Q'⟩ := by
  subst h
  rw [show Q = Q' from RSymbols.ext hR]

variable (g h : N.gaugeGroup R) (Q : RSymbols P)

/-- R-symbols after the change of fusion basis by the normalized gauge `g`, as R-symbols for the
changed F-symbols `g • P`. -/
def changeGauge : RSymbols (g • P) where
  toPreRSymbols := Q.toPreRSymbols.changeGauge g
  hexagon_forward a b c :=
    (Q.toPreRSymbols.hexagonForwardAt_changeGauge_iff g).mpr (Q.hexagon_forward a b c)
  hexagon_reverse a b c :=
    (Q.toPreRSymbols.hexagonReverseAt_changeGauge_iff g).mpr (Q.hexagon_reverse a b c)

@[simp]
theorem changeGauge_toPreRSymbols :
    (Q.changeGauge g).toPreRSymbols = Q.toPreRSymbols.changeGauge g := (rfl)

end RSymbols

namespace FusionRules.gaugeGroup

/-- The gauge group acts on pairs of F-symbols and R-symbols for them. -/
instance instSMulSigmaRSymbols : SMul (N.gaugeGroup R) (Σ P : FSymbols R N, RSymbols P) where
  smul g x := ⟨g • x.1, x.2.changeGauge g⟩

@[simp]
theorem smul_sigma_mk (g : N.gaugeGroup R) (P : FSymbols R N) (Q : RSymbols P) :
    g • (⟨P, Q⟩ : Σ P : FSymbols R N, RSymbols P) = ⟨g • P, Q.changeGauge g⟩ := (rfl)

/-- **The gauge action on braided fusion data.** Normalized gauges act on pairs of F-symbols and
R-symbols for them, preserving the pentagon and both hexagons. -/
instance instMulActionSigmaRSymbols :
    MulAction (N.gaugeGroup R) (Σ P : FSymbols R N, RSymbols P) where
  one_smul := by
    rintro ⟨P, Q⟩
    rw [smul_sigma_mk]
    refine RSymbols.sigma_ext (one_smul _ P) ?_
    rw [RSymbols.changeGauge_toPreRSymbols, PreRSymbols.changeGauge_one_R]
  mul_smul g h := by
    rintro ⟨P, Q⟩
    rw [smul_sigma_mk, smul_sigma_mk, smul_sigma_mk]
    refine RSymbols.sigma_ext (mul_smul g h P) ?_
    simp only [RSymbols.changeGauge_toPreRSymbols, PreRSymbols.changeGauge_mul_R]

end FusionRules.gaugeGroup

end TauCeti
