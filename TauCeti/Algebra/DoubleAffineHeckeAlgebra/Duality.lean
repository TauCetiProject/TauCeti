/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Group.Units.Opposite
public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.YElements
import TauCeti.Algebra.Algebra.ScalarUnits
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Group.Units.Basic

/-!
# The duality anti-involution of the GL double affine Hecke algebra

The double affine Hecke algebra of `GL (n + 1)` has an anti-automorphism fixing the scalars and
every finite Hecke generator and exchanging the two Laurent subalgebras:
`φ (X i) = (Y i)⁻¹`, `φ (Y i) = (X i)⁻¹` and `φ (T i) = T i`. Both parameters `q` and `t` are
fixed, and `φ` is an involution.

In the cyclic presentation the image of the rotation has to be named as well. It is
`X n (T 0 ⋯ T (n - 1))⁻¹`, equivalently `t ^ (-n) T (n - 1) ⋯ T 0 X 0`. The cyclic relations for
this element are the relations between the coordinates `X` and the elements `Y` in the double
affine braid group; the quadratic relation is not used for them.

## Main definitions

* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.dual`: the dual family in the opposite algebra.
* `TauCeti.DoubleAffineHeckeAlgebra.dualityEquiv`: duality as an isomorphism with the opposite
  algebra.
* `TauCeti.DoubleAffineHeckeAlgebra.duality`: the underlying linear map of the algebra to itself.

## Main results

* `TauCeti.DoubleAffineHeckeAlgebra.hom_ext_X_zero_Y_zero`: a map out of the algebra is determined
  by its values on `X 0`, `Y 0` and the finite Hecke generators.
* `TauCeti.DoubleAffineHeckeAlgebra.duality_X`, `TauCeti.DoubleAffineHeckeAlgebra.duality_Y`,
  `TauCeti.DoubleAffineHeckeAlgebra.duality_T`: the characterizing values.
* `TauCeti.DoubleAffineHeckeAlgebra.duality_duality`: duality is an involution.

## References

* I. G. Macdonald, *Affine Hecke algebras and orthogonal polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §3.5 and §4.7.
* I. Cherednik, *Double Affine Hecke Algebras*, London Mathematical Society Lecture Note Series 319,
  Cambridge University Press, 2005.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra

open Algebra renaming commute_unitsMap_algebraMap_left → commute_scalar
open BraidGroup MulOpposite

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

namespace CyclicData

variable (d : CyclicData k A q t n)

local notation "s" => Units.map (algebraMap k A : k →* A)

/-! ### The relations in the group of units -/

private theorem cross_units (i : Fin n) :
    d.T i * d.X i.castSucc * d.T i = s t * d.X i.succ :=
  Units.ext (by simpa using d.cross i)

private theorem wrap_X_units : d.π * d.X (Fin.last n) = s q⁻¹ * d.X 0 * d.π :=
  Units.ext (by simpa using d.wrap_X)

/-- The product `T 0 ⋯ T (i - 1)`. -/
private def up (i : ℕ) : Aˣ := d.toCyclicBraidData.braidHom (prodSigmaIco 0 i)

/-- The product `(T 0)⁻¹ ⋯ (T (i - 1))⁻¹`. -/
private def upInv (i : ℕ) : Aˣ := d.toCyclicBraidData.invBraidHom (prodSigmaIco 0 i)

private theorem up_succ (i : Fin n) : d.up (i + 1) = d.up i * d.T i := by
  rw [up, up, prodSigmaIco_succ (Nat.zero_le _) (by simp), map_mul, Fin.eta,
    CyclicBraidData.braidHom_sigma, toCyclicBraidData_T]

private theorem upInv_succ (i : Fin n) : d.upInv (i + 1) = d.upInv i * (d.T i)⁻¹ := by
  rw [upInv, upInv, prodSigmaIco_succ (Nat.zero_le _) (by simp), map_mul, Fin.eta,
    CyclicBraidData.invBraidHom_sigma, toCyclicBraidData_T]

/-- Iterating the cross relation: `(T 0)⁻¹ ⋯ (T (i - 1))⁻¹ X i` is
`t ^ (-i) X 0 T 0 ⋯ T (i - 1)`. -/
private theorem upInv_mul_X (i : Fin (n + 1)) :
    s (t ^ (i : ℕ)) * (d.upInv i * d.X i) = d.X 0 * d.up i := by
  induction i using Fin.induction with
  | zero => simp [up, upInv]
  | succ i ih =>
    have h : s t * ((d.T i)⁻¹ * d.X i.succ) = d.X i.castSucc * d.T i := by
      rw [(commute_scalar t _).left_comm, ← d.cross_units i]
      group
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, upInv_succ, up_succ, ← mul_assoc (d.X 0), ← ih, pow_succ, map_mul]
    calc _ = s (t ^ (i : ℕ)) * (s t * (d.upInv i * ((d.T i)⁻¹ * d.X i.succ))) := by
          simp only [mul_assoc]
      _ = _ := by rw [(commute_scalar t (d.upInv i)).left_comm, h]; simp only [mul_assoc]

private theorem commute_X_last_up {i : ℕ} (hi : i < n) :
    Commute (d.X (Fin.last n)) (d.up i) :=
  commute_map_prodSigmaIco _ fun j _ hj ↦ by
    rw [CyclicBraidData.braidHom_sigma, toCyclicBraidData_T]
    exact (d.cross_distant j _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).symm

private theorem Y_zero_units : d.toCyclicBraidData.Y 0 = d.up n * d.π⁻¹ := by
  rw [CyclicBraidData.Y_zero, toCyclicBraidData_π, up]

private theorem Y_last_units : d.toCyclicBraidData.Y (Fin.last n) = d.π⁻¹ * d.upInv n := by
  rw [CyclicBraidData.Y_last, toCyclicBraidData_π, upInv]

/-! ### The dual rotation -/

/-- The unit `X n (T 0 ⋯ T (n - 1))⁻¹`, which becomes the rotation of the dual family. -/
def dualRotation : Aˣ := d.X (Fin.last n) * ((List.finRange n).map d.T).prod⁻¹

/-- The defining formula of `CyclicData.dualRotation`. -/
theorem dualRotation_def :
    d.dualRotation = d.X (Fin.last n) * ((List.finRange n).map d.T).prod⁻¹ := (rfl)

private theorem dualRotation_eq_mul_up : d.dualRotation = d.X (Fin.last n) * (d.up n)⁻¹ := by
  rw [dualRotation_def, up, CyclicBraidData.braidHom_prodSigmaIco, toCyclicBraidData_T]
  simp

/-- The dual rotation times `Y 0` is `X n π⁻¹`, before normalization. -/
private theorem dualRotation_mul_Y_zero :
    d.dualRotation * d.toCyclicBraidData.Y 0 = d.X (Fin.last n) * d.π⁻¹ := by
  rw [dualRotation_eq_mul_up, Y_zero_units]
  group

private theorem X_last_mul_inv_π :
    d.X (Fin.last n) * d.π⁻¹ = s q⁻¹ * (d.π⁻¹ * d.X 0) := by
  have h := d.wrap_X_units
  rw [(commute_scalar _ _).left_comm]
  rw [← mul_left_cancel_iff (a := d.π), ← mul_assoc, h]
  group

private theorem T_mul_dualRotation {i j : Fin n} (h : i.val + 1 = j.val) :
    d.T i * d.dualRotation = d.dualRotation * d.T j := by
  have hB : d.up n * d.T i = d.T j * d.up n := by
    have := congrArg d.toCyclicBraidData.braidHom (prodSigmaIco_mul_sigma (n := n + 1) (a := 0)
      (b := n) h (Nat.zero_le _) (by omega) (by simp))
    simpa only [up, map_mul, CyclicBraidData.braidHom_sigma, toCyclicBraidData_T] using this
  have hX : Commute (d.T i) (d.X (Fin.last n)) :=
    d.cross_distant i _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  rw [dualRotation_eq_mul_up, ← mul_assoc, hX.eq, mul_assoc, mul_assoc]
  congr 1
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hB, mul_inv_cancel_right]

/-- Squaring the dual rotation collects `X n (T (n - 1))⁻¹ X n`, which commutes with `T (n - 1)`,
and the inverse of a product of crossings carrying `T (n - 1)` to `T 0`. -/
private theorem T_mul_dualRotation_sq {i j : Fin n} (hi : i.val + 1 = n) (hj : j.val = 0) :
    d.T i * d.dualRotation ^ 2 = d.dualRotation ^ 2 * d.T j := by
  have hlast : Fin.last n = i.succ := Fin.ext (by simp [hi])
  have hup : d.up n = d.up i * d.T i := by rw [← up_succ, hi]
  have hsq : d.dualRotation ^ 2 =
      d.X i.succ * (d.T i)⁻¹ * d.X i.succ * (d.up n * d.up i)⁻¹ := by
    have hc := (d.commute_X_last_up i.isLt).inv_right.eq
    rw [hlast] at hc
    rw [dualRotation_eq_mul_up, hlast, sq, mul_inv_rev (d.up n)]
    nth_rw 1 [hup]
    simp only [mul_inv_rev, mul_assoc]
    rw [← mul_assoc (d.up i)⁻¹ (d.X i.succ), ← hc, mul_assoc]
  have hX : Commute (d.T i) (d.X i.succ * (d.T i)⁻¹ * d.X i.succ) := by
    have h : s t * (d.X i.succ * (d.T i)⁻¹ * d.X i.succ) =
        d.T i * (d.X i.castSucc * d.X i.succ) := by
      rw [← mul_assoc, ← mul_assoc, ← d.cross_units i]
      group
    have h' : Commute (d.T i) (s t * (d.X i.succ * (d.T i)⁻¹ * d.X i.succ)) := by
      rw [h]
      exact (Commute.refl _).mul_right (d.commute_T_X_mul_X i)
    simpa only [inv_mul_cancel_left] using ((commute_scalar t _).symm.inv_right).mul_right h'
  have hB : SemiconjBy (d.up n * d.up i) (d.T i) (d.T j) := by
    have h := (semiconjBy_prodSigmaIco_mul_prodSigmaIco (n := n + 1) (i := j) (j := i)
      (by simp [Fin.le_def, hj])).map d.toCyclicBraidData.braidHom
    simpa only [up, hi, hj, map_mul, CyclicBraidData.braidHom_sigma, toCyclicBraidData_T] using h
  rw [hsq, ← mul_assoc, hX.eq, mul_assoc, mul_assoc (_ * _ * _)]
  congr 1
  exact hB.inv_symm_left.eq.symm

/-- The element `Y 1`, before normalization. -/
private theorem Y_succ_of_val_eq_zero {j : Fin n} (hj : j.val = 0) :
    d.toCyclicBraidData.Y j.succ =
      d.toCyclicBraidData.braidHom (prodSigmaIco 1 n) * d.π⁻¹ * (d.T j)⁻¹ := by
  have h0 : j.castSucc = 0 := Fin.ext hj
  have hj' : (⟨0, j.pos⟩ : Fin n) = j := Fin.ext hj.symm
  rw [CyclicBraidData.Y_succ, h0, CyclicBraidData.Y_zero,
    ← sigma_mul_prodSigmaIco (n := n + 1) (c := ⟨0, j.pos⟩) j.pos (by simp), map_mul,
    CyclicBraidData.braidHom_sigma]
  simp only [hj', toCyclicBraidData_T, toCyclicBraidData_π, zero_add]
  group

/-- Both sides are `t X n T 0 ⋯ T (n - 2) π⁻² (T 0)⁻¹`. -/
private theorem Y_zero_mul_X_last_mul_inv_π {j : Fin n} (hj : j.val = 0) :
    d.toCyclicBraidData.Y 0 * (d.X (Fin.last n) * d.π⁻¹) =
      s t * (d.X (Fin.last n) * d.π⁻¹ * d.toCyclicBraidData.Y j.succ) := by
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := Nat.sub_add_cancel j.pos
  have hlast : Fin.last n = i.succ := Fin.ext (by simp [hi])
  have hup : d.up n = d.up i * d.T i := by rw [← up_succ, hi]
  -- The rotation lowers `T 1 ⋯ T (n - 1)` to `T 0 ⋯ T (n - 2)`.
  have hπ : SemiconjBy d.π⁻¹ (d.toCyclicBraidData.braidHom (prodSigmaIco 1 n)) (d.up i) := by
    have h := semiconjBy_map_prodSigmaIco (n := n + 1) d.toCyclicBraidData.braidHom (w := d.π⁻¹)
      (a := 0) (b := i) (fun a b hab ↦ by
        rw [CyclicBraidData.braidHom_sigma, CyclicBraidData.braidHom_sigma, toCyclicBraidData_T]
        exact SemiconjBy.inv_symm_left (d.cyclic_T a b hab)) (by simp [hi])
    rwa [hi] at h
  have hw : (d.T i)⁻¹ * (d.π⁻¹ * d.π⁻¹) = d.π⁻¹ * d.π⁻¹ * (d.T j)⁻¹ := by
    simpa only [mul_inv_rev, sq] using congrArg (·⁻¹) (d.wrap_T i j hi hj)
  have hXπ : d.π⁻¹ * d.X i.succ = d.X i.castSucc * d.π⁻¹ :=
    (SemiconjBy.inv_symm_left (d.cyclic_X i)).eq
  have hTX : d.T i * d.X i.castSucc = s t * (d.X i.succ * (d.T i)⁻¹) := by
    rw [← mul_assoc, ← d.cross_units i, mul_inv_cancel_right]
  have hcX : Commute (d.X i.succ) (d.up i) := hlast ▸ d.commute_X_last_up i.isLt
  rw [hlast]
  calc d.toCyclicBraidData.Y 0 * (d.X i.succ * d.π⁻¹)
      = d.up i * (d.T i * d.X i.castSucc) * (d.π⁻¹ * d.π⁻¹) := by
        rw [Y_zero_units, hup]
        simp only [mul_assoc]
        rw [← mul_assoc d.π⁻¹ (d.X i.succ), hXπ, mul_assoc]
    _ = s t * (d.X i.succ * d.up i * ((d.T i)⁻¹ * (d.π⁻¹ * d.π⁻¹))) := by
        rw [hTX, hcX.eq, (commute_scalar t (d.up i)).symm.left_comm]
        simp only [mul_assoc]
    _ = s t * (d.X i.succ * (d.up i * d.π⁻¹) * d.π⁻¹ * (d.T j)⁻¹) := by
        rw [hw]
        simp only [mul_assoc]
    _ = _ := by
        rw [← hπ.eq, d.Y_succ_of_val_eq_zero hj]
        simp only [mul_assoc]

/-- The dual rotation carries `Y 1` to `Y 0`, up to the normalization of the `Y`-elements. -/
private theorem Y_zero_mul_dualRotation {j : Fin n} (hj : j.val = 0) :
    d.toCyclicBraidData.Y 0 * d.dualRotation =
      s t * (d.dualRotation * d.toCyclicBraidData.Y j.succ) := by
  have hP : d.dualRotation = d.X (Fin.last n) * d.π⁻¹ * (d.toCyclicBraidData.Y 0)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, dualRotation_mul_Y_zero]
  have hc := (d.toCyclicBraidData.commute_Y 0 j.succ).inv_left
  rw [hP, ← mul_assoc, d.Y_zero_mul_X_last_mul_inv_π hj]
  simp only [mul_assoc]
  rw [hc.eq]

/-- The dual rotation lowers the index of the `Y`-elements. -/
private theorem unitY_mul_dualRotation (i : Fin n) :
    d.unitY i.castSucc * d.dualRotation = d.dualRotation * d.unitY i.succ := by
  suffices h : d.toCyclicBraidData.Y i.castSucc * d.dualRotation =
      s t * (d.dualRotation * d.toCyclicBraidData.Y i.succ) by
    have ht : t ^ ((i.succ.val : ℤ) - n) = t ^ ((i.castSucc.val : ℤ) - n) * t := by
      rw [← zpow_add_one, Fin.val_succ, Fin.val_castSucc]
      congr 1
      push_cast
      ring
    rw [unitY_def, unitY_def, mul_assoc, h, ht, map_mul, ← mul_assoc,
      ((commute_scalar _ _).mul_left (commute_scalar t _)).left_comm]
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact d.Y_zero_mul_dualRotation rfl
  | succ i ih =>
    have hT := d.T_mul_dualRotation (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) rfl
    have hT' : (d.T ⟨i, by omega⟩)⁻¹ * d.dualRotation = d.dualRotation * (d.T ⟨i + 1, hi⟩)⁻¹ :=
      (SemiconjBy.inv_right (show SemiconjBy d.dualRotation _ _ from hT.symm)).eq.symm
    have ih := ih (by omega)
    have h1 : (⟨i + 1, hi⟩ : Fin n).castSucc = (⟨i, by omega⟩ : Fin n).succ := rfl
    have hs := d.toCyclicBraidData.Y_succ ⟨i, by omega⟩
    rw [d.toCyclicBraidData.Y_succ ⟨i + 1, hi⟩, h1]
    nth_rw 1 [hs]
    rw [toCyclicBraidData_T, mul_assoc, hT', ← mul_assoc, mul_assoc (_)⁻¹, ih,
      (commute_scalar t _).symm.left_comm, ← mul_assoc (d.T _)⁻¹ d.dualRotation, hT']
    simp only [mul_assoc]

/-- The dual rotation returns `Y 0` to `Y n`, with a factor `q⁻¹`. -/
private theorem dualRotation_mul_unitY_zero :
    d.dualRotation * d.unitY 0 = s q⁻¹ * (d.unitY (Fin.last n) * d.dualRotation) := by
  have h := d.upInv_mul_X (Fin.last n)
  rw [Fin.val_last] at h
  have hs : s (t ^ (((0 : Fin (n + 1)).val : ℤ) - n)) = (s (t ^ n))⁻¹ := by
    rw [← map_inv]
    simp
  rw [unitY_def, unitY_def, hs, (commute_scalar (t ^ n) _).inv_left.symm.left_comm,
    dualRotation_mul_Y_zero, inv_mul_eq_iff_eq_mul, X_last_mul_inv_π, Y_last_units]
  have hlast : s (t ^ (((Fin.last n).val : ℤ) - n)) = 1 := by simp
  rw [hlast, one_mul, (commute_scalar (t ^ n) _).left_comm, dualRotation_eq_mul_up]
  congr 1
  calc _ = d.π⁻¹ * (d.X 0 * d.up n) * (d.up n)⁻¹ := by group
    _ = _ := by rw [← h, (commute_scalar (t ^ n) _).symm.left_comm]; simp only [mul_assoc]

private theorem inv_unitY_mul_dualRotation (i : Fin n) :
    (d.unitY i.castSucc)⁻¹ * d.dualRotation = d.dualRotation * (d.unitY i.succ)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, unitY_mul_dualRotation, mul_inv_cancel_right]

private theorem inv_unitY_last_mul_dualRotation :
    (d.unitY (Fin.last n))⁻¹ * d.dualRotation = s q⁻¹ * (d.dualRotation * (d.unitY 0)⁻¹) := by
  rw [inv_mul_eq_iff_eq_mul, (commute_scalar _ (d.unitY _)).symm.left_comm,
    ← mul_assoc _ _ (d.unitY 0)⁻¹, ← mul_assoc (s q⁻¹), ← dualRotation_mul_unitY_zero,
    mul_inv_cancel_right]

/-- The other form of the dual rotation, `t ^ (-n) T (n - 1) ⋯ T 0 X 0`. -/
theorem dualRotation_eq_mul_X_zero :
    d.dualRotation = Units.map (algebraMap k A : k →* A) (t ^ (-(n : ℤ))) *
      ((List.finRange n).map d.T).reverse.prod * d.X 0 := by
  have h := d.upInv_mul_X (Fin.last n)
  have hE : ((List.finRange n).map d.T).reverse.prod = (d.upInv n)⁻¹ := by
    rw [upInv, CyclicBraidData.invBraidHom_prodSigmaIco, toCyclicBraidData_T, List.prod_inv_reverse]
    simp [Function.comp_def]
  rw [Fin.val_last] at h
  rw [dualRotation_eq_mul_up, hE, zpow_neg, zpow_natCast, map_inv, mul_inv_eq_iff_eq_mul,
    mul_assoc, mul_assoc, ← h, (commute_scalar (t ^ n) (d.upInv n)⁻¹).symm.left_comm,
    inv_mul_cancel_left, inv_mul_cancel_left]

/-! ### The dual family -/

private theorem commute_unitY (i j : Fin (n + 1)) : Commute (d.unitY i) (d.unitY j) :=
  Commute.units_val_iff.mp (by rw [val_unitY, val_unitY]; exact d.Y_commute i j)

private theorem unitY_cross (i : Fin n) :
    (d.T i)⁻¹ * d.unitY i.castSucc * (d.T i)⁻¹ = s t⁻¹ * d.unitY i.succ :=
  Units.ext (by simpa using d.Y_cross i)

private theorem T_mul_inv_unitY_mul_T (i : Fin n) :
    d.T i * (d.unitY i.castSucc)⁻¹ * d.T i = s t * (d.unitY i.succ)⁻¹ := by
  have h' := congrArg (·⁻¹) (d.unitY_cross i)
  simpa only [mul_inv_rev, inv_inv, map_inv, mul_assoc, (commute_scalar t _).eq] using h'

private theorem val_inv_opEquiv_symm (u : Aˣ) :
    (↑(Units.opEquiv.symm (op u))⁻¹ : Aᵐᵒᵖ) = op ↑u⁻¹ := by
  rw [← map_inv, ← op_inv, Units.coe_opEquiv_symm, unop_op]

/-- The dual family in the opposite algebra: the coordinates become `(Y i)⁻¹`, the finite Hecke
generators are unchanged and the rotation becomes `CyclicData.dualRotation`. -/
def dual : CyclicData k Aᵐᵒᵖ q t n where
  X i := Units.opEquiv.symm (op (d.unitY i)⁻¹)
  T i := Units.opEquiv.symm (op (d.T i))
  π := Units.opEquiv.symm (op d.dualRotation)
  commute_X i j := by
    rw [← Commute.units_val_iff]
    simpa using ((d.commute_unitY i j).inv_inv).units_val.op
  quadratic i := by
    apply unop_injective
    simpa [Algebra.commutes] using d.quadratic i
  braid i j hij := by
    apply Units.ext
    apply unop_injective
    simpa [mul_assoc] using congrArg Units.val (d.braid i j hij)
  distant i j hij := by
    rw [← Commute.units_val_iff]
    simpa using (d.distant i j hij).units_val.op
  cross i := by
    apply unop_injective
    simpa [val_inv_opEquiv_symm, mul_assoc, Algebra.commutes] using
      congrArg Units.val (d.T_mul_inv_unitY_mul_T i)
  cross_distant i j hi hj := by
    rw [← Commute.units_val_iff]
    have h : Commute (d.T i) (d.unitY j) :=
      Commute.units_val_iff.mp (by simpa using d.commute_T_Y hi.symm hj.symm)
    simpa using h.inv_right.units_val.op
  cyclic_X i := by
    apply Units.ext
    apply unop_injective
    simpa [val_inv_opEquiv_symm] using congrArg Units.val (d.inv_unitY_mul_dualRotation i)
  wrap_X := by
    apply unop_injective
    simpa [val_inv_opEquiv_symm, mul_assoc, Algebra.commutes] using
      congrArg Units.val d.inv_unitY_last_mul_dualRotation
  cyclic_T i j hij := by
    apply Units.ext
    apply unop_injective
    simpa using congrArg Units.val (d.T_mul_dualRotation hij)
  wrap_T i j hi hj := by
    apply Units.ext
    apply unop_injective
    simpa using congrArg Units.val (d.T_mul_dualRotation_sq hi hj)

/-- The dual coordinates are the inverse `Y`-elements. -/
@[simp]
theorem dual_X (i : Fin (n + 1)) : d.dual.X i = Units.opEquiv.symm (op (d.unitY i)⁻¹) := (rfl)

/-- The dual family has the same finite Hecke generators. -/
@[simp]
theorem dual_T (i : Fin n) : d.dual.T i = Units.opEquiv.symm (op (d.T i)) := (rfl)

/-- The rotation of the dual family. -/
@[simp]
theorem dual_π : d.dual.π = Units.opEquiv.symm (op d.dualRotation) := (rfl)

/-- The `Y`-elements of the dual family are the inverse coordinates. -/
@[simp]
theorem dual_unitY (i : Fin (n + 1)) :
    d.dual.unitY i = Units.opEquiv.symm (op (d.X i)⁻¹) := by
  have hs (r : kˣ) : Units.map (algebraMap k Aᵐᵒᵖ : k →* Aᵐᵒᵖ) r =
      Units.opEquiv.symm (op (s r)) := Units.ext (by simp)
  induction i using Fin.induction with
  | zero =>
    have hT : ((List.finRange n).map d.dual.T).prod =
        Units.opEquiv.symm (op ((List.finRange n).map d.T).reverse.prod) := by
      rw [op_list_prod, map_list_prod, show d.dual.T = _ from funext d.dual_T]
      simp [Function.comp_def]
    have hY := d.dual.Y_zero
    rw [← val_unitY, hT, dual_π] at hY
    apply Units.ext
    rw [hY, dualRotation_eq_mul_X_zero]
    apply unop_injective
    have h : (s (t ^ (-(n : ℤ))) * ((List.finRange n).map d.T).reverse.prod * d.X 0)⁻¹ *
        (((List.finRange n).map d.T).reverse.prod * s (t ^ (-(n : ℤ)))) = (d.X 0)⁻¹ := by
      rw [← (commute_scalar _ _).eq]
      group
    simpa only [val_inv_opEquiv_symm, unop_mul, unop_op, Units.coe_opEquiv_symm, algebraMap_apply,
      Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass] using congrArg Units.val h
  | succ i ih =>
    have h := d.dual.unitY_cross i
    rw [ih, hs, dual_T, ← map_inv, ← op_inv, ← map_mul, ← map_mul, ← op_mul, ← op_mul] at h
    rw [← mul_right_inj (Units.opEquiv.symm (op (s t⁻¹))), ← h, ← map_mul, ← op_mul]
    congr 2
    rw [← mul_inv_rev, ← mul_inv_rev, d.cross_units, mul_inv_rev, map_inv]

/-- The `Y`-elements of the dual family are the inverse coordinates, as elements. -/
@[simp]
theorem dual_Y (i : Fin (n + 1)) : d.dual.Y i = op ↑(d.X i)⁻¹ := by
  rw [← val_unitY, dual_unitY, Units.coe_opEquiv_symm, unop_op]

end CyclicData

/-- An algebra map out of the double affine Hecke algebra is determined by its values on the
finite Hecke generators and on the two elements `X 0` and `Y 0`. -/
theorem hom_ext_X_zero_Y_zero {F G : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A}
    (hX : F ((generators q t n).X 0) = G ((generators q t n).X 0))
    (hY : F ((generators q t n).Y 0) = G ((generators q t n).Y 0))
    (hT : ∀ i, F ((generators q t n).T i) = G ((generators q t n).T i)) : F = G := by
  apply hom_ext _ hT
  · let P := Units.map (algebraMap k (DoubleAffineHeckeAlgebra k q t n) : k →* _) (t ^ (-(n : ℤ))) *
      ((List.finRange n).map (generators q t n).T).prod
    have hP : F ↑P = G ↑P := by
      simp only [P, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul, AlgHom.commutes,
        Units.val_list_prod_map, map_list_prod, List.map_map, Function.comp_def, hT]
    have hY' : (generators q t n).Y 0 = ↑P * ↑(generators q t n).π⁻¹ := by
      rw [CyclicData.Y_zero]
      simp [P]
    rw [hY', map_mul, map_mul, hP] at hY
    have hinv := (P.isUnit.map G).mul_left_cancel hY
    have := Units.map_val_zpow (g := F) (v := Units.map (G : _ →* A) (generators q t n).π⁻¹)
      (by simpa using hinv) (-1)
    simpa using this
  · intro i
    induction i using Fin.induction with
    | zero => exact hX
    | succ i ih =>
      apply (t.isUnit.map (algebraMap k A)).mul_left_cancel
      have h (E : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A) :=
        congrArg E ((generators q t n).cross i)
      simp only [map_mul, AlgHom.commutes] at h
      rw [← h, ← h, hT, ih]

/-! ### Duality on the algebra -/

variable (q t n)

local notation "H" => DoubleAffineHeckeAlgebra k q t n
local notation "D" => generators q t n

private def dualityHom : H →ₐ[k] Hᵐᵒᵖ := lift (D).dual

private theorem dualityHom_unitY (i : Fin (n + 1)) (m : ℤ) :
    dualityHom q t n ↑((D).unitY i ^ m) = op ↑((D).X i ^ (-m)) := by
  have h : dualityHom q t n ↑((D).unitY i) = ↑(Units.opEquiv.symm (op ((D).X i)⁻¹)) := by
    rw [CyclicData.val_unitY, dualityHom, lift_Y, CyclicData.dual_Y, Units.coe_opEquiv_symm,
      unop_op]
  rw [Units.map_val_zpow h, ← map_zpow, ← op_zpow, Units.coe_opEquiv_symm, unop_op, inv_zpow']

private theorem dualityHom_X (i : Fin (n + 1)) (m : ℤ) :
    dualityHom q t n ↑((D).X i ^ m) = op ↑((D).unitY i ^ (-m)) := by
  rw [dualityHom, lift_zpow_X, CyclicData.dual_X, ← map_zpow, ← op_zpow, Units.coe_opEquiv_symm,
    unop_op, inv_zpow']

private theorem dualityHom_T (i : Fin n) (m : ℤ) :
    dualityHom q t n ↑((D).T i ^ m) = op ↑((D).T i ^ m) := by
  rw [dualityHom, lift_zpow_T, CyclicData.dual_T, ← map_zpow, ← op_zpow, Units.coe_opEquiv_symm,
    unop_op]

private theorem opComm_dualityHom_apply (x : Hᵐᵒᵖ) :
    AlgHom.opComm (dualityHom q t n) x = unop (dualityHom q t n (unop x)) := (rfl)

private theorem opComm_dualityHom_comp :
    (AlgHom.opComm (dualityHom q t n)).comp (dualityHom q t n) = AlgHom.id k H := by
  apply hom_ext_X_zero_Y_zero
  · have h := dualityHom_X q t n 0 1
    have h' := dualityHom_unitY q t n 0 (-1)
    rw [zpow_one] at h
    rw [AlgHom.comp_apply, opComm_dualityHom_apply, h, unop_op, h', unop_op, neg_neg, zpow_one,
      AlgHom.id_apply]
  · have h := dualityHom_unitY q t n 0 1
    have h' := dualityHom_X q t n 0 (-1)
    rw [zpow_one, CyclicData.val_unitY] at h
    rw [AlgHom.comp_apply, opComm_dualityHom_apply, h, unop_op, h', unop_op, neg_neg, zpow_one,
      CyclicData.val_unitY, AlgHom.id_apply]
  · intro i
    have h := dualityHom_T q t n i 1
    rw [zpow_one] at h
    rw [AlgHom.comp_apply, opComm_dualityHom_apply, h, unop_op, h, unop_op, AlgHom.id_apply]

/-- The duality of the double affine Hecke algebra of `GL (n + 1)`, as an algebra isomorphism with
the opposite algebra. It fixes the finite Hecke generators and exchanges `X i` with `(Y i)⁻¹`. -/
def dualityEquiv : H ≃ₐ[k] Hᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (dualityHom q t n) (AlgHom.opComm (dualityHom q t n))
    (AlgHom.ext fun x ↦ unop_injective
      (DFunLike.congr_fun (opComm_dualityHom_comp q t n) (unop x)))
    (opComm_dualityHom_comp q t n)

private theorem dualityEquiv_apply (x : H) : dualityEquiv q t n x = dualityHom q t n x := by
  rw [← AlgEquiv.toAlgHom_apply, dualityEquiv, AlgEquiv.toAlgHom_ofAlgHom]

/-- The duality anti-involution of the double affine Hecke algebra: the `k`-linear map reversing
products, fixing each `T i` and exchanging `X i` with `(Y i)⁻¹`. -/
def duality : H →ₗ[k] H :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (dualityEquiv q t n).toLinearMap

/-- Reading `dualityEquiv` in the algebra itself gives `duality`. -/
@[simp]
theorem unop_dualityEquiv (x : H) : unop (dualityEquiv q t n x) = duality q t n x := (rfl)

/-- `duality` read in the opposite algebra is `dualityEquiv`. -/
@[simp]
theorem op_duality (x : H) : op (duality q t n x) = dualityEquiv q t n x := (rfl)

/-- Duality reverses products. -/
@[simp]
theorem duality_mul (x y : H) :
    duality q t n (x * y) = duality q t n y * duality q t n x :=
  op_injective (map_mul (dualityEquiv q t n) x y)

/-- Duality fixes the unit. -/
@[simp]
theorem duality_one : duality q t n 1 = 1 := op_injective (map_one (dualityEquiv q t n))

/-- Duality fixes the scalars, and in particular both parameters. -/
@[simp]
theorem duality_algebraMap (r : k) : duality q t n (algebraMap k H r) = algebraMap k H r :=
  op_injective ((dualityEquiv q t n).commutes r)

/-- Duality is an involution. -/
@[simp]
theorem duality_duality (x : H) : duality q t n (duality q t n x) = x := by
  rw [← unop_dualityEquiv, ← unop_dualityEquiv, dualityEquiv_apply, dualityEquiv_apply]
  exact DFunLike.congr_fun (opComm_dualityHom_comp q t n) x

/-- Duality is an involution, as a function. -/
theorem duality_involutive : Function.Involutive (duality (k := k) q t n) := duality_duality q t n

/-- The inverse of `dualityEquiv` is `duality` read in the opposite algebra. -/
@[simp]
theorem dualityEquiv_symm_apply (x : Hᵐᵒᵖ) :
    (dualityEquiv q t n).symm x = duality q t n (unop x) := by
  rw [AlgEquiv.symm_apply_eq, ← op_duality, duality_duality, op_unop]

/-- If duality sends a unit `u` to a unit `v`, then it sends `u ^ m` to `v ^ m`. -/
theorem duality_val_zpow {u v : (H)ˣ} (h : duality q t n u = v) (m : ℤ) :
    duality q t n ↑(u ^ m) = ↑(v ^ m) := by
  have h' : dualityEquiv q t n u = ↑(Units.opEquiv.symm (op v)) := by
    rw [← op_duality, h, Units.coe_opEquiv_symm, unop_op]
  rw [← unop_dualityEquiv, Units.map_val_zpow h', ← map_zpow, ← op_zpow, Units.coe_opEquiv_symm,
    unop_op, unop_op]

/-- Duality sends powers of a coordinate to the opposite powers of the `Y`-element. -/
@[simp]
theorem duality_zpow_X (i : Fin (n + 1)) (m : ℤ) :
    duality q t n ↑((D).X i ^ m) = ↑((D).unitY i ^ (-m)) := by
  rw [← unop_dualityEquiv, dualityEquiv_apply, dualityHom_X, unop_op]

/-- Duality sends powers of a `Y`-element to the opposite powers of the coordinate. -/
@[simp]
theorem duality_zpow_unitY (i : Fin (n + 1)) (m : ℤ) :
    duality q t n ↑((D).unitY i ^ m) = ↑((D).X i ^ (-m)) := by
  rw [← unop_dualityEquiv, dualityEquiv_apply, dualityHom_unitY, unop_op]

/-- Duality fixes powers of the finite Hecke generators. -/
@[simp]
theorem duality_zpow_T (i : Fin n) (m : ℤ) :
    duality q t n ↑((D).T i ^ m) = ↑((D).T i ^ m) := by
  rw [← unop_dualityEquiv, dualityEquiv_apply, dualityHom_T, unop_op]

/-- Duality sends a coordinate to the inverse `Y`-element. -/
@[simp]
theorem duality_X (i : Fin (n + 1)) : duality q t n ((D).X i) = ↑((D).unitY i)⁻¹ := by
  simpa using duality_zpow_X q t n i 1

/-- Duality sends an inverse coordinate to the `Y`-element. -/
@[simp]
theorem duality_inv_X (i : Fin (n + 1)) : duality q t n ↑((D).X i)⁻¹ = (D).Y i := by
  simpa using duality_zpow_X q t n i (-1)

/-- Duality sends a `Y`-element to the inverse coordinate. -/
@[simp]
theorem duality_Y (i : Fin (n + 1)) : duality q t n ((D).Y i) = ↑((D).X i)⁻¹ := by
  simpa using duality_zpow_unitY q t n i 1

/-- Duality sends an inverse `Y`-element to the coordinate. -/
@[simp]
theorem duality_inv_unitY (i : Fin (n + 1)) :
    duality q t n ↑((D).unitY i)⁻¹ = (D).X i := by
  simpa using duality_zpow_unitY q t n i (-1)

/-- Duality fixes the finite Hecke generators. -/
@[simp]
theorem duality_T (i : Fin n) : duality q t n ((D).T i) = (D).T i := by
  simpa using duality_zpow_T q t n i 1

/-- Duality fixes the inverse finite Hecke generators. -/
@[simp]
theorem duality_inv_T (i : Fin n) : duality q t n ↑((D).T i)⁻¹ = ↑((D).T i)⁻¹ := by
  simpa using duality_zpow_T q t n i (-1)

/-- Duality sends the rotation to `X n (T 0 ⋯ T (n - 1))⁻¹`. -/
@[simp]
theorem duality_π : duality q t n (D).π = (D).dualRotation := by
  rw [← unop_dualityEquiv, dualityEquiv_apply, dualityHom, lift_π, CyclicData.dual_π,
    Units.coe_opEquiv_symm, unop_op, unop_op]

/-- Duality sends `X n (T 0 ⋯ T (n - 1))⁻¹` to the rotation. -/
@[simp]
theorem duality_dualRotation : duality q t n (D).dualRotation = (D).π := by
  rw [← duality_π, duality_duality]

end TauCeti.DoubleAffineHeckeAlgebra
