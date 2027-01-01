/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.YElements
public import TauCeti.Algebra.Group.Units.Opposite
import TauCeti.Algebra.Algebra.Units.Hom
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

* `TauCeti.DoubleAffineHeckeAlgebra.duality_X`, `TauCeti.DoubleAffineHeckeAlgebra.duality_Y`,
  `TauCeti.DoubleAffineHeckeAlgebra.duality_T`: the characterizing values.
* `TauCeti.DoubleAffineHeckeAlgebra.duality_duality`: duality is an involution.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.T_mul_dualRotation`,
  `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.unitY_mul_dualRotation`,
  `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.dualRotation_mul_unitY_zero`: the cyclic relations
  of the dual rotation.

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

/-- The cross relation solved for the next coordinate. -/
private theorem X_succ_units (i : Fin n) :
    d.X i.succ = s t⁻¹ * (d.T i * d.X i.castSucc * d.T i) := by
  rw [cross_units, map_inv, inv_mul_cancel_left]

/-- The wrap relation solved for the last coordinate. -/
private theorem X_last_units : d.X (Fin.last n) = d.π⁻¹ * (s q⁻¹ * d.X 0 * d.π) :=
  eq_inv_mul_of_mul_eq d.wrap_X_units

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
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, upInv_succ, up_succ, ← mul_assoc (d.X 0), ← ih, X_succ_units]
    ext
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc, pow_succ]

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
  rw [X_last_units]
  ext
  simp [Algebra.algebraMap_eq_smul_one, mul_assoc]

/-- The dual rotation lowers the index of the finite Hecke generators:
`T i * dualRotation = dualRotation * T (i + 1)`. -/
theorem T_mul_dualRotation {i j : Fin n} (h : i.val + 1 = j.val) :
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

/-- The square of the dual rotation carries `T 0` to `T (n - 1)`:
`T (n - 1) * dualRotation ^ 2 = dualRotation ^ 2 * T 0`. -/
theorem T_mul_dualRotation_sq {i j : Fin n} (hi : i.val + 1 = n) (hj : j.val = 0) :
    d.T i * d.dualRotation ^ 2 = d.dualRotation ^ 2 * d.T j := by
  -- Squaring collects `X n (T (n - 1))⁻¹ X n`, which commutes with `T (n - 1)`, and the inverse
  -- of a product of crossings carrying `T (n - 1)` to `T 0`.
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
    _ = s t * (d.up i * d.X i.succ * ((d.T i)⁻¹ * (d.π⁻¹ * d.π⁻¹))) := by
        rw [hTX]
        ext
        simp [Algebra.algebraMap_eq_smul_one, mul_assoc]
    _ = s t * (d.X i.succ * (d.up i * d.π⁻¹) * d.π⁻¹ * (d.T j)⁻¹) := by
        rw [← hcX.eq, hw]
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
theorem unitY_mul_dualRotation (i : Fin n) :
    d.unitY i.castSucc * d.dualRotation = d.dualRotation * d.unitY i.succ := by
  suffices h : d.toCyclicBraidData.Y i.castSucc * d.dualRotation =
      s t * (d.dualRotation * d.toCyclicBraidData.Y i.succ) by
    have ht : t ^ ((i.succ.val : ℤ) - n) = t ^ ((i.castSucc.val : ℤ) - n) * t := by
      rw [← zpow_add_one, Fin.val_succ, Fin.val_castSucc]
      congr 1
      push_cast
      ring
    rw [unitY_def, unitY_def, mul_assoc, h, ht]
    ext
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc, -map_zpow]
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact d.Y_zero_mul_dualRotation rfl
  | succ i ih =>
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, hi⟩
    have hT' : (d.T a)⁻¹ * d.dualRotation = d.dualRotation * (d.T b)⁻¹ :=
      (SemiconjBy.inv_right (d.T_mul_dualRotation (i := a) (j := b) rfl).symm).eq.symm
    have ih : d.toCyclicBraidData.Y a.castSucc * d.dualRotation =
        s t * (d.dualRotation * d.toCyclicBraidData.Y a.succ) := ih (by omega)
    have h1 : b.castSucc = a.succ := rfl
    rw [h1, d.toCyclicBraidData.Y_succ a, d.toCyclicBraidData.Y_succ b, h1, toCyclicBraidData_T]
    calc (d.T a)⁻¹ * d.toCyclicBraidData.Y a.castSucc * (d.T a)⁻¹ * d.dualRotation
        = (d.T a)⁻¹ * (d.toCyclicBraidData.Y a.castSucc * d.dualRotation) * (d.T b)⁻¹ := by
          simp only [mul_assoc, ← hT']
      _ = s t * ((d.T a)⁻¹ * d.dualRotation * (d.toCyclicBraidData.Y a.succ * (d.T b)⁻¹)) := by
          rw [ih]
          ext
          simp [Algebra.algebraMap_eq_smul_one, mul_assoc]
      _ = s t * (d.dualRotation * ((d.T b)⁻¹ * d.toCyclicBraidData.Y a.succ * (d.T b)⁻¹)) := by
          rw [hT']
          group

/-- Solving the iterated cross relation for `X n` expresses the dual rotation through `X 0`. -/
private theorem dualRotation_eq_inv_upInv_mul :
    d.dualRotation = (d.upInv n)⁻¹ * ((s (t ^ n))⁻¹ * d.X 0) := by
  have h := d.upInv_mul_X (Fin.last n)
  rw [Fin.val_last] at h
  rw [eq_inv_mul_iff_mul_eq, dualRotation_eq_mul_up, ← mul_assoc, eq_inv_mul_of_mul_eq h,
    mul_assoc, mul_inv_cancel_right]

/-- The dual rotation returns `Y 0` to `Y n`, with a factor `q⁻¹`. -/
theorem dualRotation_mul_unitY_zero :
    d.dualRotation * d.unitY 0 = s q⁻¹ * (d.unitY (Fin.last n) * d.dualRotation) := by
  calc d.dualRotation * d.unitY 0
      = s (t ^ (((0 : Fin (n + 1)).val : ℤ) - n)) * (d.X (Fin.last n) * d.π⁻¹) := by
        rw [unitY_def, ← dualRotation_mul_Y_zero]
        ext
        simp [Algebra.algebraMap_eq_smul_one, smul_pow]
    _ = _ := by
        rw [X_last_mul_inv_π, unitY_def, Y_last_units, dualRotation_eq_inv_upInv_mul]
        ext
        simp [Algebra.algebraMap_eq_smul_one, smul_pow, smul_smul, mul_assoc, mul_comm]

/-- The dual rotation lowers the index of the inverses of the `Y`-elements. -/
theorem inv_unitY_mul_dualRotation (i : Fin n) :
    (d.unitY i.castSucc)⁻¹ * d.dualRotation = d.dualRotation * (d.unitY i.succ)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, unitY_mul_dualRotation, mul_inv_cancel_right]

/-- The dual rotation returns `(Y n)⁻¹` to `(Y 0)⁻¹`, with a factor `q⁻¹`. -/
theorem inv_unitY_last_mul_dualRotation :
    (d.unitY (Fin.last n))⁻¹ * d.dualRotation = s q⁻¹ * (d.dualRotation * (d.unitY 0)⁻¹) := by
  apply mul_right_cancel (b := d.unitY 0)
  rw [mul_assoc, dualRotation_mul_unitY_zero]
  ext
  simp [Algebra.algebraMap_eq_smul_one, mul_assoc, -val_unitY]

/-- The other form of the dual rotation, `t ^ (-n) T (n - 1) ⋯ T 0 X 0`. -/
theorem dualRotation_eq_mul_X_zero :
    d.dualRotation = Units.map (algebraMap k A : k →* A) (t ^ (-(n : ℤ))) *
      ((List.finRange n).map d.T).reverse.prod * d.X 0 := by
  have hE : ((List.finRange n).map d.T).reverse.prod = (d.upInv n)⁻¹ := by
    rw [upInv, CyclicBraidData.invBraidHom_prodSigmaIco, toCyclicBraidData_T, List.prod_inv_reverse]
    simp [Function.comp_def]
  rw [dualRotation_eq_inv_upInv_mul, hE]
  ext
  simp [Algebra.algebraMap_eq_smul_one, smul_pow, mul_assoc]

/-! ### The dual family -/

private theorem T_mul_inv_unitY_mul_T (i : Fin n) :
    d.T i * (d.unitY i.castSucc)⁻¹ * d.T i = s t * (d.unitY i.succ)⁻¹ := by
  have h' := congrArg (·⁻¹) (d.unitY_cross i)
  simpa only [mul_inv_rev, inv_inv, map_inv, mul_assoc, (commute_scalar t _).eq] using h'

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
    simpa [mul_assoc, Algebra.commutes] using
      congrArg Units.val (d.T_mul_inv_unitY_mul_T i)
  cross_distant i j hi hj := by
    rw [← Commute.units_val_iff]
    simpa using (d.commute_T_unitY hi.symm hj.symm).inv_right.units_val.op
  cyclic_X i := by
    apply Units.ext
    apply unop_injective
    simpa using congrArg Units.val (d.inv_unitY_mul_dualRotation i)
  wrap_X := by
    apply unop_injective
    simpa [mul_assoc, Algebra.commutes] using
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
    simp [Algebra.algebraMap_eq_smul_one, smul_pow, smul_smul, ← mul_pow, mul_assoc]
  | succ i ih =>
    rw [eq_inv_mul_of_mul_eq (d.dual.unitY_cross i).symm, ih, dual_T, X_succ_units]
    ext
    apply unop_injective
    simp [Algebra.algebraMap_eq_smul_one, mul_assoc]

/-- The `Y`-elements of the dual family are the inverse coordinates, as elements. -/
@[simp]
theorem dual_Y (i : Fin (n + 1)) : d.dual.Y i = op ↑(d.X i)⁻¹ := by
  rw [← val_unitY, dual_unitY, Units.coe_opEquiv_symm, unop_op]

end CyclicData

/-! ### Duality on the algebra -/

variable (q t n)

local notation "H" => DoubleAffineHeckeAlgebra k q t n
local notation "D" => generators q t n

private def dualityHom : H →ₐ[k] Hᵐᵒᵖ := lift (D).dual

private theorem dualityHom_unitY (i : Fin (n + 1)) (m : ℤ) :
    dualityHom q t n ↑((D).unitY i ^ m) = op ↑((D).X i ^ (-m)) := by
  rw [dualityHom, lift_zpow_unitY, CyclicData.dual_unitY, Units.val_opEquiv_symm_zpow, unop_op,
    inv_zpow']

private theorem dualityHom_X (i : Fin (n + 1)) (m : ℤ) :
    dualityHom q t n ↑((D).X i ^ m) = op ↑((D).unitY i ^ (-m)) := by
  rw [dualityHom, lift_zpow_X, CyclicData.dual_X, Units.val_opEquiv_symm_zpow, unop_op, inv_zpow']

private theorem dualityHom_T (i : Fin n) (m : ℤ) :
    dualityHom q t n ↑((D).T i ^ m) = op ↑((D).T i ^ m) := by
  rw [dualityHom, lift_zpow_T, CyclicData.dual_T, Units.val_opEquiv_symm_zpow, unop_op]

private theorem opComm_dualityHom_apply (x : Hᵐᵒᵖ) :
    AlgHom.opComm (dualityHom q t n) x = unop (dualityHom q t n (unop x)) := (rfl)

private theorem opComm_dualityHom_comp :
    (AlgHom.opComm (dualityHom q t n)).comp (dualityHom q t n) = AlgHom.id k H := by
  apply hom_ext_X_zero_Y_zero
  · have h := dualityHom_X q t n 0 1
    rw [zpow_one] at h
    simp only [AlgHom.comp_apply, opComm_dualityHom_apply, h, unop_op, dualityHom_unitY, neg_neg,
      zpow_one, AlgHom.id_apply]
  · have h := dualityHom_unitY q t n 0 1
    rw [zpow_one, CyclicData.val_unitY] at h
    simp only [AlgHom.comp_apply, opComm_dualityHom_apply, h, unop_op, dualityHom_X, neg_neg,
      zpow_one, CyclicData.val_unitY, AlgHom.id_apply]
  · intro i
    have h := dualityHom_T q t n i 1
    rw [zpow_one] at h
    simp only [AlgHom.comp_apply, opComm_dualityHom_apply, h, unop_op, AlgHom.id_apply]

/-- `dualityHom` is an involution, read pointwise through the opposite algebra. -/
private theorem unop_dualityHom_unop_dualityHom (x : H) :
    unop (dualityHom q t n (unop (dualityHom q t n x))) = x := by
  rw [← opComm_dualityHom_apply, ← AlgHom.comp_apply, opComm_dualityHom_comp, AlgHom.id_apply]

/-- The duality of the double affine Hecke algebra of `GL (n + 1)`, as an algebra isomorphism with
the opposite algebra. It fixes the finite Hecke generators and exchanges `X i` with `(Y i)⁻¹`. -/
def dualityEquiv : H ≃ₐ[k] Hᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (dualityHom q t n) (AlgHom.opComm (dualityHom q t n))
    (AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, opComm_dualityHom_apply, AlgHom.id_apply]
      exact unop_injective (unop_dualityHom_unop_dualityHom q t n (unop x)))
    (opComm_dualityHom_comp q t n)

private theorem dualityEquiv_eq_dualityHom (x : H) : dualityEquiv q t n x = dualityHom q t n x := by
  rw [← AlgEquiv.toAlgHom_apply, dualityEquiv, AlgEquiv.toAlgHom_ofAlgHom]

/-- The duality anti-involution of the double affine Hecke algebra: the `k`-linear map reversing
products, fixing each `T i` and exchanging `X i` with `(Y i)⁻¹`. -/
def duality : H →ₗ[k] H :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (dualityEquiv q t n).toLinearMap

/-- `dualityEquiv` is `duality` read in the opposite algebra. This is the simp normal form, so the
values of `duality` on generators also evaluate `dualityEquiv`. -/
@[simp]
theorem dualityEquiv_apply (x : H) : dualityEquiv q t n x = op (duality q t n x) := (rfl)

/-- Reading `dualityEquiv` in the algebra itself gives `duality`. -/
theorem unop_dualityEquiv (x : H) : unop (dualityEquiv q t n x) = duality q t n x := (rfl)

/-- Duality reverses products. -/
@[simp]
theorem duality_mul (x y : H) :
    duality q t n (x * y) = duality q t n y * duality q t n x :=
  op_injective (by simp only [op_mul, ← dualityEquiv_apply, map_mul])

/-- Duality fixes the unit. -/
@[simp]
theorem duality_one : duality q t n 1 = 1 :=
  op_injective (by rw [← dualityEquiv_apply, map_one, op_one])

/-- Duality fixes the scalars, and in particular both parameters. -/
@[simp]
theorem duality_algebraMap (r : k) : duality q t n (algebraMap k H r) = algebraMap k H r :=
  op_injective (by rw [← dualityEquiv_apply, AlgEquiv.commutes, MulOpposite.algebraMap_apply])

/-- Duality is an involution. -/
@[simp]
theorem duality_duality (x : H) : duality q t n (duality q t n x) = x := by
  rw [← unop_dualityEquiv, ← unop_dualityEquiv, dualityEquiv_eq_dualityHom,
    dualityEquiv_eq_dualityHom, unop_dualityHom_unop_dualityHom]

/-- Duality is an involution, as a function. -/
theorem duality_involutive : Function.Involutive (duality (k := k) q t n) := duality_duality q t n

/-- The inverse of `dualityEquiv` is `duality` read in the opposite algebra. -/
@[simp]
theorem dualityEquiv_symm_apply (x : Hᵐᵒᵖ) :
    (dualityEquiv q t n).symm x = duality q t n (unop x) := by
  rw [AlgEquiv.symm_apply_eq, dualityEquiv_apply, duality_duality, op_unop]

/-- If duality sends a unit `u` to a unit `v`, then it sends `u ^ m` to `v ^ m`. -/
theorem duality_val_zpow {u v : (H)ˣ} (h : duality q t n u = v) (m : ℤ) :
    duality q t n ↑(u ^ m) = ↑(v ^ m) := by
  have h' : dualityEquiv q t n u = ↑(Units.opEquiv.symm (op v)) := by
    rw [dualityEquiv_apply, h, Units.coe_opEquiv_symm, unop_op]
  rw [← unop_dualityEquiv, Units.map_val_zpow h', Units.val_opEquiv_symm_zpow, unop_op, unop_op]

/-- Duality sends powers of a coordinate to the opposite powers of the `Y`-element. -/
@[simp]
theorem duality_zpow_X (i : Fin (n + 1)) (m : ℤ) :
    duality q t n ↑((D).X i ^ m) = ↑((D).unitY i ^ (-m)) := by
  rw [← unop_dualityEquiv, dualityEquiv_eq_dualityHom, dualityHom_X, unop_op]

/-- Duality sends powers of a `Y`-element to the opposite powers of the coordinate. -/
@[simp]
theorem duality_zpow_unitY (i : Fin (n + 1)) (m : ℤ) :
    duality q t n ↑((D).unitY i ^ m) = ↑((D).X i ^ (-m)) := by
  rw [← unop_dualityEquiv, dualityEquiv_eq_dualityHom, dualityHom_unitY, unop_op]

/-- Duality fixes powers of the finite Hecke generators. -/
@[simp]
theorem duality_zpow_T (i : Fin n) (m : ℤ) :
    duality q t n ↑((D).T i ^ m) = ↑((D).T i ^ m) := by
  rw [← unop_dualityEquiv, dualityEquiv_eq_dualityHom, dualityHom_T, unop_op]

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
  rw [← unop_dualityEquiv, dualityEquiv_eq_dualityHom, dualityHom, lift_π, CyclicData.dual_π,
    Units.coe_opEquiv_symm, unop_op, unop_op]

/-- Duality sends `X n (T 0 ⋯ T (n - 1))⁻¹` to the rotation. -/
@[simp]
theorem duality_dualRotation : duality q t n (D).dualRotation = (D).π := by
  rw [← duality_π, duality_duality]

/-- Duality sends powers of the rotation to powers of `X n (T 0 ⋯ T (n - 1))⁻¹`. -/
@[simp]
theorem duality_zpow_π (m : ℤ) : duality q t n ↑((D).π ^ m) = ↑((D).dualRotation ^ m) :=
  duality_val_zpow q t n (duality_π q t n) m

/-- Duality sends the inverse rotation to the inverse of `X n (T 0 ⋯ T (n - 1))⁻¹`. -/
@[simp]
theorem duality_inv_π : duality q t n ↑(D).π⁻¹ = ↑(D).dualRotation⁻¹ := by
  simpa only [zpow_neg_one] using duality_zpow_π q t n (-1)

/-- Duality sends powers of `X n (T 0 ⋯ T (n - 1))⁻¹` to powers of the rotation. -/
@[simp]
theorem duality_zpow_dualRotation (m : ℤ) :
    duality q t n ↑((D).dualRotation ^ m) = ↑((D).π ^ m) :=
  duality_val_zpow q t n (duality_dualRotation q t n) m

/-- Duality sends the inverse of `X n (T 0 ⋯ T (n - 1))⁻¹` to the inverse rotation. -/
@[simp]
theorem duality_inv_dualRotation : duality q t n ↑(D).dualRotation⁻¹ = ↑(D).π⁻¹ := by
  simpa only [zpow_neg_one] using duality_zpow_dualRotation q t n (-1)

end TauCeti.DoubleAffineHeckeAlgebra
