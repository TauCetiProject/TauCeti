/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Point data in the split matrix model of a theta lift

At a split level place the rectangular matrix variable transforms by left and inverse right
multiplication. The action on functions pulls back by the inverse transformation and multiplies
by the target determinant character divided by the source determinant character. A point datum
is the indicator of a residue class of integral matrices, extended by zero. Under this action
its supporting residue matrix transforms by the original matrix action.

For the coordinate inclusion, a pair intertwining the inclusion therefore acts on the point datum
by its determinant ratio alone. This is the finite-level calculation in
`New.Data.thetaKernelY_omega_pointDatumY_eq_smul`, in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), and adapted from
TauCetiProject/TauCeti#50938 by sqrt-of-2.
-/

public noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.ThetaLift

variable {R S L k m n : Type*}

section Representation

variable [CommRing R] [CommRing S] [CommRing L] [CommSemiring k]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The determinant-twisted action of `GL m R × GL n R` on functions of an `m × n` matrix over
`L`. The character `ψ` is applied to determinants after reduction by `red`, and integral
matrices act on the matrix variable through `ι`. -/
def residueMatrixRep (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k) :
    Representation k (GL m R × GL n R) (Matrix m n L → k) where
  toFun g :=
    ψ ((map red g.1).det * (map red g.2).det⁻¹) • LinearMap.funLeft k k
      (fun X ↦ (map ι g.1⁻¹ : Matrix m m L) * X * (map ι g.2 : Matrix n n L))
  map_one' := by
    refine LinearMap.ext fun f ↦ funext fun X ↦ ?_
    simp [LinearMap.funLeft]
  map_mul' g h := by
    refine LinearMap.ext fun f ↦ funext fun X ↦ ?_
    simp only [Prod.fst_mul, map_mul, Prod.snd_mul, _root_.mul_inv_rev, LinearMap.funLeft,
      map_inv, Units.val_mul, coe_units_inv, val_map_apply, Matrix.mul_assoc,
      LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Function.comp_apply,
      smul_eq_mul, mul_apply_eq_comp]
    ring

/-- Evaluation of the split matrix action on a datum. -/
@[simp]
theorem residueMatrixRep_apply (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k)
    (b : GL m R) (a : GL n R) (f : Matrix m n L → k) (X : Matrix m n L) :
    residueMatrixRep ι red ψ (b, a) f X =
      ψ ((map red b).det * (map red a).det⁻¹) *
        f ((map ι b⁻¹ : Matrix m m L) * X * (map ι a : Matrix n n L)) := by
  simp [residueMatrixRep, LinearMap.funLeft]

end Representation

section Indicator

variable [Semiring R] [Semiring S] [Semiring L] [Zero k] [One k]

/-- The indicator of the integral rectangular matrices whose reduction is `P`, extended by zero
on nonintegral matrices. -/
def residuePointDatum (ι : R →+* L) (red : R →+* S) (P : Matrix m n S) (X : Matrix m n L) : k :=
  ((fun Y : Matrix m n R ↦ Y.map ι) '' {Y | Y.map red = P}).indicator (fun _ ↦ 1) X

open Classical in
/-- The point datum evaluates to one on the image of the specified residue fibre and to zero
elsewhere. -/
theorem residuePointDatum_apply (ι : R →+* L) (red : R →+* S) (P : Matrix m n S)
    (X : Matrix m n L) :
    residuePointDatum (k := k) ι red P X =
      if ∃ Y : Matrix m n R, Y.map ι = X ∧ Y.map red = P then 1 else 0 := by
  simp only [residuePointDatum, Set.indicator, Set.mem_image, Set.mem_ofPred_eq, and_comm]

/-- The value of the point datum on an integral matrix. -/
@[simp]
theorem residuePointDatum_apply_map (ι : R →+* L) (hι : Function.Injective ι) (red : R →+* S)
    (P : Matrix m n S) (Y : Matrix m n R) [Decidable (Y.map red = P)] :
    residuePointDatum (k := k) ι red P (Y.map ι) = if Y.map red = P then 1 else 0 := by
  classical
  rw [residuePointDatum_apply]
  refine if_congr ⟨fun ⟨Z, hZY, hZ⟩ ↦ ?_, fun hY ↦ ⟨Y, rfl, hY⟩⟩ rfl rfl
  exact Matrix.map_injective hι hZY ▸ hZ

/-- A nonintegral matrix is outside the support of every residue point datum. -/
theorem residuePointDatum_eq_zero_of_notMem_range (ι : R →+* L) (red : R →+* S)
    (P : Matrix m n S) {X : Matrix m n L}
    (hX : X ∉ Set.range fun Y : Matrix m n R ↦ Y.map ι) :
    residuePointDatum (k := k) ι red P X = 0 := by
  classical
  have h : ¬ ∃ Y : Matrix m n R, Y.map ι = X ∧ Y.map red = P :=
    fun ⟨Y, hY, _⟩ ↦ hX ⟨Y, hY⟩
  simp [residuePointDatum_apply, h]

end Indicator

variable [CommRing R] [CommRing S] [CommRing L] [CommSemiring k]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Conjugating by a pair of invertible matrices and then by their inverses is the identity. -/
private theorem coe_mul_coe_inv_mul_mul_coe_mul_coe_inv {A : Type*} [CommRing A] (u : GL m A)
    (v : GL n A) (X : Matrix m n A) :
    (u : Matrix m m A) * ((↑u⁻¹ : Matrix m m A) * X * (v : Matrix n n A)) *
      (↑v⁻¹ : Matrix n n A) = X := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix m m A), Units.mul_inv,
    Matrix.one_mul, Matrix.mul_one]

/-- The determinant-twisted action translates the supporting residue point by `P ↦ bPa⁻¹`, as
functions on all of `Matrix m n L`. -/
@[simp]
theorem residueMatrixRep_residuePointDatum (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k)
    (b : GL m R) (a : GL n R) (P : Matrix m n S) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red P) =
      ψ ((map red b).det * (map red a).det⁻¹) •
        residuePointDatum ι red
          ((map red b : Matrix m m S) * P * (↑(map red a)⁻¹ : Matrix n n S)) := by
  classical
  funext X
  simp only [residueMatrixRep_apply, Pi.smul_apply, smul_eq_mul, residuePointDatum_apply]
  congr 1
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨Y, hY, hP⟩
    refine ⟨(b : Matrix m m R) * Y * (↑a⁻¹ : Matrix n n R), ?_, ?_⟩
    · rw [Matrix.map_mul, Matrix.map_mul, hY, ← val_map_apply, ← val_map_apply,
        GeneralLinearGroup.map_inv, GeneralLinearGroup.map_inv]
      exact coe_mul_coe_inv_mul_mul_coe_mul_coe_inv _ _ X
    · rw [Matrix.map_mul, Matrix.map_mul, hP, ← GeneralLinearGroup.map_inv, val_map_apply,
        val_map_apply]
  · rintro ⟨Y, hY, hP⟩
    refine ⟨(↑b⁻¹ : Matrix m m R) * Y * (a : Matrix n n R), ?_, ?_⟩
    · rw [Matrix.map_mul, Matrix.map_mul, hY, val_map_apply, val_map_apply]
    · rw [Matrix.map_mul, Matrix.map_mul, hP, ← val_map_apply, ← val_map_apply,
        GeneralLinearGroup.map_inv]
      simpa only [inv_inv] using coe_mul_coe_inv_mul_mul_coe_mul_coe_inv (map red b)⁻¹
        (map red a)⁻¹ P

/-- If the two reductions intertwine the supporting matrix, the residue point datum transforms
by the determinant ratio. In particular identity reductions, the principal-level condition,
fix the datum. -/
theorem residueMatrixRep_residuePointDatum_of_mul_eq (ι : R →+* L) (red : R →+* S)
    (ψ : Sˣ →* k) (b : GL m R) (a : GL n R) (P : Matrix m n S)
    (h : (map red b : Matrix m m S) * P = P * (map red a : Matrix n n S)) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red P) =
      ψ ((map red b).det * (map red a).det⁻¹) • residuePointDatum ι red P := by
  rw [residueMatrixRep_residuePointDatum, h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The point datum at the coordinate inclusion transforms by the determinant ratio for a
block upper triangular target reduction whose first diagonal block is the source reduction. -/
theorem residueMatrixRep_residuePointDatum_fromRows_one_zero {p : Type*} [Fintype p] [DecidableEq p]
    (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k) (b : GL (n ⊕ p) R) (a : GL n R)
    (h₁₁ : (map red b : Matrix (n ⊕ p) (n ⊕ p) S).toBlocks₁₁ = (map red a : Matrix n n S))
    (h₂₁ : (map red b : Matrix (n ⊕ p) (n ⊕ p) S).toBlocks₂₁ = 0) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red (fromRows (1 : Matrix n n S) 0)) =
      ψ ((map red b).det * (map red a).det⁻¹) •
        residuePointDatum ι red (fromRows (1 : Matrix n n S) 0) := by
  apply residueMatrixRep_residuePointDatum_of_mul_eq
  conv_lhs => rw [← fromBlocks_toBlocks (map red b : Matrix (n ⊕ p) (n ⊕ p) S)]
  simp only [fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, h₁₁, h₂₁, Matrix.one_mul]

end TauCeti.ThetaLift
