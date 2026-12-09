/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Indicators of residue fibres of matrices and their covariance

Let `ι : R →+* L` include an integral ring in an ambient ring and `red : R →+* S` be a reduction.
The pair `(b, a) ∈ GL m R × GL n R` acts on functions of `X : Matrix m n L` by pulling back along
`X ↦ b⁻¹ X a` and multiplying by `ψ (det b' / det a')`, where `b'` and `a'` denote the reductions
of `b` and `a` by `red` throughout. It moves the indicator of the image under `ι` of the fibre of
`red` over `P` to the indicator at `b' P a'⁻¹`, times that character value.

This is the split residue-matrix calculation behind the equivariance of the lower chain of theta
lifts, `New.Data.thetaKernelY_omega_pointDatumY_eq_smul` in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), and adapted from
TauCetiProject/TauCeti#50938 by sqrt-of-2.

## Main declarations

* `Matrix.residueMatrixAction ι`: the action `(b, a) • X = b X a⁻¹` through `ι`.
* `Matrix.detRatio red`: the character `(b, a) ↦ det b' / det a'` with values in `Sˣ`.
* `Matrix.residueMatrixRep ι red ψ`: the twisted action, from `Representation.funLeft`.
* `Matrix.residuePointDatum ι red P`: the indicator of the image of the fibre over `P`.
* `Matrix.residueMatrixRep_residuePointDatum`: the transport law `P ↦ b' P a'⁻¹`.
* `Matrix.residueMatrixRep_residuePointDatum_fromRows_one_zero`: the coordinate inclusion.
-/

public noncomputable section

namespace Matrix

variable {R S L k m n : Type*}

section Indicator

variable [Semiring R] [Semiring S] [Semiring L] [Zero k] [One k]

/-- The indicator of the image under `ι` of the fibre of `red` over `P`, extended by zero: it is
one at `X` if some `Y` maps to `X` under `ι` and to `P` under `red`, and zero otherwise. -/
def residuePointDatum (ι : R →+* L) (red : R →+* S) (P : Matrix m n S) (X : Matrix m n L) : k :=
  ((fun Y : Matrix m n R ↦ Y.map ι) '' {Y | Y.map red = P}).indicator (fun _ ↦ 1) X

open Classical in
/-- The value of the point datum, as an `if`. -/
theorem residuePointDatum_apply (ι : R →+* L) (red : R →+* S) (P : Matrix m n S)
    (X : Matrix m n L) :
    residuePointDatum (k := k) ι red P X =
      if ∃ Y : Matrix m n R, Y.map ι = X ∧ Y.map red = P then 1 else 0 := by
  simp only [residuePointDatum, Set.indicator, Set.mem_image, Set.mem_ofPred_eq, and_comm]

/-- The value of the point datum at an integral matrix, for an injective `ι`. -/
@[simp]
theorem residuePointDatum_apply_map (ι : R →+* L) (hι : Function.Injective ι) (red : R →+* S)
    (P : Matrix m n S) (Y : Matrix m n R) [Decidable (Y.map red = P)] :
    residuePointDatum (k := k) ι red P (Y.map ι) = if Y.map red = P then 1 else 0 := by
  rw [residuePointDatum, Set.indicator_image (Matrix.map_injective hι), Set.indicator_apply]
  simp

/-- The point datum vanishes outside the image of `ι`. -/
theorem residuePointDatum_eq_zero_of_notMem_range (ι : R →+* L) (red : R →+* S)
    (P : Matrix m n S) {X : Matrix m n L}
    (hX : X ∉ Set.range fun Y : Matrix m n R ↦ Y.map ι) :
    residuePointDatum (k := k) ι red P X = 0 :=
  Set.indicator_of_notMem (fun h ↦ hX (Set.image_subset_range _ _ h)) _

end Indicator

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Semiring R] [Semiring L]

/-- The action of `GL m R × GL n R` on `m × n` matrices over `L` through `ι`:
`(b, a) • X = b X a⁻¹`. -/
abbrev residueMatrixAction (ι : R →+* L) : MulAction (GL m R × GL n R) (Matrix m n L) where
  smul g X := (g.1 : Matrix m m R).map ι * X * (↑g.2⁻¹ : Matrix n n R).map ι
  one_smul X := by
    -- unfold the scalar action just defined
    change ((1 : GL m R) : Matrix m m R).map ι * X * (↑(1 : GL n R)⁻¹ : Matrix n n R).map ι = X
    simp
  mul_smul g h X := by
    -- unfold the scalar action just defined
    change ((g * h).1 : Matrix m m R).map ι * X * (↑(g * h).2⁻¹ : Matrix n n R).map ι =
      (g.1 : Matrix m m R).map ι * ((h.1 : Matrix m m R).map ι * X *
        (↑h.2⁻¹ : Matrix n n R).map ι) * (↑g.2⁻¹ : Matrix n n R).map ι
    simp [Matrix.map_mul, Matrix.mul_assoc]

variable [CommRing S]

/-- The determinant ratio `det b' / det a'` of a pair, after reduction by `red`. -/
def detRatio (red : R →+* S) : GL m R × GL n R →* Sˣ :=
  (Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom)).comp (MonoidHom.fst _ _) /
    (Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom)).comp (MonoidHom.snd _ _)

/-- The determinant ratio times `det a'` is `det b'`. -/
theorem val_detRatio_mul_det (red : R →+* S) (b : GL m R) (a : GL n R) :
    (detRatio red (b, a) : S) * ((a : Matrix n n R).map red).det =
      ((b : Matrix m m R).map red).det := by
  have h : detRatio red (b, a) * Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom) a =
      Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom) b := by
    simp [detRatio]
  simpa using congrArg Units.val h

variable [CommSemiring k]

/-- The determinant-twisted action of `GL m R × GL n R` on functions of an `m × n` matrix over
`L`: `((b, a) • f) X = ψ (det b' / det a') * f (b⁻¹ X a)`. -/
def residueMatrixRep (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k) :
    Representation k (GL m R × GL n R) (Matrix m n L → k) :=
  letI := residueMatrixAction (m := m) (n := n) ι
  (Representation.ofLinearCharacter (ψ.comp (detRatio red)).toHomUnits).funLeft (Matrix m n L)

/-- Evaluation of the twisted action on a function. -/
@[simp]
theorem residueMatrixRep_apply (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k)
    (b : GL m R) (a : GL n R) (f : Matrix m n L → k) (X : Matrix m n L) :
    residueMatrixRep ι red ψ (b, a) f X =
      ψ (detRatio red (b, a)) * f ((↑b⁻¹ : Matrix m m R).map ι * X * (a : Matrix n n R).map ι) := by
  simp only [residueMatrixRep, Representation.funLeft_apply,
    Representation.ofLinearCharacter_apply, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply]
  -- `(b, a)⁻¹ • X` unfolds to `b⁻¹ X a⁻¹⁻¹` for the action `residueMatrixAction ι`
  change _ * f ((↑b⁻¹ : Matrix m m R).map ι * X * (↑a⁻¹⁻¹ : Matrix n n R).map ι) = _
  rw [inv_inv]

/-- The image of a matrix unit and of its inverse under a ring homomorphism are the image unit
and its inverse. -/
private theorem map_coe_units {p T : Type*} [Fintype p] [DecidableEq p] [Semiring T]
    (f : R →+* T) (g : GL p R) :
    (g : Matrix p p R).map f = ↑(Units.map f.mapMatrix.toMonoidHom g) ∧
      (↑g⁻¹ : Matrix p p R).map f = ↑(Units.map f.mapMatrix.toMonoidHom g)⁻¹ := by
  simp [← map_inv]

/-- The twisted action moves the point datum at `P` to the datum at `b' P a'⁻¹`, times the
character of the determinant ratio. -/
@[simp]
theorem residueMatrixRep_residuePointDatum (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k)
    (b : GL m R) (a : GL n R) (P : Matrix m n S) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red P) =
      ψ (detRatio red (b, a)) • residuePointDatum ι red
        ((b : Matrix m m R).map red * P * (↑a⁻¹ : Matrix n n R).map red) := by
  classical
  funext X
  simp only [residueMatrixRep_apply, Pi.smul_apply, smul_eq_mul, residuePointDatum_apply]
  refine congrArg _ (if_congr ⟨fun ⟨Y, hY, hP⟩ ↦ ⟨(b : Matrix m m R) * Y * (↑a⁻¹ : Matrix n n R),
    ?_, ?_⟩, fun ⟨Y, hY, hP⟩ ↦ ⟨(↑b⁻¹ : Matrix m m R) * Y * (a : Matrix n n R), ?_, ?_⟩⟩ rfl rfl)
  · simp only [Matrix.map_mul, hY, (map_coe_units ι b).1, (map_coe_units ι b).2,
      (map_coe_units ι a).1, (map_coe_units ι a).2]
    exact GeneralLinearGroup.coe_mul_coe_inv_mul_mul_coe_mul_coe_inv _ _ X
  · simp only [Matrix.map_mul, hP]
  · simp only [Matrix.map_mul, hY]
  · simp only [Matrix.map_mul, hP, (map_coe_units red b).1,
      (map_coe_units red b).2, (map_coe_units red a).1, (map_coe_units red a).2]
    simpa only [inv_inv] using GeneralLinearGroup.coe_mul_coe_inv_mul_mul_coe_mul_coe_inv
      (Units.map red.mapMatrix.toMonoidHom b)⁻¹ (Units.map red.mapMatrix.toMonoidHom a)⁻¹ P

/-- If `b' P = P a'`, the point datum at `P` is an eigenvector of `(b, a)`. -/
theorem residueMatrixRep_residuePointDatum_of_mul_eq (ι : R →+* L) (red : R →+* S)
    (ψ : Sˣ →* k) (b : GL m R) (a : GL n R) (P : Matrix m n S)
    (h : (b : Matrix m m R).map red * P = P * (a : Matrix n n R).map red) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red P) =
      ψ (detRatio red (b, a)) • residuePointDatum ι red P := by
  rw [residueMatrixRep_residuePointDatum, h, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- The point datum at the coordinate inclusion `fromRows 1 0` is an eigenvector of `(b, a)` when
`b'` is block upper triangular with first diagonal block `a'`. -/
theorem residueMatrixRep_residuePointDatum_fromRows_one_zero {p : Type*} [Fintype p]
    [DecidableEq p] (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k) (b : GL (n ⊕ p) R) (a : GL n R)
    (h₁₁ : ((b : Matrix (n ⊕ p) (n ⊕ p) R).map red).toBlocks₁₁ = (a : Matrix n n R).map red)
    (h₂₁ : ((b : Matrix (n ⊕ p) (n ⊕ p) R).map red).toBlocks₂₁ = 0) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red (fromRows (1 : Matrix n n S) 0)) =
      ψ (detRatio red (b, a)) • residuePointDatum ι red (fromRows (1 : Matrix n n S) 0) := by
  apply residueMatrixRep_residuePointDatum_of_mul_eq
  conv_lhs => rw [← fromBlocks_toBlocks ((b : Matrix (n ⊕ p) (n ⊕ p) R).map red)]
  simp only [fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, h₁₁, h₂₁, Matrix.one_mul]

end Matrix
