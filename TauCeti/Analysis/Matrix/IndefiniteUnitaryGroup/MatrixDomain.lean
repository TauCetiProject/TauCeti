/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Gram.Complex
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Blocks
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The rectangular matrix domain and fractional-linear action of `U(p, q)`

Every point is a translate of the origin. The defect determinant formula describes
how the action changes the determinant used in the domain potential.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal
open scoped ComplexOrder MatrixOrder

namespace TauCeti

/-- The rectangular matrix domain of `U(p, q)`, defined by positivity of the defect
`1 - Z * Zᴴ`. -/
def IndefiniteUnitaryDomain (p q : Type*) [Fintype q] [DecidableEq p] : Type _ :=
  {Z : Matrix p q ℂ // (1 - Z * Zᴴ).PosDef}

namespace IndefiniteUnitaryDomain

variable {p q : Type*} [Fintype q] [DecidableEq p]

/-- Construct a point of the matrix domain from a matrix with positive-definite defect. -/
def mk (Z : Matrix p q ℂ) (hZ : (1 - Z * Zᴴ).PosDef) : IndefiniteUnitaryDomain p q := ⟨Z, hZ⟩

/-- The rectangular matrix underlying a point of the domain. -/
def val (Z : IndefiniteUnitaryDomain p q) : Matrix p q ℂ := Subtype.val Z

/-- A point of the matrix domain has positive-definite defect. -/
theorem posDef_defect (Z : IndefiniteUnitaryDomain p q) : (1 - Z.val * Z.valᴴ).PosDef :=
  Subtype.property Z

@[simp]
theorem val_mk (Z : Matrix p q ℂ) (hZ : (1 - Z * Zᴴ).PosDef) : (mk Z hZ).val = Z := by rfl

@[ext]
theorem ext {Z W : IndefiniteUnitaryDomain p q} (h : Z.val = W.val) : Z = W := Subtype.ext h

instance : Zero (IndefiniteUnitaryDomain p q) :=
  ⟨mk 0 (by simpa using (PosDef.one : (1 : Matrix p p ℂ).PosDef))⟩

@[simp]
theorem val_zero : (0 : IndefiniteUnitaryDomain p q).val = 0 := by rfl

end IndefiniteUnitaryDomain

end TauCeti

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

private abbrev U (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] :=
  indefiniteUnitaryGroup p q ℂ

private abbrev Mat (p q : Type*) := Matrix p q ℂ
private abbrev BlockMat (p q : Type*) := Matrix (p ⊕ q) (p ⊕ q) ℂ

private abbrev matrix (g : U p q) : BlockMat p q := (g.val : BlockMat p q)

private def numerator (g : U p q) (Z : Mat p q) : Mat p q :=
  (matrix g).toBlocks₁₁ * Z + (matrix g).toBlocks₁₂

private def denominator (g : U p q) (Z : Mat p q) : Mat q q :=
  (matrix g).toBlocks₂₁ * Z + (matrix g).toBlocks₂₂

private theorem mul_graph (g : U p q) (Z : Mat p q) :
    matrix g * fromRows Z (1 : Mat q q) = fromRows (numerator g Z) (denominator g Z) := by
  conv_lhs => rw [← fromBlocks_toBlocks (matrix g)]
  rw [fromBlocks_mul_fromRows]
  simp [numerator, denominator]

private theorem graph_form (X : Mat p q) (Y : Mat q q) :
    (fromRows X Y)ᴴ * indefiniteDiagonal p q ℂ * fromRows X Y =
      Xᴴ * X - Yᴴ * Y := by
  rw [Matrix.mul_assoc, indefiniteDiagonal_eq_fromBlocks, fromBlocks_mul_fromRows,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

private theorem denominator_gram (g : U p q) (Z : Mat p q) :
    (denominator g Z)ᴴ * denominator g Z - (numerator g Z)ᴴ * numerator g Z = 1 - Zᴴ * Z := by
  let J := indefiniteDiagonal p q ℂ
  let F := fromRows Z (1 : Mat q q)
  have h : (matrix g * F)ᴴ * J * (matrix g * F) = Fᴴ * J * F := by
    calc
      _ = Fᴴ * (star (matrix g) * J * matrix g) * F := by
        simp only [conjTranspose_mul, Matrix.mul_assoc, star_eq_conjTranspose]
      _ = _ := by rw [mem_unitaryGroupOf_iff.mp g.property]
  dsimp only [J, F] at h
  rw [mul_graph, graph_form, graph_form] at h
  simpa using congrArg Neg.neg h

/-- The denominator in the fractional-linear action is an invertible matrix. -/
theorem isUnit_denominator (g : indefiniteUnitaryGroup p q ℂ) (Z : IndefiniteUnitaryDomain p q) :
    let M : Matrix (p ⊕ q) (p ⊕ q) ℂ := g.val
    IsUnit (M.toBlocks₂₁ * Z.val + M.toBlocks₂₂) := by
  have h := (posDef_one_sub_conjTranspose_mul_iff Z.val).2 Z.posDef_defect
  have hV : ((denominator g Z.val)ᴴ * denominator g Z.val).PosDef := by
    simpa only [← denominator_gram g Z.val, sub_add_cancel] using
      h.add_posSemidef (posSemidef_conjTranspose_mul_self (numerator g Z.val))
  exact isUnit_of_mul_isUnit_right hV.isUnit

private theorem defect_congruence (g : U p q) (Z Y : Mat p q)
    (hY : Y * denominator g Z = numerator g Z) :
    (denominator g Z)ᴴ * (1 - Yᴴ * Y) * denominator g Z = 1 - Zᴴ * Z := by
  calc
    _ = (denominator g Z)ᴴ * denominator g Z - (Y * denominator g Z)ᴴ * (Y * denominator g Z) := by
      simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
    _ = _ := by rw [hY, denominator_gram]

private theorem posDef_fractionalLinear (g : U p q) (Z : IndefiniteUnitaryDomain p q) :
    (1 - (numerator g Z.val * (denominator g Z.val)⁻¹) *
      (numerator g Z.val * (denominator g Z.val)⁻¹)ᴴ).PosDef := by
  let V := denominator g Z.val
  let Y := numerator g Z.val * V⁻¹
  have hV : IsUnit V := isUnit_denominator g Z
  have hdet := (isUnit_iff_isUnit_det V).1 hV
  have hYV : Y * V = numerator g Z.val := nonsing_inv_mul_cancel_right V _ hdet
  apply (posDef_one_sub_conjTranspose_mul_iff Y).1
  apply (hV.posDef_star_left_conjugate_iff).1
  rw [star_eq_conjTranspose, defect_congruence g Z.val Y hYV]
  exact (posDef_one_sub_conjTranspose_mul_iff Z.val).2 Z.posDef_defect

private def fractionalLinear (g : U p q) (Z : IndefiniteUnitaryDomain p q) :
    IndefiniteUnitaryDomain p q :=
  IndefiniteUnitaryDomain.mk (numerator g Z.val * (denominator g Z.val)⁻¹)
    (posDef_fractionalLinear g Z)

private theorem graph_fractionalLinear (g : U p q) (Z : IndefiniteUnitaryDomain p q) :
    fromRows (fractionalLinear g Z).val (1 : Mat q q) * denominator g Z.val =
      matrix g * fromRows Z.val (1 : Mat q q) := by
  rw [mul_graph, fromRows_mul]
  simp only [fractionalLinear, IndefiniteUnitaryDomain.val_mk, Matrix.one_mul]
  rw [nonsing_inv_mul_cancel_right (denominator g Z.val) _
    ((isUnit_iff_isUnit_det _).1 (isUnit_denominator g Z))]

private theorem eq_fractionalLinear_of_graph_mul {g : U p q} {Z W : IndefiniteUnitaryDomain p q}
    {V : Mat q q} (h : fromRows W.val 1 * V = matrix g * fromRows Z.val (1 : Mat q q)) :
    W = fractionalLinear g Z := by
  rw [fromRows_mul, mul_graph, Matrix.one_mul] at h
  obtain ⟨hW, rfl⟩ := fromRows_inj h
  apply IndefiniteUnitaryDomain.ext
  rw [fractionalLinear, IndefiniteUnitaryDomain.val_mk, ← hW,
    mul_nonsing_inv_cancel_right (denominator g Z.val) _
      ((isUnit_iff_isUnit_det _).1 (isUnit_denominator g Z))]

/-- The fractional linear action of `U(p, q)` on its matrix domain. -/
@[no_expose] instance instMulActionDomain :
    MulAction (indefiniteUnitaryGroup p q ℂ) (IndefiniteUnitaryDomain p q) := by
  refine { smul := fractionalLinear, one_smul := ?one, mul_smul := ?mul }
  case one =>
    intro Z
    symm
    apply eq_fractionalLinear_of_graph_mul (V := 1)
    simp only [matrix, matrix_one, Matrix.mul_one, Matrix.one_mul]
  case mul =>
    intro g h Z
    symm
    -- The scalar action is `fractionalLinear` by construction.
    change fractionalLinear g (fractionalLinear h Z) = fractionalLinear (g * h) Z
    apply eq_fractionalLinear_of_graph_mul
      (V := denominator g (fractionalLinear h Z).val * denominator h Z.val)
    rw [← Matrix.mul_assoc, graph_fractionalLinear, Matrix.mul_assoc, graph_fractionalLinear,
      ← Matrix.mul_assoc]
    simp only [matrix, matrix_mul]

/-- The action in block coordinates, with the nonsingular inverse of the denominator. -/
theorem val_smul (g : indefiniteUnitaryGroup p q ℂ) (Z : IndefiniteUnitaryDomain p q) :
    let M : Matrix (p ⊕ q) (p ⊕ q) ℂ := g.val
    (g • Z).val =
      (M.toBlocks₁₁ * Z.val + M.toBlocks₁₂) * (M.toBlocks₂₁ * Z.val + M.toBlocks₂₂)⁻¹ := by
  rfl

private theorem inv_sqrt_conjTranspose_mul_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Mat n n} (hA : A.PosDef) :
    ((CFC.sqrt A)⁻¹)ᴴ * A * (CFC.sqrt A)⁻¹ = 1 := by
  have hs : ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.inv.eq
  simpa only [hs] using hA.inv_sqrt_mul_mul_conjTranspose_inv_sqrt

/-- Every point of the domain is a translate of the origin. -/
theorem exists_smul_zero_eq (Z : IndefiniteUnitaryDomain p q) :
    ∃ g : indefiniteUnitaryGroup p q ℂ, g • 0 = Z := by
  -- The two block columns are orthogonal for the indefinite form. Normalize each
  -- by the inverse square root of its defect matrix.
  let P := 1 - Z.val * Z.valᴴ
  let Q := 1 - Z.valᴴ * Z.val
  let S := (CFC.sqrt P)⁻¹
  let T := (CFC.sqrt Q)⁻¹
  let J := indefiniteDiagonal p q ℂ
  let F := fromBlocks (1 : Mat p p) Z.val Z.valᴴ (1 : Mat q q)
  let E := fromBlocks S (0 : Mat p q) (0 : Mat q p) T
  have hP : P.PosDef := Z.posDef_defect
  have hQ : Q.PosDef := (posDef_one_sub_conjTranspose_mul_iff Z.val).2 hP
  have hF : Fᴴ * J * F = fromBlocks P 0 0 (-Q) := by
    simp [F, J, P, Q, indefiniteDiagonal_eq_fromBlocks, fromBlocks_conjTranspose,
      fromBlocks_multiply, sub_eq_add_neg]
  have hE : Eᴴ * fromBlocks P 0 0 (-Q) * E = J := by
    have hS : Sᴴ * P * S = 1 := inv_sqrt_conjTranspose_mul_mul hP
    have hT : Tᴴ * Q * T = 1 := inv_sqrt_conjTranspose_mul_mul hQ
    simp [E, J, indefiniteDiagonal_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply,
      hS, hT]
  have hFE : (F * E)ᴴ * J * (F * E) = J := by
    calc
      _ = Eᴴ * (Fᴴ * J * F) * E := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = J := by rw [hF, hE]
  have hu : IsUnit (F * E) := by
    apply isUnit_of_mul_isUnit_right (x := (F * E)ᴴ * J)
    rw [hFE]
    exact isUnit_indefiniteDiagonal
  let g : U p q := ⟨hu.unit,
    mem_unitaryGroupOf_iff.2 (by simpa only [hu.unit_spec, star_eq_conjTranspose] using hFE)⟩
  refine ⟨g, (eq_fractionalLinear_of_graph_mul (g := g) (Z := 0) (W := Z) (V := T) ?_).symm⟩
  rw [IndefiniteUnitaryDomain.val_zero]
  -- Unfold the constructed group element so that `hu.unit_spec` rewrites its matrix.
  change fromRows Z.val 1 * T = (hu.unit : BlockMat p q) * fromRows 0 1
  rw [hu.unit_spec]
  simp [F, E, fromBlocks_multiply, fromBlocks_mul_fromRows, fromRows_mul]

instance instIsPretransitiveDomain :
    MulAction.IsPretransitive (indefiniteUnitaryGroup p q ℂ) (IndefiniteUnitaryDomain p q) where
  exists_smul_eq Z W := by
    obtain ⟨g, rfl⟩ := exists_smul_zero_eq Z
    obtain ⟨h, rfl⟩ := exists_smul_zero_eq W
    exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- Under the fractional-linear action, the defect determinant is divided by the squared
modulus of the denominator determinant. -/
theorem det_defect_smul (g : indefiniteUnitaryGroup p q ℂ) (Z : IndefiniteUnitaryDomain p q) :
    let M : Matrix (p ⊕ q) (p ⊕ q) ℂ := g.val
    ((1 - (g • Z).val * (g • Z).valᴴ).det).re =
      ((1 - Z.val * Z.valᴴ).det).re /
        Complex.normSq (M.toBlocks₂₁ * Z.val + M.toBlocks₂₂).det := by
  let V := denominator g Z.val
  let W := (g • Z).val
  have hV : IsUnit V := isUnit_denominator g Z
  have hdet := (isUnit_iff_isUnit_det V).1 hV
  have hWV : W * V = numerator g Z.val := by
    dsimp only [W]
    rw [val_smul]
    exact nonsing_inv_mul_cancel_right V _ hdet
  have hgram := congrArg det (defect_congruence g Z.val W hWV)
  have hprod : (1 - Wᴴ * W).det * (Vᴴ * V).det = (1 - Z.valᴴ * Z.val).det := by
    simpa only [det_mul, mul_left_comm, mul_assoc] using hgram
  rw [Matrix.det_conjTranspose_mul_self] at hprod
  have hnorm : Complex.normSq V.det ≠ 0 := by simpa using hdet.ne_zero
  have hquot := (eq_div_iff (by exact_mod_cast hnorm)).2 hprod
  -- Fold the local matrices to match the determinant quotient in `hquot`.
  change ((1 - W * Wᴴ).det).re = ((1 - Z.val * Z.valᴴ).det).re / Complex.normSq V.det
  rw [det_one_sub_mul_comm W Wᴴ, det_one_sub_mul_comm Z.val Z.valᴴ, hquot]
  simp

/-- At the translate `g • 0`, the defect determinant is the inverse squared modulus of the
lower-right block determinant of `g`. -/
theorem det_defect_smul_zero (g : indefiniteUnitaryGroup p q ℂ) :
    let M : Matrix (p ⊕ q) (p ⊕ q) ℂ := g.val
    let Z : IndefiniteUnitaryDomain p q := g • 0
    ((1 - Z.val * Z.valᴴ).det).re = (Complex.normSq M.toBlocks₂₂.det)⁻¹ := by
  simpa [one_div] using det_defect_smul g (0 : IndefiniteUnitaryDomain p q)

end TauCeti.Matrix.indefiniteUnitaryGroup
