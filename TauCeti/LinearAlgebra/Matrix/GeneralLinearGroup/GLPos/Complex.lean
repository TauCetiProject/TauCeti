/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
import Mathlib.RingTheory.Complex
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes

/-!
# The action of `GL⁺(2, ℝ)` on `ℂ`

A matrix `T ∈ GL⁺(2, ℝ)` acts on `ℂ` by the real-linear map whose matrix in the real basis `1, i`
(`Complex.basisOneI`) is `T`. The action has the determinant of `T` and is faithful, and every
real-linear map of `ℂ` of positive determinant is the action of exactly one `T`. A nonzero complex
number `z` acts by multiplication through the matrix `ofComplexUnits z`. Every elliptic element of
`GL(2, ℝ)` is conjugate to such a matrix.

## Main definitions

* `Matrix.GLPos.toComplexEnd`: `GL⁺(2, ℝ)` acting on `ℂ` by real-linear maps.
* `Matrix.GLPos.ofComplexUnits`: multiplication by a nonzero complex number, as an element of
  `GL⁺(2, ℝ)`.
* `Matrix.GLPos.ofComplexEnd`: a real-linear map of `ℂ` of positive determinant, as an element of
  `GL⁺(2, ℝ)`.

## Main statements

* `Matrix.GLPos.det_toComplexEnd`: the action of `T` on `ℂ` has the determinant of `T`.
* `Matrix.GLPos.toComplexEnd_injective`: the action is faithful.
* `Matrix.GLPos.toComplexEnd_ofComplexEnd`, `Matrix.GLPos.ofComplexEnd_toComplexEnd`:
  `ofComplexEnd` inverts the action on the maps of positive determinant.
* `Matrix.GLPos.toComplexEnd_ofComplexUnits`: `ofComplexUnits z` acts by multiplication by `z`.
* `Matrix.GeneralLinearGroup.IsElliptic.exists_isConj_ofComplexUnits`: an elliptic element of
  `GL(2, ℝ)` is conjugate to `ofComplexUnits w` for its eigenvalue `w` of positive imaginary part.
-/

public section

noncomputable section

open Complex

namespace Matrix.GLPos

/-- `GL⁺(2, ℝ)` acting on `ℂ`: `T` acts by the real-linear map whose matrix in the basis
`Complex.basisOneI` (`1`, `i`) is `T`. -/
def toComplexEnd : GLPos (Fin 2) ℝ →* Module.End ℝ ℂ :=
  (toLinAlgEquiv Complex.basisOneI : Matrix (Fin 2) (Fin 2) ℝ →* Module.End ℝ ℂ).comp
    ((Units.coeHom _).comp (GLPos (Fin 2) ℝ).subtype)

theorem toComplexEnd_def (T : GLPos (Fin 2) ℝ) :
    toComplexEnd T = toLin Complex.basisOneI Complex.basisOneI (T : GL (Fin 2) ℝ) :=
  (rfl)

/-- The determinant of the action of `T` on `ℂ` is the determinant of `T`. -/
@[simp]
theorem det_toComplexEnd (T : GLPos (Fin 2) ℝ) :
    LinearMap.det (toComplexEnd T) = ((T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [toComplexEnd_def, LinearMap.det_toLin]

theorem det_toComplexEnd_pos (T : GLPos (Fin 2) ℝ) : 0 < LinearMap.det (toComplexEnd T) := by
  rw [det_toComplexEnd, ← GeneralLinearGroup.val_det_apply]
  exact (mem_glpos _).1 T.property

/-- A nonzero complex number `z`, as the matrix of multiplication by `z` in the basis
`Complex.basisOneI`; its determinant is `|z|² > 0`. -/
def ofComplexUnits : ℂˣ →* GLPos (Fin 2) ℝ :=
  (TauCeti.unitsLeftMulMatrix Complex.basisOneI).codRestrict (GLPos (Fin 2) ℝ) fun z ↦ by
    rw [mem_glpos, TauCeti.val_det_unitsLeftMulMatrix, Algebra.norm_complex_apply]
    exact normSq_pos.2 z.ne_zero

theorem ofComplexUnits_def (z : ℂˣ) :
    (ofComplexUnits z : GL (Fin 2) ℝ) = TauCeti.unitsLeftMulMatrix Complex.basisOneI z :=
  (rfl)

@[simp]
theorem coe_ofComplexUnits (z : ℂˣ) :
    ((ofComplexUnits z : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Algebra.leftMulMatrix Complex.basisOneI (z : ℂ) := by
  rw [ofComplexUnits_def, TauCeti.coe_unitsLeftMulMatrix]

/-- The entries of `ofComplexUnits z`. -/
theorem coe_ofComplexUnits_eq_of (z : ℂˣ) :
    ((ofComplexUnits z : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := by
  rw [coe_ofComplexUnits, Algebra.leftMulMatrix_complex]

/-- `ofComplexUnits z` acts on `ℂ` by multiplication by `z`. -/
@[simp]
theorem toComplexEnd_ofComplexUnits (z : ℂˣ) :
    toComplexEnd (ofComplexUnits z) = LinearMap.mul ℝ ℂ z := by
  rw [toComplexEnd_def, coe_ofComplexUnits, Algebra.leftMulMatrix_apply, toLin_toMatrix,
    Algebra.coe_lmul_eq_mul]

/-- `GL⁺(2, ℝ)` acts faithfully on `ℂ`. -/
theorem toComplexEnd_injective : Function.Injective toComplexEnd := fun T T' h ↦
  Subtype.ext (Units.ext ((toLin Complex.basisOneI Complex.basisOneI).injective
    (by rwa [toComplexEnd_def, toComplexEnd_def] at h)))

/-- A real-linear map `L` of `ℂ` of positive determinant, as the element of `GL⁺(2, ℝ)` whose
matrix in the basis `Complex.basisOneI` is that of `L`. -/
def ofComplexEnd (L : Module.End ℝ ℂ) (hL : 0 < L.det) : GLPos (Fin 2) ℝ :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L)
      (by rw [LinearMap.det_toMatrix]; exact hL.ne'),
    by rw [mem_glpos]; simpa [LinearMap.det_toMatrix] using hL⟩

theorem ofComplexEnd_def (L : Module.End ℝ ℂ) (hL : 0 < L.det) :
    ((ofComplexEnd L hL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L :=
  (rfl)

/-- `ofComplexEnd L hL` acts on `ℂ` by `L`. -/
@[simp]
theorem toComplexEnd_ofComplexEnd (L : Module.End ℝ ℂ) (hL : 0 < L.det) :
    toComplexEnd (ofComplexEnd L hL) = L := by
  rw [toComplexEnd_def, ofComplexEnd_def, toLin_toMatrix]

/-- The action of `T` on `ℂ`, as an element of `GL⁺(2, ℝ)`, is `T`. -/
@[simp]
theorem ofComplexEnd_toComplexEnd (T : GLPos (Fin 2) ℝ) (h : 0 < (toComplexEnd T).det) :
    ofComplexEnd (toComplexEnd T) h = T :=
  toComplexEnd_injective (toComplexEnd_ofComplexEnd _ _)

end Matrix.GLPos

namespace Matrix.GeneralLinearGroup.IsElliptic

/-- **The normal form of an elliptic element of `GL(2, ℝ)`.** It is conjugate to the matrix of
multiplication by its eigenvalue of positive imaginary part. -/
theorem exists_isConj_ofComplexUnits {g : GL (Fin 2) ℝ} (hg : g.IsElliptic) :
    ∃ w : ℂˣ, (w : ℂ) = ⟨g.val.trace / 2, √(-g.val.discr) / 2⟩ ∧
      IsConj g (GLPos.ofComplexUnits w : GL (Fin 2) ℝ) := by
  have hd : 0 < -g.val.discr := neg_pos.2 hg
  have hs : √(-g.val.discr) ^ 2 = -g.val.discr := Real.sq_sqrt hd.le
  have hw : (⟨g.val.trace / 2, √(-g.val.discr) / 2⟩ : ℂ) ≠ 0 := fun h ↦
    (half_pos (Real.sqrt_pos.2 hd)).ne' (congrArg Complex.im h)
  let w := Units.mk0 _ hw
  have ht : g.val.trace = (GLPos.ofComplexUnits w : GL (Fin 2) ℝ).val.trace := by
    simp only [GLPos.coe_ofComplexUnits_eq_of, trace_fin_two_of, w, Units.val_mk0, add_halves]
  have hdet : g.val.det = (GLPos.ofComplexUnits w : GL (Fin 2) ℝ).val.det := by
    simp only [GLPos.coe_ofComplexUnits_eq_of, det_fin_two_of, w, Units.val_mk0]
    rw [discr_fin_two] at hs ⊢
    linear_combination -hs / 4
  refine ⟨w, rfl, (TauCeti.isConj_iff_of_notMem_range_scalar
    (notMem_range_scalar_of_discr_ne_zero hg.ne) (notMem_range_scalar_of_discr_ne_zero ?_)).2
      ⟨ht, hdet⟩⟩
  rw [discr_fin_two, ← ht, ← hdet, ← discr_fin_two]
  exact hg.ne

end Matrix.GeneralLinearGroup.IsElliptic
