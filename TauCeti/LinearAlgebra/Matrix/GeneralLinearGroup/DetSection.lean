/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# `GL_n(R)` as a semidirect product of `SL_n(R)` and `Rˣ`

The determinant gives a short exact sequence `1 → SL_n(R) → GL_n(R) → Rˣ → 1`. The map
`t ↦ diag(1, …, t, …, 1)` with `t` in position `i` is a homomorphic section of the determinant.
So `GL_n(R)` is the semidirect product of `SL_n(R)` by `Rˣ`, where `t` acts on `SL_n(R)` by
conjugation with this diagonal matrix. For `n = 2` and `i = 1` the action is
`Matrix.SpecialLinearGroup.conjDiagonal`. The scalar map `t ↦ t • 1` is not a section, since its
determinant is `t ^ n` (`Matrix.GeneralLinearGroup.det_scalar`).

## Main results

* `Matrix.SpecialLinearGroup.toGLExtension`: the extension `1 → SL_n(R) → GL_n(R) → Rˣ → 1`.
* `Matrix.GeneralLinearGroup.det_diagonal_mulSingle`: the determinant of the diagonal matrix
  with `t` in position `i` and `1` elsewhere is `t`.
* `Matrix.GeneralLinearGroup.detSection`: this diagonal matrix as a splitting of the extension.
* `Matrix.GeneralLinearGroup.toGL_conjAct_detSection`: the induced action is conjugation by
  the diagonal matrix.
* `Matrix.GeneralLinearGroup.semidirectProductMulEquiv`: the isomorphism
  `SL_n(R) ⋊ Rˣ ≃* GL_n(R)`, with `det_semidirectProductMulEquiv` for its determinant.
* `Matrix.GeneralLinearGroup.conjAct_detSection_one_fin_two`: for `n = 2` the action is
  `Matrix.SpecialLinearGroup.conjDiagonal`.

## References

None. The decomposition is elementary.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

namespace GeneralLinearGroup

/-- The determinant of the diagonal matrix with `t` in position `i` and `1` elsewhere is `t`. -/
theorem det_diagonal_mulSingle (i : ι) (t : Rˣ) :
    Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i t) : Matrix.GeneralLinearGroup ι R) =
      t := by
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_diagonal_apply,
    Matrix.det_diagonal, ← Units.coe_prod, Fintype.prod_pi_mulSingle']

end GeneralLinearGroup

variable [Nonempty ι]

namespace SpecialLinearGroup

variable (ι R) in
/-- The short exact sequence `1 → SL_n(R) → GL_n(R) → Rˣ → 1` given by `toGL` and the
determinant. -/
def toGLExtension :
    GroupExtension (Matrix.SpecialLinearGroup ι R) (Matrix.GeneralLinearGroup ι R) Rˣ where
  inl := Matrix.SpecialLinearGroup.toGL
  rightHom := Matrix.GeneralLinearGroup.det
  inl_injective := Matrix.SpecialLinearGroup.toGL_injective
  range_inl_eq_ker_rightHom := Matrix.SpecialLinearGroup.range_toGL_eq_ker_det
  rightHom_surjective := Matrix.GeneralLinearGroup.det_surjective

/-- The inclusion of `toGLExtension` is `toGL`. -/
@[simp]
theorem toGLExtension_inl :
    (toGLExtension ι R).inl =
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup ι R →* _) :=
  (rfl)

/-- The projection of `toGLExtension` is the determinant. -/
@[simp]
theorem toGLExtension_rightHom :
    (toGLExtension ι R).rightHom =
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup ι R →* Rˣ) :=
  (rfl)

end SpecialLinearGroup

namespace GeneralLinearGroup

variable (R) in
/-- The determinant section `t ↦ diag(1, …, t, …, 1)`, with `t` in position `i`, as a splitting
of `1 → SL_n(R) → GL_n(R) → Rˣ → 1`. -/
def detSection (i : ι) : (Matrix.SpecialLinearGroup.toGLExtension ι R).Splitting where
  toFun t := Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i t)
  map_one' := by simp
  map_mul' s t := by simp [Pi.mulSingle_mul]
  rightInverse_rightHom t := det_diagonal_mulSingle i t

/-- The value of `detSection` is the diagonal matrix with `t` in position `i`. -/
@[simp]
theorem detSection_apply (i : ι) (t : Rˣ) :
    detSection R i t = Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i t) :=
  (rfl)

variable (R) in
/-- For `n = 2`, the determinant section in position `1` is `t ↦ diag(1, t)`. -/
theorem detSection_one_fin_two (t : Rˣ) :
    detSection R (1 : Fin 2) t = Matrix.GeneralLinearGroup.diagonal ![1, t] := by
  rw [detSection_apply]
  congr 1
  ext j
  fin_cases j <;> simp

/-- The action of `Rˣ` on `SL_n(R)` induced by `detSection` is conjugation by the diagonal
matrix, read in `GL_n(R)`. -/
theorem toGL_conjAct_detSection (i : ι) (t : Rˣ) (g : Matrix.SpecialLinearGroup ι R) :
    Matrix.SpecialLinearGroup.toGL ((detSection R i).conjAct t g) =
      detSection R i t * Matrix.SpecialLinearGroup.toGL g * (detSection R i t)⁻¹ :=
  GroupExtension.inl_conjAct_comm (Matrix.SpecialLinearGroup.toGLExtension ι R)
    (e := detSection R i t) (n := g)

variable (R) in
/-- For `n = 2`, the action induced by `detSection` in position `1` is
`Matrix.SpecialLinearGroup.conjDiagonal`. -/
theorem conjAct_detSection_one_fin_two (t : Rˣ) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (detSection R (1 : Fin 2)).conjAct t g = Matrix.SpecialLinearGroup.conjDiagonal t g := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_conjAct_detSection, Matrix.SpecialLinearGroup.toGL_conjDiagonal,
    detSection_one_fin_two]

variable (R) in
/-- **`GL_n(R)` is the semidirect product of `SL_n(R)` by `Rˣ`**, where `Rˣ` acts through
conjugation by the diagonal matrix with `t` in position `i`. -/
noncomputable def semidirectProductMulEquiv (i : ι) :
    SemidirectProduct (Matrix.SpecialLinearGroup ι R) Rˣ (detSection R i).conjAct ≃*
      Matrix.GeneralLinearGroup ι R :=
  (detSection R i).semidirectProductMulEquiv

/-- The isomorphism sends `(g, t)` to `g * diag(1, …, t, …, 1)`. -/
theorem semidirectProductMulEquiv_apply (i : ι)
    (x : SemidirectProduct (Matrix.SpecialLinearGroup ι R) Rˣ (detSection R i).conjAct) :
    semidirectProductMulEquiv R i x =
      Matrix.SpecialLinearGroup.toGL x.left *
        Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i x.right) :=
  (rfl)

/-- The isomorphism restricts to `toGL` on `SL_n(R)`. -/
@[simp]
theorem semidirectProductMulEquiv_inl (i : ι) (g : Matrix.SpecialLinearGroup ι R) :
    semidirectProductMulEquiv R i (SemidirectProduct.inl g) =
      Matrix.SpecialLinearGroup.toGL g := by
  simp [semidirectProductMulEquiv_apply]

/-- The isomorphism restricts to the diagonal section on `Rˣ`. -/
@[simp]
theorem semidirectProductMulEquiv_inr (i : ι) (t : Rˣ) :
    semidirectProductMulEquiv R i (SemidirectProduct.inr t) =
      Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i t) := by
  simp [semidirectProductMulEquiv_apply]

/-- The determinant of the image of `(g, t)` is `t`. -/
@[simp]
theorem det_semidirectProductMulEquiv (i : ι)
    (x : SemidirectProduct (Matrix.SpecialLinearGroup ι R) Rˣ (detSection R i).conjAct) :
    Matrix.GeneralLinearGroup.det (semidirectProductMulEquiv R i x) = x.right := by
  rw [semidirectProductMulEquiv_apply, map_mul, Matrix.SpecialLinearGroup.coeToGL_det, one_mul,
    det_diagonal_mulSingle]

end GeneralLinearGroup

end Matrix
