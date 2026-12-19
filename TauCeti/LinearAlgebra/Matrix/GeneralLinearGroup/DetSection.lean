/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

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
* `Matrix.GeneralLinearGroup.detSection`: this diagonal matrix as a splitting of the extension.
* `Matrix.GeneralLinearGroup.toGL_conjAct_detSection`: the induced action is conjugation by
  the diagonal matrix.
* `Matrix.GeneralLinearGroup.detSection_semidirectProductMulEquiv_apply`: the isomorphism
  `SL_n(R) ⋊ Rˣ ≃* GL_n(R)` of `(detSection R i).semidirectProductMulEquiv`, with lemmas for its
  determinant and for the components of its inverse.
* `Matrix.GeneralLinearGroup.conjAct_detSection_one_fin_two`: for `n = 2` the action is
  `Matrix.SpecialLinearGroup.conjDiagonal`.

## References

None. The decomposition is elementary.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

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
  __ := Matrix.GeneralLinearGroup.diagonal.comp (MonoidHom.mulSingle _ i)
  rightInverse_rightHom t := TauCeti.det_diagGL_mulSingle i t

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

/-- The isomorphism `(detSection R i).semidirectProductMulEquiv` sends `(g, t)` to
`g * diag(1, …, t, …, 1)`. -/
theorem detSection_semidirectProductMulEquiv_apply (i : ι)
    (x : SemidirectProduct (Matrix.SpecialLinearGroup ι R) Rˣ (detSection R i).conjAct) :
    (detSection R i).semidirectProductMulEquiv x =
      Matrix.SpecialLinearGroup.toGL x.left *
        Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i x.right) :=
  (rfl)

/-- The isomorphism restricts to `toGL` on `SL_n(R)`. -/
@[simp]
theorem detSection_semidirectProductMulEquiv_inl (i : ι) (g : Matrix.SpecialLinearGroup ι R) :
    (detSection R i).semidirectProductMulEquiv (SemidirectProduct.inl g) =
      Matrix.SpecialLinearGroup.toGL g := by
  simp [detSection_semidirectProductMulEquiv_apply]

/-- The isomorphism restricts to the diagonal section on `Rˣ`. -/
@[simp]
theorem detSection_semidirectProductMulEquiv_inr (i : ι) (t : Rˣ) :
    (detSection R i).semidirectProductMulEquiv (SemidirectProduct.inr t) =
      Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i t) := by
  simp [detSection_semidirectProductMulEquiv_apply]

/-- The determinant of the image of `(g, t)` is `t`. -/
@[simp]
theorem det_detSection_semidirectProductMulEquiv (i : ι)
    (x : SemidirectProduct (Matrix.SpecialLinearGroup ι R) Rˣ (detSection R i).conjAct) :
    Matrix.GeneralLinearGroup.det ((detSection R i).semidirectProductMulEquiv x) = x.right := by
  rw [detSection_semidirectProductMulEquiv_apply, map_mul,
    Matrix.SpecialLinearGroup.coeToGL_det, one_mul, TauCeti.det_diagGL_mulSingle]

/-- The `Rˣ` component of the preimage of `g` is its determinant. -/
@[simp]
theorem detSection_semidirectProductMulEquiv_symm_apply_right (i : ι)
    (g : Matrix.GeneralLinearGroup ι R) :
    ((detSection R i).semidirectProductMulEquiv.symm g).right =
      Matrix.GeneralLinearGroup.det g := by
  rw [← det_detSection_semidirectProductMulEquiv i, MulEquiv.apply_symm_apply]

/-- The `SL_n(R)` component of the preimage of `g` is `g` divided by the diagonal matrix of
its determinant. -/
@[simp]
theorem toGL_detSection_semidirectProductMulEquiv_symm_apply_left (i : ι)
    (g : Matrix.GeneralLinearGroup ι R) :
    Matrix.SpecialLinearGroup.toGL ((detSection R i).semidirectProductMulEquiv.symm g).left =
      g * (detSection R i (Matrix.GeneralLinearGroup.det g))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, detSection_apply,
    ← detSection_semidirectProductMulEquiv_symm_apply_right,
    ← detSection_semidirectProductMulEquiv_apply, MulEquiv.apply_symm_apply]

end GeneralLinearGroup

end Matrix
