/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# The semidirect-product decomposition `GL₂(ℤ) ≃* SL₂(ℤ) ⋊_{D} ℤˣ`

The determinant on `GL₂(ℤ)` has target `ℤˣ = {±1}`. The orientation-reversing diagonal
`D = diag(1, -1)` conjugates `SL₂(ℤ)` into itself and satisfies `D² = 1`; conjugation by `D`
therefore defines an action `glConjAction : ℤˣ →* MulAut SL₂(ℤ)` sending `1` to the identity
and `-1` to conjugation by `D`. The map

`sl₂(ℤ) ⋊[glConjAction] ℤˣ →* GL₂(ℤ),  (n, u) ↦ toGL n * D^u`

is an isomorphism, with inverse `g ↦ (g * D^{det g}, det g)`. This is the structural
decomposition `GL₂(ℤ) = SL₂(ℤ) ⋊ C₂` underlying `Mod(T²) ≅ GL₂(ℤ)` and its orientation-preserving
subgroup `Mod⁺(T²) ≅ SL₂(ℤ)`.

## Main results

* `TauCeti.Matrix.SpecialLinearGroup.glRefl`: the matrix `diag(1, -1)` in `GL₂(ℤ)`.
* `glRefl_det`, `glRefl_mul_self`: `det D = -1`, `D * D = 1`.
* `glConjAction`: the action of `ℤˣ` on `SL₂(ℤ)` by conjugation by `D`.
* `glEquivSemidirect`: `GL₂(ℤ) ≃* SL₂(ℤ) ⋊[glConjAction] ℤˣ`.
-/

public section

open Matrix
open scoped MatrixGroups
open SemidirectProduct

namespace TauCeti.Matrix.SpecialLinearGroup

/-- The orientation-reversing diagonal matrix `diag(1, -1)` in `GL₂(ℤ)`. -/
noncomputable def glRefl : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.diagonal ![(1 : ℤˣ), (-1 : ℤˣ)]

/-- The reflection has determinant `-1`. -/
theorem glRefl_det : Matrix.GeneralLinearGroup.det glRefl = -1 := by
  apply Units.ext
  simp [glRefl, Matrix.GeneralLinearGroup.det, Matrix.det_diagonal]

/-- The reflection is an involution. -/
theorem glRefl_mul_self : glRefl * glRefl = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [glRefl, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every unit of `ℤ` is `1` or `-1`. -/
private theorem units_eq_one_or_neg_one (u : ℤˣ) : u = 1 ∨ u = -1 := by
  have hmem : u ∈ ({1, -1} : Finset ℤˣ) := by
    rw [← UnitsInt.univ]
    exact Finset.mem_univ u
  simpa using hmem

/-- The inverse of `glRefl` is itself. -/
private theorem glRefl_inv : glRefl⁻¹ = glRefl :=
  inv_eq_of_mul_eq_one_right glRefl_mul_self

/-- A general linear matrix of determinant one, viewed as an element of `SL₂(ℤ)`. -/
private noncomputable def toSLOfDet (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (h : Matrix.GeneralLinearGroup.det g = 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨g.val, by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact congrArg Units.val h⟩

private theorem toGL_toSLOfDet (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (h : Matrix.GeneralLinearGroup.det g = 1) :
    Matrix.SpecialLinearGroup.toGL (toSLOfDet g h) = g := by
  apply Units.ext
  rfl

/-- Conjugation by `D = diag(1, -1)` on `SL₂(ℤ)`. -/
private noncomputable def conjD : MulAut (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  toFun A := toSLOfDet (glRefl * Matrix.SpecialLinearGroup.toGL A * glRefl⁻¹) (by
    rw [map_mul, map_mul, glRefl_det, Matrix.SpecialLinearGroup.coeToGL_det, map_inv,
      glRefl_det]
    norm_num)
  invFun A := toSLOfDet (glRefl * Matrix.SpecialLinearGroup.toGL A * glRefl⁻¹) (by
    rw [map_mul, map_mul, glRefl_det, Matrix.SpecialLinearGroup.coeToGL_det, map_inv,
      glRefl_det]
    norm_num)
  left_inv A := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_toSLOfDet, toGL_toSLOfDet]
    simp only [glRefl_inv]
    calc
      glRefl * (glRefl * Matrix.SpecialLinearGroup.toGL A * glRefl) * glRefl
          = (glRefl * glRefl) * Matrix.SpecialLinearGroup.toGL A *
              (glRefl * glRefl) := by group
      _ = Matrix.SpecialLinearGroup.toGL A := by
            rw [glRefl_mul_self]
            simp
  right_inv A := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_toSLOfDet, toGL_toSLOfDet]
    simp only [glRefl_inv]
    calc
      glRefl * (glRefl * Matrix.SpecialLinearGroup.toGL A * glRefl) * glRefl
          = (glRefl * glRefl) * Matrix.SpecialLinearGroup.toGL A *
              (glRefl * glRefl) := by group
      _ = Matrix.SpecialLinearGroup.toGL A := by
            rw [glRefl_mul_self]
            simp
  map_mul' A B := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_toSLOfDet]
    simp only [map_mul]
    rw [toGL_toSLOfDet, toGL_toSLOfDet]
    group

private theorem conjD_mul_self : conjD * conjD = 1 := by
  have htoGL_conjD : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Matrix.SpecialLinearGroup.toGL (conjD A) =
        glRefl * Matrix.SpecialLinearGroup.toGL A * glRefl⁻¹ := fun A => by
    dsimp [conjD]
    rw [toGL_toSLOfDet]
  apply MulEquiv.ext
  intro A
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [MulAut.mul_apply]
  rw [MulAut.one_apply]
  rw [htoGL_conjD, htoGL_conjD]
  simp only [glRefl_inv]
  calc
    glRefl * (glRefl * Matrix.SpecialLinearGroup.toGL A * glRefl) * glRefl
        = (glRefl * glRefl) * Matrix.SpecialLinearGroup.toGL A *
            (glRefl * glRefl) := by group
    _ = Matrix.SpecialLinearGroup.toGL A := by
          rw [glRefl_mul_self]
          simp

/-- The action of `ℤˣ = {±1}` on `SL₂(ℤ)` by conjugation by `D = diag(1, -1)`. -/
noncomputable def glConjAction : ℤˣ →* MulAut (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  toFun u := if u = 1 then 1 else conjD
  map_one' := by simp
  map_mul' u v := by
    rcases units_eq_one_or_neg_one u with rfl | rfl <;>
      rcases units_eq_one_or_neg_one v with rfl | rfl <;>
      simp [conjD_mul_self]

/-- The homomorphism `ℤˣ →* GL₂(ℤ)` sending `1` to `1` and `-1` to `D`. -/
private noncomputable def glSignHom : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℤ where
  toFun u := if u = 1 then 1 else glRefl
  map_one' := by simp
  map_mul' u v := by
    rcases units_eq_one_or_neg_one u with rfl | rfl <;>
      rcases units_eq_one_or_neg_one v with rfl | rfl <;>
      simp [glRefl_mul_self]

@[simp]
private theorem glSignHom_one : glSignHom 1 = 1 := by simp [glSignHom]

@[simp]
private theorem glSignHom_neg_one : glSignHom (-1 : ℤˣ) = glRefl := by simp [glSignHom]

private theorem glSignHom_det (u : ℤˣ) :
    Matrix.GeneralLinearGroup.det (glSignHom u) = u := by
  rcases units_eq_one_or_neg_one u with rfl | rfl <;> simp [glSignHom, glRefl_det]

private theorem glConjAction_compat :
    ∀ u : ℤˣ, (Matrix.SpecialLinearGroup.toGL).comp
        (glConjAction u).toMonoidHom =
      (MulAut.conj (glSignHom u)).toMonoidHom.comp Matrix.SpecialLinearGroup.toGL := by
  have htoGL_conjD : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Matrix.SpecialLinearGroup.toGL (conjD A) =
        glRefl * Matrix.SpecialLinearGroup.toGL A * glRefl⁻¹ := fun A => by
    dsimp [conjD]
    rw [toGL_toSLOfDet]
  intro u
  apply MonoidHom.ext
  intro A
  rcases units_eq_one_or_neg_one u with rfl | rfl
  · simp [glConjAction, glSignHom]
  · simp [glConjAction, glSignHom, MulAut.conj_apply, htoGL_conjD]

/-- The semidirect-product homomorphism `SL₂(ℤ) ⋊[glConjAction] ℤˣ →* GL₂(ℤ)`. -/
private noncomputable def glSemidirectHom :
    SemidirectProduct (Matrix.SpecialLinearGroup (Fin 2) ℤ) ℤˣ glConjAction →*
      Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  SemidirectProduct.lift Matrix.SpecialLinearGroup.toGL glSignHom glConjAction_compat

private theorem glSemidirectHom_injective : Function.Injective glSemidirectHom := by
  have hglSemidirectHom_apply : ∀ (n : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u : ℤˣ),
      glSemidirectHom (SemidirectProduct.inl n * SemidirectProduct.inr u) =
        Matrix.SpecialLinearGroup.toGL n * glSignHom u := fun n u => by
    change SemidirectProduct.lift Matrix.SpecialLinearGroup.toGL glSignHom
      glConjAction_compat (SemidirectProduct.inl n * SemidirectProduct.inr u) = _
    rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
  intro a b hab
  have hfa : glSemidirectHom a =
      Matrix.SpecialLinearGroup.toGL a.left * glSignHom a.right := by
    rw [← inl_left_mul_inr_right a, hglSemidirectHom_apply]
    simp
  have hfb : glSemidirectHom b =
      Matrix.SpecialLinearGroup.toGL b.left * glSignHom b.right := by
    rw [← inl_left_mul_inr_right b, hglSemidirectHom_apply]
    simp
  have hdet := congrArg Matrix.GeneralLinearGroup.det hab
  rw [hfa, hfb, map_mul, map_mul, Matrix.SpecialLinearGroup.coeToGL_det,
    Matrix.SpecialLinearGroup.coeToGL_det, glSignHom_det, glSignHom_det, one_mul,
    one_mul] at hdet
  have hright : a.right = b.right := hdet
  have hleft : Matrix.SpecialLinearGroup.toGL a.left =
      Matrix.SpecialLinearGroup.toGL b.left := by
    have h := hfa.symm.trans (hab.trans hfb)
    rw [← hright] at h
    exact mul_right_cancel h
  have hleft' : a.left = b.left := Matrix.SpecialLinearGroup.toGL_injective hleft
  cases a
  cases b
  simp only at hleft' hright
  rw [hleft', hright]

private theorem glSemidirectHom_surjective : Function.Surjective glSemidirectHom := by
  have hglSemidirectHom_apply : ∀ (n : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u : ℤˣ),
      glSemidirectHom (SemidirectProduct.inl n * SemidirectProduct.inr u) =
        Matrix.SpecialLinearGroup.toGL n * glSignHom u := fun n u => by
    change SemidirectProduct.lift Matrix.SpecialLinearGroup.toGL glSignHom
      glConjAction_compat (SemidirectProduct.inl n * SemidirectProduct.inr u) = _
    rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
  intro x
  rcases units_eq_one_or_neg_one (Matrix.GeneralLinearGroup.det x) with h1 | hneg
  · have hx : x ∈ (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℤ).range := by
      rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
      exact h1
    rcases hx with ⟨n, hn⟩
    refine ⟨SemidirectProduct.inl n, ?_⟩
    change SemidirectProduct.lift Matrix.SpecialLinearGroup.toGL glSignHom
      glConjAction_compat (SemidirectProduct.inl n) = x
    rw [SemidirectProduct.lift_inl]
    exact hn
  · have hprod : Matrix.GeneralLinearGroup.det (x * glRefl) = 1 := by
      rw [map_mul, hneg, glRefl_det]
      decide
    have hx : x * glRefl ∈ (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℤ).range := by
      rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
      exact hprod
    rcases hx with ⟨n, hn⟩
    refine ⟨SemidirectProduct.inl n * SemidirectProduct.inr (-1 : ℤˣ), ?_⟩
    rw [hglSemidirectHom_apply, hn, glSignHom_neg_one, mul_assoc, glRefl_mul_self, mul_one]

private theorem glSemidirectHom_bijective : Function.Bijective glSemidirectHom :=
  ⟨glSemidirectHom_injective, glSemidirectHom_surjective⟩

/-- **`GL₂(ℤ)` is the semidirect product `SL₂(ℤ) ⋊_{diag(1,-1)} ℤˣ`.** -/
noncomputable def glEquivSemidirect :
    Matrix.GeneralLinearGroup (Fin 2) ℤ ≃*
      SemidirectProduct (Matrix.SpecialLinearGroup (Fin 2) ℤ) ℤˣ glConjAction :=
  (MulEquiv.ofBijective glSemidirectHom glSemidirectHom_bijective).symm

end TauCeti.Matrix.SpecialLinearGroup
