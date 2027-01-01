/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Invertible matrices over one factor of a product of semirings

Let `A` and `B` be semirings. Extending an invertible matrix over `A` or over `B` by the identity
matrix in the other component embeds `GL n A` and `GL n B` in `GL n (A × B)`. Under
`TauCeti.prodEquivGL : GL n (A × B) ≃* GL n A × GL n B` these are the inclusions of the two factors,
so their images commute, and every invertible matrix over `A × B` is the product of its two
components.

## Main definitions

* `TauCeti.inlGL`: the embedding `x ↦ (x, 1)` of `GL n A` in `GL n (A × B)`.
* `TauCeti.inrGL`: the embedding `y ↦ (1, y)` of `GL n B` in `GL n (A × B)`.

## Main results

* `TauCeti.inlGL_mul_inrGL`: `(x, 1) (1, y)` is the matrix with components `x` and `y`.
* `TauCeti.inlGL_map_fst_mul_inrGL_map_snd`: over commutative rings, `g = (g₁, 1) (1, g₂)`.
* `TauCeti.commute_inlGL_inrGL`: the two images commute.
* `TauCeti.inlGL_mem_upperUnitriangularGroup_iff`,
  `TauCeti.inrGL_mem_upperUnitriangularGroup_iff`: the embeddings preserve and reflect upper
  unitriangular matrices.
-/

public section

open Matrix

namespace TauCeti

section Semiring

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Type*} [Semiring A] [Semiring B]

variable (B) in
/-- The invertible matrix `(x, 1)` over `A × B`, for an invertible matrix `x` over `A`. -/
def inlGL : GL n A →* GL n (A × B) :=
  (prodEquivGL n A B).symm.toMonoidHom.comp (MonoidHom.inl _ _)

variable (A) in
/-- The invertible matrix `(1, y)` over `A × B`, for an invertible matrix `y` over `B`. -/
def inrGL : GL n B →* GL n (A × B) :=
  (prodEquivGL n A B).symm.toMonoidHom.comp (MonoidHom.inr _ _)

/-- The entries of `(x, 1)`. -/
@[simp]
theorem inlGL_apply (x : GL n A) (i j : n) :
    (inlGL B x : Matrix n n (A × B)) i j = (x.val i j, (1 : Matrix n n B) i j) := by
  simp [inlGL]

/-- The entries of `(1, y)`. -/
@[simp]
theorem inrGL_apply (y : GL n B) (i j : n) :
    (inrGL A y : Matrix n n (A × B)) i j = ((1 : Matrix n n A) i j, y.val i j) := by
  simp [inrGL]

/-- The components of `(x, 1)` are `x` and `1`. -/
@[simp]
theorem prodEquivGL_inlGL (x : GL n A) : prodEquivGL n A B (inlGL B x) = (x, 1) :=
  (prodEquivGL n A B).apply_symm_apply _

/-- The components of `(1, y)` are `1` and `y`. -/
@[simp]
theorem prodEquivGL_inrGL (y : GL n B) : prodEquivGL n A B (inrGL A y) = (1, y) :=
  (prodEquivGL n A B).apply_symm_apply _

/-- `x ↦ (x, 1)` is injective. -/
theorem inlGL_injective : Function.Injective (inlGL (n := n) (A := A) B) :=
  (prodEquivGL n A B).symm.injective.comp (Prod.mk_left_injective 1)

/-- `y ↦ (1, y)` is injective. -/
theorem inrGL_injective : Function.Injective (inrGL (n := n) (B := B) A) :=
  (prodEquivGL n A B).symm.injective.comp (Prod.mk_right_injective 1)

/-- The product of `(x, 1)` and `(1, y)` is the matrix with components `x` and `y`. -/
theorem inlGL_mul_inrGL (x : GL n A) (y : GL n B) :
    inlGL B x * inrGL A y = (prodEquivGL n A B).symm (x, y) := by
  rw [MulEquiv.eq_symm_apply, map_mul, prodEquivGL_inlGL, prodEquivGL_inrGL, Prod.mk_mul_mk,
    mul_one, one_mul]

/-- The images of `GL n A` and `GL n B` in `GL n (A × B)` commute. -/
theorem commute_inlGL_inrGL (x : GL n A) (y : GL n B) : Commute (inlGL B x) (inrGL A y) :=
  (MonoidHom.commute_inl_inr x y).map (prodEquivGL n A B).symm.toMonoidHom

end Semiring

section CommRing

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Type*} [CommRing A] [CommRing B]

/-- The first component of `(x, 1)` is `x`. -/
@[simp]
theorem map_fst_inlGL (x : GL n A) :
    GeneralLinearGroup.map (RingHom.fst A B) (inlGL B x) = x :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- The second component of `(x, 1)` is `1`. -/
@[simp]
theorem map_snd_inlGL (x : GL n A) :
    GeneralLinearGroup.map (RingHom.snd A B) (inlGL B x) = 1 :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- The first component of `(1, y)` is `1`. -/
@[simp]
theorem map_fst_inrGL (y : GL n B) :
    GeneralLinearGroup.map (RingHom.fst A B) (inrGL A y) = 1 :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- The second component of `(1, y)` is `y`. -/
@[simp]
theorem map_snd_inrGL (y : GL n B) :
    GeneralLinearGroup.map (RingHom.snd A B) (inrGL A y) = y :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- **An invertible matrix over `A × B` is the product of its two components**, each extended by
the identity. -/
theorem inlGL_map_fst_mul_inrGL_map_snd (g : GL n (A × B)) :
    inlGL B (GeneralLinearGroup.map (RingHom.fst A B) g) *
      inrGL A (GeneralLinearGroup.map (RingHom.snd A B) g) = g := by
  rw [inlGL_mul_inrGL, MulEquiv.symm_apply_eq]
  ext <;> simp

end CommRing

section UpperUnitriangular

variable {n : Type*} [Fintype n] [LinearOrder n] {A B : Type*} [Ring A] [Ring B]

/-- `(x, 1)` is upper unitriangular exactly when `x` is. -/
@[simp high]
theorem inlGL_mem_upperUnitriangularGroup_iff {x : GL n A} :
    inlGL B x ∈ upperUnitriangularGroup n (A × B) ↔ x ∈ upperUnitriangularGroup n A := by
  simp only [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_iff, inlGL_apply]
  refine and_congr (forall₃_congr fun i j hij ↦ ?_) (forall_congr' fun i ↦ ?_)
  · simp [one_apply_ne hij.ne']
  · simp

/-- `(1, y)` is upper unitriangular exactly when `y` is. -/
@[simp high]
theorem inrGL_mem_upperUnitriangularGroup_iff {y : GL n B} :
    inrGL A y ∈ upperUnitriangularGroup n (A × B) ↔ y ∈ upperUnitriangularGroup n B := by
  simp only [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_iff, inrGL_apply]
  refine and_congr (forall₃_congr fun i j hij ↦ ?_) (forall_congr' fun i ↦ ?_)
  · simp [one_apply_ne hij.ne']
  · simp

end UpperUnitriangular

end TauCeti
