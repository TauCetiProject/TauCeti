/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Hom
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Matrix coordinates for whole graded Hom

For finite shifted-free modules, the whole Hom module is the full matrix module. A matrix is
homogeneous of degree `p` exactly when its `(j, i)` entry has degree `p + d i - e j`.
-/

public section

open CategoryTheory Module
open scoped DirectSum Kronecker

namespace TauCeti.GradedModuleCat

universe uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

variable {I J : Type uA} [Finite I] [Finite J] (d : I → ℤ) (e : J → ℤ)

/-- The canonical basis of a finite shifted-free module. -/
@[expose]
noncomputable def freeBasis : Basis I A (free 𝒜 d) :=
  letI := Fintype.ofFinite I
  (Pi.basisFun A I).map
    (DirectSum.linearEquivFunOnFintype A I (fun _ : I ↦ A)).symm

/-- The canonical basis vector is the homogeneous free generator. -/
@[simp]
theorem freeBasis_apply (i : I) : freeBasis (𝒜 := 𝒜) d i = freeGenerator i := by
  classical
  let _ := Fintype.ofFinite I
  rw [freeBasis, Basis.map_apply, Pi.basisFun_apply,
    DirectSum.linearEquivFunOnFintype_symm_single, freeGenerator_eq_lof]

/-- Canonical-basis coordinates are the direct-sum coordinates. -/
@[simp]
theorem freeBasis_repr_apply (x : free 𝒜 d) (i : I) :
    (freeBasis (𝒜 := 𝒜) d).repr x i = x i := by
  classical
  let _ := Fintype.ofFinite I
  simp [freeBasis, Basis.map_repr]

/-- Whole linear maps between finite shifted-free modules are matrices. Rows index the target
basis and columns index the source basis. -/
@[expose]
noncomputable def freeHomMatrixEquiv :
    (free 𝒜 d →ₗ[A] free 𝒜 e) ≃ₗ[A] Matrix J I A :=
  by
    classical
    letI := Fintype.ofFinite I
    exact LinearMap.toMatrix (freeBasis d) (freeBasis e)

/-- A matrix entry is the corresponding coordinate of the image of a homogeneous generator. -/
@[simp]
theorem freeHomMatrixEquiv_apply (f : free 𝒜 d →ₗ[A] free 𝒜 e) (j : J) (i : I) :
    freeHomMatrixEquiv d e f j i = f (freeGenerator i) j := by
  classical
  let _ := Fintype.ofFinite I
  rw [freeHomMatrixEquiv, LinearMap.toMatrix_apply, freeBasis_apply,
    freeBasis_repr_apply]

/-- Matrix degree formula for maps between finite shifted-free modules. -/
theorem isHomogeneous_free_iff_matrix (p : ℤ) (f : free 𝒜 d →ₗ[A] free 𝒜 e) :
    LinearMap.IsHomogeneous f (free 𝒜 d).grading.piece (free 𝒜 e).grading.piece p ↔
      ∀ j i, freeHomMatrixEquiv d e f j i ∈ 𝒜 (p + d i - e j) := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · intro hf j i
    have hi := hf.map_mem (freeGenerator_mem_free_piece (𝒜 := 𝒜) (d := d) i)
    rw [mem_free_piece_iff] at hi
    rw [freeHomMatrixEquiv_apply]
    have heq : d i + p - e j = p + d i - e j := by abel
    have hij := hi j
    rwa [heq] at hij
  · intro h
    let x : ∀ i, ((free 𝒜 e).shiftObj (-p)).grading.piece (d i) := fun i ↦
      ⟨f (freeGenerator i), (mem_shiftObj_piece_iff (free 𝒜 e) (-p) (d i) _).2 <| by
        rw [mem_free_piece_iff]
        intro j
        have hij := h j i
        rw [freeHomMatrixEquiv_apply] at hij
        have heq : p + d i - e j = d i - -p - e j := by abel
        rwa [heq] at hij⟩
    let g : free 𝒜 d ⟶ (free 𝒜 e).shiftObj (-p) := freeLift x
    have hgf : g.hom = f := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext_ring
      dsimp only [g]
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        ← freeGenerator_eq_lof (𝒜 := 𝒜) (d := d) i, freeLift_generator]
    rw [← hgf]
    simpa only [sub_neg_eq_add, zero_sub, zero_add] using
      (_root_.LinearMap.isHomogeneous_shiftObj_iff
        (M := free 𝒜 d) (N := free 𝒜 e) g.hom (-p) 0).1 g.isHomogeneous

/-- Degree-`p` whole-Hom elements between finite shifted-free modules are exactly finite matrices
whose `(j, i)` entry lies in `𝒜 (p + d i - e j)`. -/
theorem mem_gradedHom_free_piece_iff (p : ℤ) (f : free 𝒜 d →ₗ[A] free 𝒜 e) :
    f ∈ (gradedHom (free 𝒜 d) (free 𝒜 e)).grading.piece p ↔
      ∀ j i, freeHomMatrixEquiv d e f j i ∈ 𝒜 (p + d i - e j) := by
  classical
  let _ := Fintype.ofFinite I
  rw [mem_gradedHom_piece_iff, isHomogeneous_free_iff_matrix]

/-- Converting a finite matrix to a map and back returns the matrix. -/
@[simp]
theorem freeHomMatrixEquiv_apply_symm_apply (X : Matrix J I A) :
    freeHomMatrixEquiv (𝒜 := 𝒜) d e
        ((freeHomMatrixEquiv (𝒜 := 𝒜) d e).symm X) = X :=
  (freeHomMatrixEquiv (𝒜 := 𝒜) d e).apply_symm_apply X

/-- Converting a map to a finite matrix and back returns the map. -/
@[simp]
theorem freeHomMatrixEquiv_symm_apply_apply (f : free 𝒜 d →ₗ[A] free 𝒜 e) :
    (freeHomMatrixEquiv (𝒜 := 𝒜) d e).symm
        (freeHomMatrixEquiv (𝒜 := 𝒜) d e f) = f :=
  (freeHomMatrixEquiv (𝒜 := 𝒜) d e).symm_apply_apply f

/-- Composition of maps between finite shifted-free modules is matrix multiplication. -/
theorem freeHomMatrixEquiv_comp {K : Type uA} [Finite K] [Fintype J] (c : K → ℤ)
    (f : free 𝒜 d →ₗ[A] free 𝒜 e) (g : free 𝒜 e →ₗ[A] free 𝒜 c) :
    freeHomMatrixEquiv d c (g ∘ₗ f) =
      freeHomMatrixEquiv e c g * freeHomMatrixEquiv d e f := by
  classical
  let _ := Fintype.ofFinite I
  exact LinearMap.toMatrix_comp (freeBasis d) (freeBasis e) (freeBasis c) g f

/-- The unsigned tensor operation is the Kronecker product in canonical tensor-product bases. -/
theorem freeHomMatrix_tensor [Fintype I] [DecidableEq I]
    {I' J' : Type uA} [Fintype I'] [DecidableEq I'] [Finite J']
    (d' : I' → ℤ) (e' : J' → ℤ)
    (f : free 𝒜 d →ₗ[A] free 𝒜 e) (g : free 𝒜 d' →ₗ[A] free 𝒜 e') :
    LinearMap.toMatrix
        ((freeBasis d).tensorProduct (freeBasis d'))
        ((freeBasis e).tensorProduct (freeBasis e'))
        (TensorProduct.map f g) =
      LinearMap.toMatrix (freeBasis d) (freeBasis e) f ⊗ₖ
        LinearMap.toMatrix (freeBasis d') (freeBasis e') g := by
  classical
  let _ := Fintype.ofFinite J
  exact TensorProduct.toMatrix_map (freeBasis d) (freeBasis d')
    (freeBasis e) (freeBasis e') f g

section BaseChangeCoordinates

variable {B : Type uA} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

omit [Finite J] in
/-- On a canonical finite-free generator, the scalar-change comparison has the coordinate
formula `(b ⊗ f)(b' ⊗ eᵢ) = bb' ⊗ f(eᵢ)`. -/
@[simp]
theorem gradedHomBaseChangeLinearEquiv_apply_freeGenerator
    (b b' : B) (f : free 𝒜 d →ₗ[A] free 𝒜 e) (i : I) :
    gradedHomBaseChangeLinearEquiv hφ (free 𝒜 d) (free 𝒜 e) (b ⊗ₜ[A] f)
        (b' ⊗ₜ[A] freeGenerator i) =
      (b * b') ⊗ₜ[A] f (freeGenerator i) :=
  gradedHomBaseChangeIso_hom_tmul_apply_tmul hφ (free 𝒜 d) (free 𝒜 e)
    b b' f (freeGenerator i)

omit [Finite J] in
/-- The explicit preimage under finite-free Hom scalar change. Matrix coordinates for its
linear-map factor are provided by `freeHomMatrixEquiv`. -/
@[expose]
noncomputable def freeHomBaseChangePreimage
    (g : extendScalarsObj hφ (free 𝒜 d) →ₗ[B] extendScalarsObj hφ (free 𝒜 e)) :
    TensorProduct A B (free 𝒜 d →ₗ[A] free 𝒜 e) :=
  (gradedHomBaseChangeLinearEquiv hφ (free 𝒜 d) (free 𝒜 e)).symm g

omit [Finite J] in
/-- Applying scalar change to the finite-free preimage returns the original map. -/
@[simp]
theorem gradedHomBaseChangeLinearEquiv_freeHomBaseChangePreimage
    (g : extendScalarsObj hφ (free 𝒜 d) →ₗ[B] extendScalarsObj hφ (free 𝒜 e)) :
    gradedHomBaseChangeLinearEquiv hφ (free 𝒜 d) (free 𝒜 e)
        (freeHomBaseChangePreimage d e hφ g) = g :=
  (gradedHomBaseChangeLinearEquiv hφ (free 𝒜 d) (free 𝒜 e)).apply_symm_apply g

omit [Finite J] in
/-- Taking the finite-free preimage after scalar change returns the original tensor. -/
@[simp]
theorem freeHomBaseChangePreimage_gradedHomBaseChangeLinearEquiv
    (x : TensorProduct A B (free 𝒜 d →ₗ[A] free 𝒜 e)) :
    freeHomBaseChangePreimage d e hφ
        (gradedHomBaseChangeLinearEquiv hφ (free 𝒜 d) (free 𝒜 e) x) = x :=
  (gradedHomBaseChangeLinearEquiv hφ (free 𝒜 d) (free 𝒜 e)).symm_apply_apply x

end BaseChangeCoordinates

end TauCeti.GradedModuleCat
