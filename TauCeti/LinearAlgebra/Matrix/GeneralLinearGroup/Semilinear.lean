/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap

/-!
# Semilinear automorphisms and twisted conjugacy classes of invertible matrices

Let `σ` be an automorphism of a commutative ring `R` and let `Φ` be a `σ`-semilinear automorphism
of an `R`-module `V` with a finite basis `e`. The matrix `A = e.toMatrix (Φ ∘ e)` of `Φ` is
invertible (`LinearEquiv.toMatrixGLₛₗ`). A linear equivalence `g : V ≃ₗ[R] W` with matrix `G`
carries `Φ` to a semilinear automorphism `Ψ` of `W` with matrix `B` exactly when
`G A σ(G)⁻¹ = B`. So pairs `(V, Φ)` with `V` free of rank `n` are classified up to isomorphism by
the `σ`-twisted conjugacy classes of `GL_n(R)`, a change of basis replacing `A` by a
`σ`-conjugate. Every invertible matrix `b` occurs, as the matrix of `x ↦ b σ(x)` on the
coordinate space (`Matrix.GeneralLinearGroup.mulVecSemilinearEquiv`).

For `R` the completion of the maximal unramified extension of a nonarchimedean local field and
`σ` its Frobenius, the pairs `(V, Φ)` are the isocrystals and the twisted conjugacy classes form
Kottwitz's set `B(GL_n)`.

## Main definitions

* `LinearEquiv.toMatrixGLₛₗ`: the invertible matrix of a semilinear automorphism in a basis.
* `Matrix.GeneralLinearGroup.mulVecSemilinearEquiv`: the semilinear automorphism `x ↦ b σ(x)` of
  the coordinate space.
* `LinearEquiv.intertwiningEquivGL`: the linear equivalences carrying `Φ` to `Ψ` correspond to the
  invertible matrices `G` with `G A σ(G)⁻¹ = B`.

## Main results

* `Matrix.GeneralLinearGroup.exists_forall_apply_mulVecSemilinear_eq_iff_mk_eq`: for an arbitrary
  endomorphism `σ`, the maps `x ↦ b σ(x)` and `x ↦ c σ(x)` are isomorphic exactly when `b` and `c`
  are `σ`-conjugate.
* `LinearEquiv.forall_apply_eq_iff_toMatrixGL_mul_mul_inv_eq`: the criterion `G A σ(G)⁻¹ = B`.
* `LinearEquiv.exists_forall_apply_eq_iff_mk_toMatrixGLₛₗ_eq`: `Φ` and `Ψ` are isomorphic exactly
  when their matrices are `σ`-conjugate.
* `LinearEquiv.mk_toMatrixGLₛₗ_eq_mk`: the twisted conjugacy class of the matrix of `Φ` does not
  depend on the basis.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220.
-/

public section

open Module MonoidHom
open scoped MatrixGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace LinearEquiv

section CommSemiring

variable {R V : Type*} [CommSemiring R] {σ σ' : R →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ] [AddCommMonoid V] [Module R V]

/-- The invertible matrix of a `σ`-semilinear automorphism `Φ` in the basis `e`. Its `i`-th column
holds the coordinates of `Φ (e i)`, so `Φ` acts on coordinates by `σ` followed by this matrix. -/
noncomputable def toMatrixGLₛₗ (Φ : V ≃ₛₗ[σ] V) (e : Basis ι R V) : GL ι R :=
  (LinearEquiv.refl R V).toMatrixGL (e.mapₛₗ Φ) e

/-- The matrix of `Φ` in the basis `e` is `e.toMatrix (Φ ∘ e)`. -/
@[simp]
theorem coe_toMatrixGLₛₗ (Φ : V ≃ₛₗ[σ] V) (e : Basis ι R V) :
    (Φ.toMatrixGLₛₗ e : Matrix ι ι R) = e.toMatrix (Φ ∘ e) := by
  ext i j
  simp [toMatrixGLₛₗ, LinearMap.toMatrix_apply, Basis.toMatrix_apply]

open Matrix in
/-- A semilinear automorphism `Φ` acts on the coordinates in the basis `e` by applying `σ` and then
multiplying by the matrix of `Φ`. -/
theorem toMatrixGLₛₗ_mulVec_repr (Φ : V ≃ₛₗ[σ] V) (e : Basis ι R V) (x : V) :
    (Φ.toMatrixGLₛₗ e : Matrix ι ι R) *ᵥ (σ ∘ e.repr x) = e.repr (Φ x) := by
  ext i
  rw [coe_toMatrixGLₛₗ]
  exact (LinearMap.repr_apply_eq_sum_toMatrix (Φ := Φ.toLinearMap) x i).symm

end CommSemiring

section CommRing

variable {R V W : Type*} [CommRing R] {σ σ' : R →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Let `Φ` and `Ψ` be `σ`-semilinear automorphisms with matrices `A` and `B`. A linear equivalence
`g` with matrix `G` satisfies `g ∘ Φ = Ψ ∘ g` exactly when `G A σ(G)⁻¹ = B`. -/
theorem forall_apply_eq_iff_toMatrixGL_mul_mul_inv_eq {Φ : V ≃ₛₗ[σ] V} {Ψ : W ≃ₛₗ[σ] W}
    (e : Basis ι R V) (f : Basis ι R W) (g : V ≃ₗ[R] W) :
    (∀ x, g (Φ x) = Ψ (g x)) ↔
      g.toMatrixGL e f * Φ.toMatrixGLₛₗ e *
        (Matrix.GeneralLinearGroup.map σ (g.toMatrixGL e f))⁻¹ = Ψ.toMatrixGLₛₗ f := by
  rw [mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, Units.val_mul, coe_toMatrixGLₛₗ,
    coe_toMatrixGLₛₗ, Matrix.GeneralLinearGroup.val_map_apply, coe_toMatrixGL]
  exact LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq (Φ := Φ.toLinearMap)
    (Ψ := Ψ.toLinearMap) g.toLinearMap

/-- The linear equivalences carrying a semilinear automorphism `Φ` with matrix `A` to a semilinear
automorphism `Ψ` with matrix `B` correspond to the invertible matrices `G` with
`G A σ(G)⁻¹ = B`. -/
noncomputable def intertwiningEquivGL (Φ : V ≃ₛₗ[σ] V) (Ψ : W ≃ₛₗ[σ] W) (e : Basis ι R V)
    (f : Basis ι R W) :
    {g : V ≃ₗ[R] W // ∀ x, g (Φ x) = Ψ (g x)} ≃
      {G : GL ι R // G * Φ.toMatrixGLₛₗ e * (Matrix.GeneralLinearGroup.map σ G)⁻¹ =
        Ψ.toMatrixGLₛₗ f} :=
  (toMatrixGLEquiv e f).subtypeEquiv fun g ↦ by
    rw [toMatrixGLEquiv_apply, forall_apply_eq_iff_toMatrixGL_mul_mul_inv_eq e f g]

@[simp]
theorem coe_intertwiningEquivGL_apply {Φ : V ≃ₛₗ[σ] V} {Ψ : W ≃ₛₗ[σ] W} (e : Basis ι R V)
    (f : Basis ι R W) (g : {g : V ≃ₗ[R] W // ∀ x, g (Φ x) = Ψ (g x)}) :
    (intertwiningEquivGL Φ Ψ e f g : GL ι R) = g.val.toMatrixGL e f :=
  toMatrixGLEquiv_apply e f g.val

@[simp]
theorem coe_intertwiningEquivGL_symm_apply {Φ : V ≃ₛₗ[σ] V} {Ψ : W ≃ₛₗ[σ] W} (e : Basis ι R V)
    (f : Basis ι R W) (G : {G : GL ι R // G * Φ.toMatrixGLₛₗ e *
      (Matrix.GeneralLinearGroup.map σ G)⁻¹ = Ψ.toMatrixGLₛₗ f}) :
    ((intertwiningEquivGL Φ Ψ e f).symm G : V ≃ₗ[R] W) = (toMatrixGLEquiv e f).symm G.val :=
  (rfl)

/-- Two semilinear automorphisms are isomorphic exactly when their matrices are `σ`-conjugate. -/
theorem exists_forall_apply_eq_iff_mk_toMatrixGLₛₗ_eq {Φ : V ≃ₛₗ[σ] V} {Ψ : W ≃ₛₗ[σ] W}
    (e : Basis ι R V) (f : Basis ι R W) :
    (∃ g : V ≃ₗ[R] W, ∀ x, g (Φ x) = Ψ (g x)) ↔
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map σ) (Φ.toMatrixGLₛₗ e) =
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map σ) (Ψ.toMatrixGLₛₗ f) := by
  rw [eq_comm, TwistedConjClasses.mk_eq_mk_iff, ← (toMatrixGLEquiv e f).exists_congr_right]
  simp only [toMatrixGLEquiv_apply, forall_apply_eq_iff_toMatrixGL_mul_mul_inv_eq e f]

/-- The `σ`-conjugacy class of the matrix of a semilinear automorphism does not depend on the
basis. -/
theorem mk_toMatrixGLₛₗ_eq_mk (Φ : V ≃ₛₗ[σ] V) (e e' : Basis ι R V) :
    TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map σ) (Φ.toMatrixGLₛₗ e) =
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map σ) (Φ.toMatrixGLₛₗ e') :=
  (exists_forall_apply_eq_iff_mk_toMatrixGLₛₗ_eq e e').1 ⟨.refl R V, fun _ ↦ rfl⟩

end CommRing

end LinearEquiv

namespace Matrix.GeneralLinearGroup

/-- For an endomorphism `σ`, not necessarily bijective, the maps `x ↦ b σ(x)` and `x ↦ c σ(x)`
defined by invertible matrices `b` and `c` are isomorphic exactly when `b` and `c` are
`σ`-conjugate. -/
theorem exists_forall_apply_mulVecSemilinear_eq_iff_mk_eq {R : Type*} [CommRing R] {σ : R →+* R}
    {b c : GL ι R} :
    (∃ g : (ι → R) ≃ₗ[R] (ι → R), ∀ x, g ((b : Matrix ι ι R).mulVecSemilinear σ x) =
        (c : Matrix ι ι R).mulVecSemilinear σ (g x)) ↔
      TwistedConjClasses.mk (map σ) b = TwistedConjClasses.mk (map σ) c := by
  let e := Pi.basisFun R ι
  rw [eq_comm, TwistedConjClasses.mk_eq_mk_iff,
    ← (LinearEquiv.toMatrixGLEquiv e e).exists_congr_right]
  refine exists_congr fun g ↦ ?_
  rw [LinearEquiv.toMatrixGLEquiv_apply, mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul,
    Units.val_mul, val_map_apply, LinearEquiv.coe_toMatrixGL]
  simpa only [e, toMatrix_basisFun_mulVecSemilinear, LinearEquiv.coe_toLinearMap] using
    LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq (e := e) (f := e)
      (Φ := (b : Matrix ι ι R).mulVecSemilinear σ) (Ψ := (c : Matrix ι ι R).mulVecSemilinear σ)
      g.toLinearMap

variable {R : Type*} [CommSemiring R] (σ : R →+* R) {σ' : R →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]

/-- The `σ`-semilinear automorphism `x ↦ b σ(x)` of the coordinate space defined by an invertible
matrix `b`. Its inverse is `y ↦ σ⁻¹(b⁻¹ y)`. -/
def mulVecSemilinearEquiv (b : GL ι R) : (ι → R) ≃ₛₗ[σ] (ι → R) where
  __ := (b : Matrix ι ι R).mulVecSemilinear σ
  invFun y := σ' ∘ ((b⁻¹ : GL ι R).val *ᵥ y)
  left_inv x := by
    ext i
    simp
  right_inv y := by
    have h : σ ∘ σ' ∘ ((b⁻¹ : GL ι R).val *ᵥ y) = (b⁻¹ : GL ι R).val *ᵥ y :=
      funext fun _ ↦ RingHomInvPair.comp_apply_eq₂
    refine (mulVecSemilinear_apply σ _ _).trans ?_
    rw [h, mulVec_mulVec, b.mul_inv, one_mulVec]

@[simp]
theorem mulVecSemilinearEquiv_apply (b : GL ι R) (x : ι → R) :
    mulVecSemilinearEquiv σ b x = (b : Matrix ι ι R) *ᵥ (σ ∘ x) :=
  mulVecSemilinear_apply σ _ x

@[simp]
theorem mulVecSemilinearEquiv_symm_apply (b : GL ι R) (y : ι → R) :
    (mulVecSemilinearEquiv σ b).symm y = σ' ∘ ((b⁻¹ : GL ι R).val *ᵥ y) :=
  (rfl)

@[simp]
theorem toLinearMap_mulVecSemilinearEquiv (b : GL ι R) :
    (mulVecSemilinearEquiv σ b).toLinearMap = (b : Matrix ι ι R).mulVecSemilinear σ :=
  (rfl)

/-- The matrix of `x ↦ b σ(x)` in the standard basis is `b`. -/
@[simp]
theorem toMatrixGLₛₗ_mulVecSemilinearEquiv (b : GL ι R) :
    (mulVecSemilinearEquiv σ b).toMatrixGLₛₗ (Pi.basisFun R ι) = b :=
  Units.ext <| (LinearEquiv.coe_toMatrixGLₛₗ _ _).trans <|
    toMatrix_basisFun_mulVecSemilinear σ (b : Matrix ι ι R)

/-- The semilinear automorphism with matrix `b` in the standard basis is `x ↦ b σ(x)`. -/
@[simp]
theorem mulVecSemilinearEquiv_toMatrixGLₛₗ (Φ : (ι → R) ≃ₛₗ[σ] (ι → R)) :
    mulVecSemilinearEquiv σ (Φ.toMatrixGLₛₗ (Pi.basisFun R ι)) = Φ :=
  LinearEquiv.ext fun x ↦ by
    have h (y : ι → R) : ((Pi.basisFun R ι).repr y : ι → R) = y :=
      funext (Pi.basisFun_repr R ι y)
    simpa only [mulVecSemilinearEquiv_apply, h] using
      Φ.toMatrixGLₛₗ_mulVec_repr (Pi.basisFun R ι) x

end Matrix.GeneralLinearGroup
