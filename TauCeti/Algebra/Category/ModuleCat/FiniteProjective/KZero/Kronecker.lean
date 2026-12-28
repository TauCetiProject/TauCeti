/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CommRing
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Idempotent
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Ring
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Idempotents

/-!
# Products in `K₀` of a commutative ring through Kronecker products

Let `R` be a commutative ring. The tensor product makes the split `K₀` of finitely generated
projective `R`-modules a ring, and `TauCeti.KZero.splitK0Equiv` identifies it with `KZero R`, whose
classes are presented by idempotent matrices. In terms of idempotent matrices the product is the
Kronecker product, `[e] * [f] = [e ⊗ₖ f]`, because the column range of `e ⊗ₖ f` is the tensor
product of the column ranges of `e` and `f`.

## Main results

* `TauCeti.KZero.splitK0Equiv_toKZero_mk`: the class of an idempotent matrix `e`, read through left
  modules, is the class of any module isomorphic to the column range of `e`.
* `TauCeti.KZero.splitK0Equiv_toKZero_mk_one`: the class of an identity matrix is its size.
* `TauCeti.KZero.splitK0Equiv_toKZero_mk_kronecker`: the class of a Kronecker product of idempotent
  matrices is the product of their classes.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter II, §2.
-/

public section

noncomputable section

open CategoryTheory Matrix
open scoped Kronecker

namespace TauCeti.KZero

universe u

variable {R : Type u} [CommRing R]

/-- The column range of a square matrix over a commutative ring, as a left module, is the same
additive group as its column range as a right module. -/
private def rangeMulVecLinSemilinearEquiv {ι : Type*} [Fintype ι] (e : Matrix ι ι R) :
    letI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
    letI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
    LinearMap.range e.mulVecLin ≃ₛₗ[(RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)]
      LinearMap.range (e.mulVecBilin R Rᵐᵒᵖ) :=
  letI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  letI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
  { toFun x := ⟨x.val, by obtain ⟨y, hy⟩ := x.property; exact ⟨y, by simpa using hy⟩⟩
    invFun x := ⟨x.val, by obtain ⟨y, hy⟩ := x.property; exact ⟨y, by simpa using hy⟩⟩
    map_add' _ _ := rfl
    map_smul' _ _ := Subtype.ext (funext fun _ ↦ mul_comm _ _)
    left_inv _ := rfl
    right_inv _ := rfl }

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Read through left modules, the class of an idempotent matrix `e` over a commutative ring is the
class of any module isomorphic to the column range of `e`. -/
theorem splitK0Equiv_toKZero_mk {ι : Type*} [Fintype ι] {e : Matrix ι ι R}
    (he : IsIdempotentElem e) (P : (finiteProjectiveModules R).FullSubcategory)
    (θ : P.obj ≃ₗ[R] LinearMap.range e.mulVecLin) :
    splitK0Equiv R (IdempotentMonoid.toKZero R (.mk e he)) = SplitK0.of.{u} P := by
  rw [← AddEquiv.eq_symm_apply, splitK0Equiv_symm_of, ← IdempotentMonoid.kZeroEquiv_of]
  exact IdempotentMonoid.kZeroEquiv_of_mk he _
    ((((eqToIso (finiteProjectiveRightEquivalence_functor_obj_obj R P)).toLinearEquiv.trans
      ((RingEquiv.toOpposite R).symm.restrictScalarsSemilinearEquiv P.obj)).trans θ).trans
        (rangeMulVecLinSemilinearEquiv e))

/-- Read through left modules, the class of an identity matrix is its size. -/
theorem splitK0Equiv_toKZero_mk_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    splitK0Equiv R (IdempotentMonoid.toKZero R (.mk (1 : Matrix ι ι R) .one)) =
      Fintype.card ι := by
  have h := IdempotentMonoid.kZeroEquiv_of_mk_one (R := R) (Fintype.card ι)
  rw [IdempotentMonoid.kZeroEquiv_of] at h
  rw [← IdempotentMonoid.mk_submatrix_equiv _ _ (Fintype.equivFin ι).symm]
  simp only [submatrix_one_equiv]
  rw [h, map_nsmul, splitK0Equiv_of_finiteProjectiveModulesRegular,
    FiniteProjectiveModules.splitK0_of_finiteProjectiveModulesRegular, nsmul_one]

/-- `TauCeti.KZero.splitK0Equiv_toKZero_mk_kronecker` for index types in the universe of `R`. -/
private theorem splitK0Equiv_toKZero_mk_kronecker_aux {ι κ : Type u} [Fintype ι] [Fintype κ]
    {e : Matrix ι ι R} {f : Matrix κ κ R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    splitK0Equiv R (IdempotentMonoid.toKZero R (.mk (e ⊗ₖ f) (he.matrix_kronecker hf))) =
      splitK0Equiv R (IdempotentMonoid.toKZero R (.mk e he)) *
        splitK0Equiv R (IdempotentMonoid.toKZero R (.mk f hf)) := by
  have := he.projective_range_mulVecLin
  have := hf.projective_range_mulVecLin
  rw [splitK0Equiv_toKZero_mk he (FiniteProjectiveModules.of R (LinearMap.range e.mulVecLin))
      (.refl _ _),
    splitK0Equiv_toKZero_mk hf (FiniteProjectiveModules.of R (LinearMap.range f.mulVecLin))
      (.refl _ _),
    ← FiniteProjectiveModules.splitK0_of_tensorProduct]
  exact splitK0Equiv_toKZero_mk _ _ (rangeMulVecLinKroneckerEquiv he hf)

/-- **Kronecker products are products in `K₀`.** Over a commutative ring, the class of the Kronecker
product of two idempotent matrices is the product of their classes. -/
theorem splitK0Equiv_toKZero_mk_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : Matrix ι ι R} {f : Matrix κ κ R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    splitK0Equiv R (IdempotentMonoid.toKZero R (.mk (e ⊗ₖ f) (he.matrix_kronecker hf))) =
      splitK0Equiv R (IdempotentMonoid.toKZero R (.mk e he)) *
        splitK0Equiv R (IdempotentMonoid.toKZero R (.mk f hf)) := by
  let σ : ULift.{u} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  let τ : ULift.{u} (Fin (Fintype.card κ)) ≃ κ := Equiv.ulift.trans (Fintype.equivFin κ).symm
  rw [← IdempotentMonoid.mk_submatrix_equiv e he σ, ← IdempotentMonoid.mk_submatrix_equiv f hf τ,
    ← splitK0Equiv_toKZero_mk_kronecker_aux,
    ← IdempotentMonoid.mk_submatrix_equiv _ (he.matrix_kronecker hf) (σ.prodCongr τ)]
  -- Both sides are the class of the matrix with entries `e (σ i) (σ j) * f (τ k) (τ l)`.
  congr 2

end TauCeti.KZero
