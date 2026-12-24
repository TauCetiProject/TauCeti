/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.EssentiallySmall
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.ConstantForms
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.SplitSimpleFamily
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.TensorDecomposition
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.GrothendieckGroup
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# The representation ring of `SL₂` in characteristic zero

Let `k` be a field of characteristic zero. The representation ring of `SL₂` is the Grothendieck ring
`TauCeti.SplitK0` of the category of finite-dimensional representations, with the product given by
the tensor product. This file proves that it is the polynomial ring `ℤ[X]`, where `X` is the class
of the linear forms, and that the class of the binary forms of degree `n` is the rescaled Chebyshev
polynomial of the second kind `Polynomial.Chebyshev.S ℤ n`, which satisfies
`S_(n+2) = X * S_(n+1) - S_n`.

The recursion is the Clebsch–Gordan rule `R_1 ⊗ R_(n+1) ≅ R_n ⊕ R_(n+2)`. The classes of the `R_n`
are a basis of the representation ring, because the binary forms are a split simple family, and the
polynomials `S_n` are a basis of `ℤ[X]`, because `S_n` is monic of degree `n`.

## Main definitions

* `TauCeti.SpecialLinear.representationRingEquiv`: the ring isomorphism from the representation ring
  of `SL₂` to `ℤ[X]`.

## Main results

* `TauCeti.SpecialLinear.representationRingEquiv_of_binaryForms`: it sends the class of the binary
  forms of degree `n` to `Polynomial.Chebyshev.S ℤ n`.

## References

* W. Fulton, J. Harris, *Representation Theory*, Sections 11.2 and 23.2.
-/

public section

open CategoryTheory Limits MonoidalCategory Polynomial

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k]

attribute [local instance] polynomialComodule

/-- The class of the binary forms of degree `n` in the representation ring. -/
private noncomputable abbrev binaryFormsClass (n : ℕ) :
    SplitK0.{u} (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) :=
  SplitK0.of (FGComoduleCat.of (binaryForms k n))

/-- The binary forms of degree zero are the trivial representation. -/
private theorem binaryFormsClass_zero : binaryFormsClass k 0 = 1 :=
  (SplitK0.of_congr (unitIsoConstantForms k)).symm

/-- The ring homomorphism from `ℤ[X]` which sends `X` to the class of the linear forms. -/
private noncomputable def classHom :
    ℤ[X] →ₐ[ℤ] SplitK0.{u} (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) :=
  aeval (binaryFormsClass k 1)

variable [CharZero k]

private theorem classHom_S (n : ℕ) : classHom k (Chebyshev.S ℤ n) = binaryFormsClass k n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero, Chebyshev.S_zero, map_one, binaryFormsClass_zero]
  | one => rw [Nat.cast_one, Chebyshev.S_one, classHom, aeval_X]
  | more n h0 h1 =>
    have hS : Chebyshev.S ℤ (n + 2 : ℕ) = X * Chebyshev.S ℤ (n + 1 : ℕ) - Chebyshev.S ℤ n := by
      push_cast
      exact Chebyshev.S_add_two ℤ n
    obtain ⟨e⟩ := nonempty_tensor_binaryForms_succ_iso_biprod k 0 n
    have h : binaryFormsClass k 1 * binaryFormsClass k (n + 1) =
        binaryFormsClass k 0 * binaryFormsClass k n + binaryFormsClass k (0 + 1 + (n + 1)) := by
      rw [SplitK0.of_mul_of, SplitK0.of_mul_of]
      exact (SplitK0.of_congr e).trans (SplitK0.of_biprod _ _)
    rw [binaryFormsClass_zero, one_mul, show 0 + 1 + (n + 1) = n + 2 by omega] at h
    rw [hS, map_sub, map_mul, h0, h1, classHom, aeval_X, h, add_sub_cancel_left]

private theorem classHom_bijective : Function.Bijective (classHom k) := by
  let e := (Chebyshev.chebyshevSBasis ℤ).equiv (isSplitSimpleFamily_binaryForms k).splitK0Basis
    (Equiv.refl ℕ)
  have h : (classHom k).toLinearMap = e.toLinearMap :=
    (Chebyshev.chebyshevSBasis ℤ).ext fun n ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply,
        IsSplitSimpleFamily.splitK0Basis_apply, Chebyshev.chebyshevSBasis_apply]
      exact classHom_S k n
  have h' : ⇑(classHom k) = e := congrArg DFunLike.coe h
  exact h' ▸ e.bijective

/-- **The representation ring of `SL₂`** over a field of characteristic zero is the polynomial ring
`ℤ[X]`. The class of the binary forms of degree `n` corresponds to the rescaled Chebyshev polynomial
`S_n` (`TauCeti.SpecialLinear.representationRingEquiv_of_binaryForms`). -/
noncomputable def representationRingEquiv :
    SplitK0.{u} (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) ≃+* ℤ[X] :=
  (RingEquiv.ofBijective (classHom k) (classHom_bijective k)).symm

/-- The class of the binary forms of degree `n` is the rescaled Chebyshev polynomial `S_n`. -/
@[simp]
theorem representationRingEquiv_of_binaryForms (n : ℕ) :
    representationRingEquiv k (SplitK0.of (FGComoduleCat.of (binaryForms k n))) =
      Chebyshev.S ℤ n :=
  (RingEquiv.symm_apply_eq _).mpr (classHom_S k n).symm

/-- The class of the linear forms is `X`. -/
theorem representationRingEquiv_of_binaryForms_one :
    representationRingEquiv k (SplitK0.of (FGComoduleCat.of (binaryForms k 1))) = X := by
  rw [representationRingEquiv_of_binaryForms, Nat.cast_one, Chebyshev.S_one]

end TauCeti.SpecialLinear
