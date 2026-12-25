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
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.PolynomialRing

/-!
# The representation ring of `SL₂` in characteristic zero

Let `k` be a field of characteristic zero. The representation ring of `SL₂` is the Grothendieck ring
`TauCeti.SplitK0` of the category of finite-dimensional representations, with the product given by
the tensor product. This file proves that it is the polynomial ring `ℤ[X]`, where `X` is the class
of the linear forms, and that the class of the binary forms of degree `n` is the rescaled Chebyshev
polynomial of the second kind `Polynomial.Chebyshev.S ℤ n`, which satisfies
`S_(n+2) = X * S_(n+1) - S_n`.

This is `TauCeti.IsSplitSimpleFamily.splitK0EquivPolynomial` for the binary forms `R_n`, which are a
split simple family and satisfy the Clebsch–Gordan rule `R_(n+1) ⊗ R_1 ≅ R_n ⊕ R_(n+2)`.

## Main definitions

* `TauCeti.SpecialLinear.representationRingEquiv`: the ring isomorphism from the representation ring
  of `SL₂` to `ℤ[X]`.

## Main results

* `TauCeti.SpecialLinear.representationRingEquiv_of_binaryForms`: it sends the class of the binary
  forms of degree `n` to `Polynomial.Chebyshev.S ℤ n`.
* `TauCeti.SpecialLinear.representationRingEquiv_symm_apply`: its inverse evaluates a polynomial at
  the class of the linear forms.

## References

* W. Fulton, J. Harris, *Representation Theory*, Sections 11.2 and 23.2.
-/

public section

open CategoryTheory Limits MonoidalCategory Polynomial

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance] polynomialComodule

/-- The Clebsch–Gordan rule for the tensor product with the linear forms. -/
private theorem nonempty_tensor_binaryForms_one_iso (n : ℕ) :
    Nonempty ((FGComoduleCat.of (binaryForms k (n + 1)) ⊗ FGComoduleCat.of (binaryForms k 1) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) ≅
      FGComoduleCat.of (binaryForms k n) ⊞ FGComoduleCat.of (binaryForms k (n + 2))) := by
  obtain ⟨e⟩ := nonempty_tensor_binaryForms_succ_iso_biprod k n 0
  -- The degree `n + 1 + (0 + 1)` in `e` is by definition `n + 2`.
  exact ⟨e ≪≫ biprod.mapIso (whiskerLeftIso _ (unitIsoConstantForms k).symm ≪≫ ρ_ _) (Iso.refl _)⟩

/-- **The representation ring of `SL₂`** over a field of characteristic zero is the polynomial ring
`ℤ[X]`. The class of the binary forms of degree `n` corresponds to the rescaled Chebyshev polynomial
`S_n` (`TauCeti.SpecialLinear.representationRingEquiv_of_binaryForms`). -/
noncomputable def representationRingEquiv :
    SplitK0.{u} (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) ≃+* ℤ[X] :=
  (isSplitSimpleFamily_binaryForms k).splitK0EquivPolynomial ⟨(unitIsoConstantForms k).symm⟩
    (nonempty_tensor_binaryForms_one_iso k)

/-- The class of the binary forms of degree `n` is the rescaled Chebyshev polynomial `S_n`. -/
@[simp]
theorem representationRingEquiv_of_binaryForms (n : ℕ) :
    representationRingEquiv k (SplitK0.of (FGComoduleCat.of (binaryForms k n))) =
      Chebyshev.S ℤ n :=
  IsSplitSimpleFamily.splitK0EquivPolynomial_of _ _ _ n

/-- The inverse isomorphism evaluates a polynomial at the class of the linear forms. -/
@[simp]
theorem representationRingEquiv_symm_apply (p : ℤ[X]) :
    (representationRingEquiv k).symm p =
      aeval (SplitK0.of (FGComoduleCat.of (binaryForms k 1)) :
        SplitK0.{u} (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))) p :=
  IsSplitSimpleFamily.splitK0EquivPolynomial_symm_apply _ _ _ p

end TauCeti.SpecialLinear
