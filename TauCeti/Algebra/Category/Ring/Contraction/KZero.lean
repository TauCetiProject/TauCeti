/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Functor
public import TauCeti.Algebra.Category.Ring.Contraction.Basic

/-!
# `NK₀` and `LK₀` of a ring

If the finitely generated projective right modules over `R[X]`, or over `R[T;T⁻¹]`, are stably
free, then `NK₀(R)`, or `K₋₁(R) = LK₀(R)`, is zero, because the constants or the chart `X ↦ T`
already induce a surjection of `K₀`.

## Main results

* `TauCeti.subsingleton_nilPart_kZero_of_isStablyFree`: vanishing of `NK₀(R)`.
* `TauCeti.subsingleton_contraction_kZero_of_isStablyFree`: vanishing of `LK₀(R)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145 (2013),
  Chapter III, Section 4.
-/

public section

noncomputable section

open CategoryTheory RingCat

universe u

namespace TauCeti

/-- If every finitely generated projective right `R[X]`-module is stably free, then `NK₀(R)`
vanishes: `K₀(R)` already surjects onto `K₀(R[X])`. -/
theorem subsingleton_nilPart_kZero_of_isStablyFree (R : RingCat.{u})
    (h : ∀ P : FiniteProjectiveRight (Polynomial R),
      Module.IsStablyFree (Polynomial R)ᵐᵒᵖ P.obj) :
    Subsingleton (((nilPart _).obj KZero.functor.{u}).obj R) := by
  rw [Functor.subsingleton_nilPart_obj_iff, Functor.toPolynomial_app, KZero.functor_map,
    addMonoidAlgebraC_app]
  -- By definition, `KZero.functor.obj S` is `KZero S`, and `polynomialFunctor.obj R` is `R[X]`; the
  -- maps agree by `AddCommGrpCat.hom_ofHom` and `RingCat.hom_ofHom`. These do not rewrite here,
  -- because the domain and codomain are stated as values of the functors.
  exact KZero.map_surjective_of_isStablyFree (S := Polynomial R)
    AddMonoidAlgebra.singleZeroRingHom h

/-- If every finitely generated projective right `R[T;T⁻¹]`-module is stably free, then `LK₀(R)`
vanishes: `K₀(R[X])` already surjects onto `K₀(R[T;T⁻¹])`. -/
theorem subsingleton_contraction_kZero_of_isStablyFree (R : RingCat.{u})
    (h : ∀ P : FiniteProjectiveRight (LaurentPolynomial R),
      Module.IsStablyFree (LaurentPolynomial R)ᵐᵒᵖ P.obj) :
    Subsingleton (((contraction _).obj KZero.functor.{u}).obj R) := by
  refine Functor.subsingleton_contraction_obj_of_surjective _ _ ?_
  rw [Functor.whiskerRight_app, KZero.functor_map, addMonoidAlgebraMap_app]
  -- The same definitional identification as in `subsingleton_nilPart_kZero_of_isStablyFree`.
  exact KZero.map_surjective_of_isStablyFree
    (AddMonoidAlgebra.mapDomainRingHom R (Int.ofNatHom : ℕ →+ ℤ)) h

end TauCeti
