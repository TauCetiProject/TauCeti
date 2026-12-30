/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.MonObj
public import TauCeti.CategoryTheory.GradedObject.Twisted.Basic

/-!
# Monoid objects in cocycle-twisted graded objects from homogeneous data

Let `c` be a normalized `3`-cocycle on an additive monoid `I` with values in `Rˣ`, and `C` an
`R`-linear monoidal category. The category `TauCeti.TwistedGradedObject c C` has the tensor product
and unitors of graded objects, and its associator acts on the summand `(X i ⊗ X j) ⊗ X k` as
`c.ω i j k` times the associator of `C`. A monoid object structure on a graded object `X` is
therefore given by a unit `𝟙_ C ⟶ X 0` and homogeneous multiplications
`mul i j : X i ⊗ X j ⟶ X (i + j)` satisfying the graded unit laws and the *twisted* associativity
law
`(mul i j ▷ X k) ≫ mul (i + j) k = c.ω i j k • ((α_ _ _ _).hom ≫ (X i ◁ mul j k) ≫ mul i (j + k))`,
up to the identification of the degrees `i + (j + k) = i + j + k`.

This is how algebra objects of pointed categories `Vec^ω_G` are described: for instance the
algebra `⊕_{h ∈ H} δ_h` attached to a subgroup `H` and a two-cochain `ψ` trivializing the
restriction of `ω` to `H` multiplies `δ_g ⊗ δ_h ⟶ δ_{gh}` by `ψ(g, h)`, and the twisted
associativity law is the trivialization equation for `ψ`.

## Main declarations

* `TauCeti.TwistedGradedObject.monObjOfHomogeneous`: the monoid object structure on a graded
  object of `TwistedGradedObject c C` defined by homogeneous data satisfying the graded unit laws
  and the twisted associativity law. Its unit and multiplication are
  `CategoryTheory.GradedObject.Monoidal.oneOfDegreeZero` and
  `CategoryTheory.GradedObject.Monoidal.mulOfHomogeneous`
  (`TauCeti.TwistedGradedObject.one_monObjOfHomogeneous`,
  `TauCeti.TwistedGradedObject.mul_monObjOfHomogeneous`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 9.7.2
* `TauCeti/CategoryTheory/GradedObject/MonObj.lean`, the untwisted version
  (`CategoryTheory.GradedObject.monObjOfHomogeneous`), whose proof is followed here with the
  scalars of the associator pulled out.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj
open CategoryTheory.GradedObject

namespace TauCeti.TwistedGradedObject

variable {I : Type*} [AddMonoid I] {R : Type*} [CommSemiring R]
  {c : GradedObject.TwistingCocycle I R} {C : Type*} [Category* C]
  [MonoidalCategory C] [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

variable (c) (X : GradedObject I C) (one : 𝟙_ C ⟶ X 0) (mul : ∀ i j, X i ⊗ X j ⟶ X (i + j))
  (one_mul : ∀ n, (one ▷ X n) ≫ mul 0 n = (λ_ (X n)).hom ≫ eqToHom (congrArg X (zero_add n).symm))
  (mul_one : ∀ n, (X n ◁ one) ≫ mul n 0 = (ρ_ (X n)).hom ≫ eqToHom (congrArg X (add_zero n).symm))
  (mul_assoc : ∀ i j k, (mul i j ▷ X k) ≫ mul (i + j) k =
    (c.ω i j k : R) • ((α_ _ _ _).hom ≫ (X i ◁ mul j k) ≫ mul i (j + k) ≫
      eqToHom (congrArg X (add_assoc i j k).symm)))

/-- The monoid object structure on a graded object `X` of `TwistedGradedObject c C` given by a unit
`one : 𝟙_ C ⟶ X 0` and homogeneous multiplications `mul i j : X i ⊗ X j ⟶ X (i + j)` satisfying
the graded unit laws and the associativity law twisted by `c`: multiplying first in the
degrees `i` and `j` is `c.ω i j k` times multiplying first in the degrees `j` and `k`. The degrees
are identified along `0 + n = n`, `n + 0 = n` and `i + (j + k) = i + j + k`. -/
abbrev monObjOfHomogeneous : MonObj (C := TwistedGradedObject c C) X where
  one := Monoidal.oneOfDegreeZero X one
  mul := Monoidal.mulOfHomogeneous X mul
  one_mul := by
    -- The unitors and whiskerings of `TwistedGradedObject c C` are those of graded objects
    -- (`TwistedGradedObject.leftUnitor_eq`, `TwistedGradedObject.whiskerRight_eq`).
    change Monoidal.tensorHom (Monoidal.oneOfDegreeZero X one) (𝟙 X) ≫
      Monoidal.mulOfHomogeneous X mul = (Monoidal.leftUnitor X).hom
    rw [← cancel_epi (Monoidal.leftUnitor X).inv, Iso.inv_hom_id]
    ext n
    simp [Monoidal.leftUnitor_inv_apply, reassoc_of% one_mul n]
  mul_one := by
    -- As for `one_mul`, by `TwistedGradedObject.rightUnitor_eq` and
    -- `TwistedGradedObject.whiskerLeft_eq`.
    change Monoidal.tensorHom (𝟙 X) (Monoidal.oneOfDegreeZero X one) ≫
      Monoidal.mulOfHomogeneous X mul = (Monoidal.rightUnitor X).hom
    rw [← cancel_epi (Monoidal.rightUnitor X).inv, Iso.inv_hom_id]
    ext n
    simp [Monoidal.rightUnitor_inv_apply, reassoc_of% mul_one n]
  mul_assoc := by
    -- Whiskering in `TwistedGradedObject c C` is `Monoidal.tensorHom`
    -- (`TwistedGradedObject.whiskerLeft_eq`, `TwistedGradedObject.whiskerRight_eq`), and its
    -- associator is `Monoidal.twistedAssociator c.ω` (`TwistedGradedObject.associator_eq`).
    change Monoidal.tensorHom (Monoidal.mulOfHomogeneous X mul) (𝟙 X) ≫
        Monoidal.mulOfHomogeneous X mul =
      (Monoidal.twistedAssociator c.ω X X X).hom ≫
        Monoidal.tensorHom (𝟙 X) (Monoidal.mulOfHomogeneous X mul) ≫
          Monoidal.mulOfHomogeneous X mul
    ext n i j k h
    simp only [categoryOfGradedObjects_comp]
    rw [Monoidal.ιTensorObj₃'_twistedAssociator_hom_assoc c.ω X X X,
      Monoidal.ιTensorObj₃'_eq X X X i j k n h (i + j) rfl,
      Monoidal.ιTensorObj₃_eq X X X i j k n h (j + k) rfl]
    simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, reassoc_of% mul_assoc i j k]

/-- The multiplication of the monoid object defined by homogeneous data is assembled from the
homogeneous multiplications. -/
@[simp]
lemma mul_monObjOfHomogeneous :
    MonObj.mul (self := monObjOfHomogeneous c X one mul one_mul mul_one mul_assoc) =
      Monoidal.mulOfHomogeneous X mul :=
  rfl

/-- The unit of the monoid object defined by homogeneous data is the given unit in degree zero. -/
@[simp]
lemma one_monObjOfHomogeneous :
    MonObj.one (self := monObjOfHomogeneous c X one mul one_mul mul_one mul_assoc) =
      Monoidal.oneOfDegreeZero X one :=
  rfl

end TauCeti.TwistedGradedObject
