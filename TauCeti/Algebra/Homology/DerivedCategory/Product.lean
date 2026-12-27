/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import TauCeti.Algebra.Homology.HomotopyCategory.Product
import TauCeti.Algebra.Homology.ShortComplex.Limit
import TauCeti.CategoryTheory.Localization.Coproducts

/-!
# Products in the derived category

Let `C` be an abelian category in which products indexed by `J` exist and are exact. Then the
localization functor `DerivedCategory.Q` from cochain complexes to the derived category preserves
these products: a product in `D(C)` is represented by the degreewise product of complexes. Hence
`D(C)` has the products indexed by `J`, and the functors `DerivedCategory.singleFunctor C n`
placing an object in degree `n` and the homology functors `DerivedCategory.homologyFunctor C n`
preserve them.

The derived category is the localization of the homotopy category at the quasi-isomorphisms, which
have a calculus of left fractions and are stable under exact products
(`TauCeti.Algebra.Homology.HomotopyCategory.Product`). So the general theorem on products in such a
localization (`CategoryTheory.Localization.preservesProductsOfShape_of_hasLeftCalculusOfFractions`)
applies.

This is the input for the fact that `Ext` commutes with products in its second variable, see
`TauCeti.Algebra.Homology.DerivedCategory.Ext.Product`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w' w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

variable {J : Type w'} [HasLimitsOfShape (Discrete J) C] [HasExactLimitsOfShape (Discrete J) C]

/-- If products indexed by `J` are exact in `C`, the localization functor `Qh` from the homotopy
category to the derived category preserves them. -/
instance : PreservesLimitsOfShape (Discrete J)
    (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C) :=
  Localization.preservesProductsOfShape_of_hasLeftCalculusOfFractions Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) J

/-- **The derived category has the products of complexes.** If products indexed by `J` are
exact in `C`, the localization functor `Q` from complexes to the derived category preserves
them. -/
instance : PreservesLimitsOfShape (Discrete J) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
  preservesLimitsOfShape_of_natIso (quotientCompQhIso C)

/-- The derived category has the products which exist in `C`, when they are exact. -/
instance : HasLimitsOfShape (Discrete J) (DerivedCategory C) :=
  Localization.hasProductsOfShape_of_hasLeftCalculusOfFractions
    (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C)
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) J

/-- The functor placing an object of `C` in degree `n` preserves the products of `C`, when they
are exact. -/
instance (n : ℤ) : PreservesLimitsOfShape (Discrete J) (singleFunctor C n) :=
  preservesLimitsOfShape_of_natIso (singleFunctorIsoCompQ C n).symm

/-- When products indexed by `J` are exact in `C`, the homology functors of the derived category
preserve them. This instance and its proof are the dual of the instance in
`TauCeti.Algebra.Homology.DerivedCategory.Coproduct` that the homology functors preserve exact
coproducts. -/
instance (n : ℤ) : PreservesLimitsOfShape (Discrete J) (homologyFunctor C n) where
  preservesLimit {G} := by
    -- represent the diagram by complexes, and compute its product degreewise
    let K : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ Q.objPreimage (G.obj ⟨j⟩)
    let e : K ⋙ Q ≅ G := Discrete.natIso fun j ↦ Q.objObjPreimageIso (G.obj j)
    have : PreservesLimitsOfShape (Discrete J) (Q ⋙ homologyFunctor C n) :=
      preservesLimitsOfShape_of_natIso (homologyFunctorFactors C n).symm
    have : PreservesLimit (K ⋙ Q) (homologyFunctor C n) :=
      preservesLimit_of_preserves_limit_cone (isLimitOfPreserves Q (limit.isLimit K))
        (isLimitOfPreserves (Q ⋙ homologyFunctor C n) (limit.isLimit K))
    exact preservesLimit_of_iso_diagram _ e

end DerivedCategory
