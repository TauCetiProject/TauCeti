/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Products of homological complexes

Mathlib's `Mathlib.Algebra.Homology.HomologicalComplexLimits` computes limits of homological
complexes degreewise, one shape at a time. This file records the consequence for all products of a
given size, `HomologicalComplex.hasProducts`: a category with products gives homological complexes
with products, and the resulting extensionality principle `HomologicalComplex.piX_hom_ext` for maps
into a term of a product of complexes. Čech complexes with values in complexes are formed from such
products.
-/

public section

open CategoryTheory Limits

universe w

namespace HomologicalComplex

/-- Homological complexes in a category with products have products, computed degreewise. -/
instance hasProducts {C : Type*} [Category* C] [HasZeroMorphisms C] [HasProducts.{w} C]
    {ι : Type*} (c : ComplexShape ι) : HasProducts.{w} (HomologicalComplex C c) where

/-- If evaluation in degree `i` preserves a product of homological complexes, for instance if the
category has products of this size, a map into the term of degree `i` of this product is determined
by its composites with the projections to the terms of the factors. -/
lemma piX_hom_ext {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
    {J : Type*} (K : J → HomologicalComplex C c) [HasProduct K] {i : ι}
    [PreservesLimit (Discrete.functor K) (eval C c i)] {W : C}
    {f g : W ⟶ (∏ᶜ K).X i} (h : ∀ j, f ≫ (Pi.π K j).f i = g ≫ (Pi.π K j).f i) : f = g :=
  Fan.IsLimit.hom_ext (isLimitOfHasProductOfPreservesLimit (eval C c i) K) f g h

end HomologicalComplex
