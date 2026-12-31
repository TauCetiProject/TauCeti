/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Products of homological complexes

Mathlib's `Mathlib.Algebra.Homology.HomologicalComplexLimits` computes limits of homological
complexes degreewise, one shape at a time. This file records the consequence for all products of a
given size, `HomologicalComplex.hasProducts`: a category with products gives homological complexes
with products. Čech complexes with values in complexes are formed from such products.
-/

public section

open CategoryTheory Limits

universe w

namespace HomologicalComplex

/-- Homological complexes in a category with products have products, computed degreewise. -/
instance hasProducts {C : Type*} [Category* C] [HasZeroMorphisms C] [HasProducts.{w} C]
    {ι : Type*} (c : ComplexShape ι) : HasProducts.{w} (HomologicalComplex C c) where

end HomologicalComplex
