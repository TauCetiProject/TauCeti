/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Relative dimension of abelian varieties

An abelian variety is smooth of relative dimension equal to its dimension over its field.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k] (A : AbelianVariety k)

/-- An abelian variety is smooth of its dimension. -/
theorem smoothOfRelativeDimension_of_dim_eq {n : ℕ} (h : A.dim = n) :
    SmoothOfRelativeDimension n A.toOver.hom :=
  smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom h

end TauCeti.AlgebraicGeometry.AbelianVariety
