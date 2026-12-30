/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# The cohomology of a simplicial space

Let `X` be a simplicial space. Applying singular cohomology in a fixed degree `t` to the spaces
`X_s` gives a cosimplicial module `s ↦ Hᵗ(X_s; M)`
(`CategoryTheory.SimplicialObject.singularCohomologyModule`). Its cohomology is the second page of
the filtration by the simplicial degree of the bicomplex of singular cochains of `X`.

## Main definitions

* `CategoryTheory.SimplicialObject.singularCohomologyModule`: the cosimplicial module
  `s ↦ Hᵗ(X_s; M)`.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.SimplicialObject

/-- The cosimplicial module `s ↦ Hᵗ(X_s; M)` of the cohomology of a simplicial space. -/
abbrev singularCohomologyModule {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (X : SimplicialObject TopCat.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (t : ℕ) :
    CosimplicialObject (ModuleCat.{v} k) :=
  X.rightOp ⋙ TauCeti.singularCohomologyFunctor R k M t

end CategoryTheory.SimplicialObject
