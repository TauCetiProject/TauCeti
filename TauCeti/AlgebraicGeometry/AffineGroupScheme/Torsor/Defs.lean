/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# Fpqc torsors under the spectrum of a Hopf algebra

For a commutative Hopf algebra `A` over a commutative ring `R` and an `R`-scheme `S`,
`TauCeti.GroupScheme.HopfTorsor A s` is the category of fpqc torsors under `Spec A` over `S`.
Its morphisms are equivariant maps over `S`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace TauCeti.GroupScheme

/-- Fpqc torsors over `s : S ⟶ Spec R` under the base change of `Spec A` to `S`.
For an object `P`, the scheme over `S` is `P.obj.X` and the torsor condition is `P.property`. -/
abbrev HopfTorsor {R : Type u} [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of R)) :=
  ((Scheme.fpqcTopology.over S).torsorProperty (hopfSpecOver A s)).FullSubcategory

end TauCeti.GroupScheme
