/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Restriction of functions over an affine base

For a scheme `X` over `Spec k`, the sections of the structure sheaf over each open are a
`k`-algebra (`Scheme.algebraOfOver`), and for opens `V ≤ U` restriction of functions makes
`Γ(X, V)` a `Γ(X, U)`-algebra (`Scheme.restrictionAlgebra`). This file shows that these structures
are compatible: `Scheme.isScalarTower_restrictionAlgebra` is the scalar tower
`k → Γ(X, U) → Γ(X, V)`. For the algebra structures induced by a given morphism to `Spec k`, the
corresponding statement is `Scheme.Hom.isScalarTower_restrictionAlgebra`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance] algebraOfOver

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [X.Over (Spec (.of k))]

/-- The base-ring algebras on two opens form a scalar tower with restriction of functions. -/
theorem isScalarTower_restrictionAlgebra {U V : X.Opens} (h : V ≤ U) :
    letI := restrictionAlgebra h
    IsScalarTower k Γ(X, U) Γ(X, V) := by
  let := restrictionAlgebra h
  refine .of_algebraMap_eq fun c ↦ ?_
  rw [algebraMap_restrictionAlgebra]
  exact (presheaf_map_algebraMap (homOfLE h) c).symm

end AlgebraicGeometry.Scheme
