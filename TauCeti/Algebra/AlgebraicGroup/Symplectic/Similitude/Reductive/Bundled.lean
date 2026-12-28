/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Reductive

/-!
# The symplectic similitude group as a reductive group in coordinates

The group scheme `GSp₂ₘ` over a field, bundled with its reductivity
(`TauCeti.SymplecticSimilitude.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`). The
underlying Hopf algebra is `TauCeti.SymplecticSimilitude.coordinateHopfAlgebra` by definition, so
that morphisms to and from it are morphisms of the bundled object.

## Main definitions

* `TauCeti.SymplecticSimilitude.reductiveCoordinateHopfAlgebra`: `GSp₂ₘ` as an object of the
  category of reductive groups in coordinates.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 19.
-/

public section

open CategoryTheory

namespace TauCeti.SymplecticSimilitude

universe u

/-- The coordinate Hopf algebra of `GSp₂ₘ` over a field, as an object of the category of reductive
groups in coordinates. -/
-- Constructions on the bundled object are compared with morphisms out of `coordinateHopfAlgebra`.
@[expose]
noncomputable def reductiveCoordinateHopfAlgebra (k : Type u) [Field k] (m : ℕ) :
    ReductiveCommHopfAlgCat k where
  obj := .of k (coordinateHopfAlgebra k m)
  property := by
    have h : finiteTypeCoordinateHopfAlgebra k m = .of k (coordinateHopfAlgebra k m) :=
      ObjectProperty.FullSubcategory.ext (finiteTypeCoordinateHopfAlgebra_obj k m)
    exact h ▸ reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k m

/-- The Hopf algebra underlying `reductiveCoordinateHopfAlgebra` is `coordinateHopfAlgebra`. -/
@[simp]
theorem reductiveCoordinateHopfAlgebra_obj_obj (k : Type u) [Field k] (m : ℕ) :
    (reductiveCoordinateHopfAlgebra k m).obj.obj = coordinateHopfAlgebra k m :=
  rfl

end TauCeti.SymplecticSimilitude
