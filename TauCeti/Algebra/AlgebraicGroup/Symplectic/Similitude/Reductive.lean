/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.ScalarIsogeny
import TauCeti.Algebra.AlgebraicGroup.Reductive.Image
import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# The symplectic similitude group is reductive

Over a field of characteristic zero the group scheme `GSp₂ₘ` is reductive: it is the image of the
reductive group `𝔾_m × Sp₂ₘ` under the central isogeny `(c, h) ↦ (c • h, c²)`
(`TauCeti.ConstantFormSimilitude.isCentralIsogeny_scalarMulMap`).

## Main definitions

* `TauCeti.SymplecticSimilitude.reductiveCoordinateHopfAlgebra`: `GSp₂ₘ` as an object of the
  category of reductive groups in coordinates.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 19.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace SymplecticSimilitude

/-- The coordinate Hopf algebra of `GSp₂ₘ` over a field of characteristic zero, as an object of the
category of reductive groups in coordinates. -/
-- Constructions on the bundled object are compared with morphisms out of `coordinateHopfAlgebra`.
@[expose]
noncomputable def reductiveCoordinateHopfAlgebra (k : Type u) [Field k] [CharZero k] (m : ℕ) :
    ReductiveCommHopfAlgCat k where
  obj := .of k (coordinateHopfAlgebra k m)
  property := by
    have h : Symplectic.finiteTypeCoordinateHopfAlgebra k m =
        .of k (Symplectic.coordinateHopfAlgebra k m) :=
      ObjectProperty.FullSubcategory.ext (Symplectic.finiteTypeCoordinateHopfAlgebra_obj k m)
    exact (reductiveCommHopfAlgProperty.tensorProduct _ _
      (MultiplicativeGroup.reductiveCommHopfAlgProperty_laurentPolynomial k)
      (h ▸ Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k
        m)).of_injective
        (ConstantFormSimilitude.scalarMulMap k (m + m) (JFin m k))
        (ConstantFormSimilitude.injective_scalarMulMap k (m + m) (JFin m k))

/-- The Hopf algebra underlying `reductiveCoordinateHopfAlgebra` is `coordinateHopfAlgebra`. -/
@[simp]
theorem reductiveCoordinateHopfAlgebra_obj_obj (k : Type u) [Field k] [CharZero k] (m : ℕ) :
    (reductiveCoordinateHopfAlgebra k m).obj.obj = coordinateHopfAlgebra k m :=
  rfl

end SymplecticSimilitude

end TauCeti
