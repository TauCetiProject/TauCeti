/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic

/-!
# The general linear group as an object of the category of reductive groups

`TauCeti.GeneralLinear.reductiveCoordinateHopfAlgebra k n` bundles the coordinate Hopf algebra of
`GLₙ` over a field `k` with its finite type and its reductivity. The definition is exposed, so that
its underlying Hopf algebra is `TauCeti.GeneralLinear.coordinateHopfAlgebra k n` by definition, and
constructions that take an object of `TauCeti.ReductiveCommHopfAlgCat` can be compared with maps out
of `O(GLₙ)` directly.

## References

* J. S. Milne, *Algebraic Groups* (2017), §19.b.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

universe u

/-- The coordinate Hopf algebra of `GLₙ` over a field, as an object of the category of reductive
groups in coordinates. -/
-- Constructions on the bundled object are compared with morphisms out of `coordinateHopfAlgebra`.
@[expose]
noncomputable def reductiveCoordinateHopfAlgebra (k : Type u) [Field k] (n : ℕ) :
    ReductiveCommHopfAlgCat k where
  obj := ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
  property := by
    have h : finiteTypeCoordinateHopfAlgebra k n =
        ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ :=
      ObjectProperty.FullSubcategory.ext (finiteTypeCoordinateHopfAlgebra_obj k n)
    exact h ▸ reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n

/-- The Hopf algebra underlying `reductiveCoordinateHopfAlgebra` is `coordinateHopfAlgebra`. -/
@[simp]
theorem reductiveCoordinateHopfAlgebra_obj_obj (k : Type u) [Field k] (n : ℕ) :
    (reductiveCoordinateHopfAlgebra k n).obj.obj = coordinateHopfAlgebra k n :=
  rfl

end TauCeti.GeneralLinear
