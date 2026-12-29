/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# The symplectic similitude group is reductive

The symplectic similitude group `GSp₂ₘ` is reductive over every field, in every characteristic
and for every `m`. It is an extension

```text
1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1
```

of the multiplicative group by the symplectic group
(`TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`). Both are reductive
(`TauCeti.Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra` and
`TauCeti.splitTorusCommHopfAlgProperty.reductive`), and reductivity is closed under extensions
(`TauCeti.reductiveCommHopfAlgProperty.of_isShortExact`).

Reductivity of `GSp₂g` over `ℚ` is part of the genus-`g` Siegel Shimura datum
`(GSp₂g, ℋ_g^±)`, whose group must be connected reductive.

## Main declarations

* `TauCeti.SymplecticSimilitude.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`:
  `GSp₂ₘ` is reductive over every field.
* `TauCeti.SymplecticSimilitude.reductiveCoordinateHopfAlgebra`: `GSp₂ₘ` as an object of the
  category of reductive groups in coordinates.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10 and Section 19.b.
* J. S. Milne, *Introduction to Shimura Varieties* (2017), §6, for the Siegel datum.
-/

public section

open CategoryTheory

namespace TauCeti.SymplecticSimilitude

universe u

/-- **The symplectic similitude group `GSp₂ₘ` is reductive over every field**, for every `m`. -/
theorem reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra (k : Type u) [Field k]
    (m : ℕ) : reductiveCommHopfAlgProperty k (finiteTypeCoordinateHopfAlgebra k m) := by
  -- Transport `1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1` to the finite-type packages of `GSp₂ₘ` and `Sp₂ₘ`.
  have h := (isShortExact_multiplierCoordinateMap k m).of_iso (Iso.refl _)
    (eqToIso (finiteTypeCoordinateHopfAlgebra_obj k m).symm)
    (eqToIso (Symplectic.finiteTypeCoordinateHopfAlgebra_obj k m).symm)
  exact reductiveCommHopfAlgProperty.of_isShortExact h
    (splitTorusCommHopfAlgProperty_laurentPolynomial k).reductive
    (Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k m)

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
