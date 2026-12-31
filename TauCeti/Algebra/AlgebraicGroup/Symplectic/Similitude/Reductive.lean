/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# The symplectic similitude group is reductive

The symplectic similitude group `GSp₂ₘ` is reductive over every field, in every characteristic
and for every `m`, and over every commutative ring. Over a field it is an extension

```text
1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1
```

of the multiplicative group by the symplectic group
(`TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`). Both are reductive
(`TauCeti.Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra` and
`TauCeti.splitTorusCommHopfAlgProperty.reductive`), and reductivity is closed under extensions
(`TauCeti.reductiveCommHopfAlgProperty.of_isShortExact`).

Over a commutative ring `R` the group is smooth, and its geometric fibres are the groups `GSp₂ₘ`
over the corresponding fields. So `GSp₂ₘ` is a reductive group scheme over every commutative ring.

Reductivity of `GSp₂g` over `ℚ` is part of the genus-`g` Siegel Shimura datum
`(GSp₂g, ℋ_g^±)`, whose group must be connected reductive.

## Main declarations

* `TauCeti.SymplecticSimilitude.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`:
  `GSp₂ₘ` is reductive over every field.
* `TauCeti.SymplecticSimilitude.reductiveCommHopfAlgPropertyOver_finiteTypeCoordinateHopfAlgebra`:
  `GSp₂ₘ` is reductive over every commutative ring.
* `TauCeti.SymplecticSimilitude.reductiveCoordinateHopfAlgebra`: `GSp₂ₘ` as an object of the
  category of reductive groups in coordinates.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1.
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

/-- **The symplectic similitude group `GSp₂ₘ` is reductive over every commutative ring**, for every
`m`: it is smooth over the base, and its geometric fibres are the groups `GSp₂ₘ` over fields. -/
theorem reductiveCommHopfAlgPropertyOver_finiteTypeCoordinateHopfAlgebra (R : Type u) [CommRing R]
    (m : ℕ) : reductiveCommHopfAlgPropertyOver R (finiteTypeCoordinateHopfAlgebra R m) := by
  rw [finiteTypeCoordinateHopfAlgebra_eq_of, reductiveCommHopfAlgPropertyOver_iff]
  refine ⟨instSmoothCoordinateHopfAlgebra R m, fun k _ _ _ ↦ ?_⟩
  exact (reductiveCommHopfAlgProperty k).prop_of_iso
    (ObjectProperty.isoMk _ (ConstantFormSimilitude.coordinateHopfAlgebraBaseChangeIso
      (JFin_map m (algebraMap R k)))).symm
    (finiteTypeCoordinateHopfAlgebra_eq_of k m ▸
      reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k m)

/-- The coordinate Hopf algebra of `GSp₂ₘ` over a field, as an object of the category of reductive
groups in coordinates. -/
-- Constructions on the bundled object are compared with morphisms out of `coordinateHopfAlgebra`.
@[expose]
noncomputable def reductiveCoordinateHopfAlgebra (k : Type u) [Field k] (m : ℕ) :
    ReductiveCommHopfAlgCat k where
  obj := .of k (coordinateHopfAlgebra k m)
  property := finiteTypeCoordinateHopfAlgebra_eq_of k m ▸
    reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k m

/-- The Hopf algebra underlying `reductiveCoordinateHopfAlgebra` is `coordinateHopfAlgebra`. -/
@[simp]
theorem reductiveCoordinateHopfAlgebra_obj_obj (k : Type u) [Field k] (m : ℕ) :
    (reductiveCoordinateHopfAlgebra k m).obj.obj = coordinateHopfAlgebra k m :=
  rfl

end TauCeti.SymplecticSimilitude
