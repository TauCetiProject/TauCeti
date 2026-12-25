/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars

/-!
# Change of the coefficient ring in singular cohomology

A homomorphism `f : R →+* k` of commutative rings turns an `R`-valued cochain `φ` into the
`k`-valued cochain `σ ↦ f (φ σ)`. This file defines the induced map on singular cohomology

`TopCat.singularCohomologyRingCoefficientMap f n : Hⁿ(X; R) → Hⁿ(X; k)`,

which is semilinear along `f` and natural in the space `X`. For `f : ℤ →+* ℚ` it reads an integral
class, such as a Chern class, in rational cohomology.

Here `Hⁿ(X; R)` is computed from singular chains over `R` and `Hⁿ(X; k)` from singular chains over
`k`, both with unit coefficients, as in the cohomology ring of
`TauCeti.AlgebraicTopology.Cohomology.Cup.Ring`. The comparison goes through the cohomology of
chains over `R` with values in `k`: an `R`-valued cochain gives a cochain with values in `k` by
composing with `f`, and `TopCat.restrictScalarsCohomologyMap` identifies the cohomology of the
`k`-valued cochains over `R` with `Hⁿ(X; k)`. The first step is
`TopCat.singularCohomologyValueMap`, and the equation characterizing the map is
`TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap`.

## Main definitions and results

* `TopCat.singularCohomologyRingCoefficientMap`: the map `Hⁿ(X; R) → Hⁿ(X; k)`, semilinear
  along `f : R →+* k`.
* `TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap`: restricted to chains
  over `R`, the image of a class is that class with its values changed along `f`.
* `TopCat.singularCohomologyRingCoefficientMap_naturality`: change of coefficients commutes with
  pullback along continuous maps.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (cohomology with coefficients) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe w

namespace TopCat

variable (X : TopCat.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)

/-- `TopCat.singularCohomologyRingCoefficientMap` as an `R`-linear map into the restriction of
scalars. -/
private def singularCohomologyRingCoefficientMapHom (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n ⟶
      (ModuleCat.restrictScalars f).obj
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :=
  X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n ≫
    X.singularCohomologyChainCoefficientMap R _
      (ModuleCat.ofHom (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap) n ≫
    inv (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n)

/-- **Change of the coefficient ring** along `f : R →+* k`, as a map `Hⁿ(X; R) → Hⁿ(X; k)` that is
semilinear along `f`: the class of an `R`-valued cocycle `φ` goes to that of `σ ↦ f (φ σ)`. -/
def singularCohomologyRingCoefficientMap (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n →ₛₗ[f]
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n where
  toFun a := X.singularCohomologyRingCoefficientMapHom f n a
  map_add' a b := map_add (X.singularCohomologyRingCoefficientMapHom f n).hom a b
  map_smul' r a := map_smul (X.singularCohomologyRingCoefficientMapHom f n).hom r a

/-- **Characterization of the change of coefficients.** Restricted to chains over `R`, the image of
`a ∈ Hⁿ(X; R)` in `Hⁿ(X; k)` is the class `a` with its values changed along `f`. The two sides are
classes of chains with coefficients in `ULift R` and in `R`, compared along `ULift R ≅ R`. -/
theorem restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n
        (X.singularCohomologyRingCoefficientMap f n a) =
      X.singularCohomologyChainCoefficientMap R _
        (ModuleCat.ofHom (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap) n
        (X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n a) := by
  have h : X.singularCohomologyRingCoefficientMapHom f n ≫
      X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n =
      X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n ≫
        X.singularCohomologyChainCoefficientMap R _
          (ModuleCat.ofHom (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap) n := by
    simp only [singularCohomologyRingCoefficientMapHom, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    -- The sides differ only in the unit objects, written `𝟙_ (ModuleCat R)` and `𝟙_ (ModuleCat k)`
    -- in the statement and `ModuleCat.of R R` and `ModuleCat.of k k` in the unfolded composite,
    -- which is how the monoidal structure of `ModuleCat` defines its unit, and in reaching the
    -- module structure of `ULift R` through `CommRing.toCommSemiring` or `CommRing.toRing`.
    rfl
  exact ConcreteCategory.congr_hom h a

/-- **Naturality of the change of coefficients**: it commutes with the pullback along a continuous
map. -/
theorem singularCohomologyRingCoefficientMap_naturality {X Y : TopCat.{w}} (g : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientMap f n (TopCat.singularCohomologyMap g n a) =
      TopCat.singularCohomologyMap g n (Y.singularCohomologyRingCoefficientMap f n a) := by
  have h : TopCat.singularCohomologyMap g n ≫ X.singularCohomologyRingCoefficientMapHom f n =
      Y.singularCohomologyRingCoefficientMapHom f n ≫
        (ModuleCat.restrictScalars f).map (TopCat.singularCohomologyMap g n) := by
    rw [← cancel_mono (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n)]
    simp only [singularCohomologyRingCoefficientMapHom, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, restrictScalarsCohomologyMap_naturality, IsIso.inv_hom_id_assoc]
    rw [singularCohomologyValueMap_naturality_assoc,
      singularCohomologyChainCoefficientMap_naturality]
    -- As in `TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap`, the sides
    -- differ only in writing the unit objects as `𝟙_ (ModuleCat R)` or `ModuleCat.of R R`, which
    -- agree by the definition of the monoidal structure of `ModuleCat`, and in the instance path to
    -- the module structure of `ULift R`.
    rfl
  exact ConcreteCategory.congr_hom h a

end TopCat
