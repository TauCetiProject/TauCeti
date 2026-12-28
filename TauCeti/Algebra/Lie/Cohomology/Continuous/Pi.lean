/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.Continuous.Map
public import TauCeti.Algebra.Lie.Cohomology.Pi
public import TauCeti.Algebra.Lie.Pi.Topology

/-!
# Continuous second cohomology of finite products

For a finite family of perfect Lie algebras, restriction to the factors identifies
continuous second cohomology of the product with the product of the continuous second
cohomologies. The inverse adds the pullbacks along the projections. The coefficient
module is discrete with trivial action and need not be finitely generated.

The product carries the product topology. The proof only needs continuity of the
coordinate inclusions and projections, so no continuity assumptions on the brackets
are required.
-/

public section

namespace TauCeti.LieModule.Cohomology

open _root_.LieModule.Cohomology

variable {ι R : Type*} {L : ι → Type*} {Z : Type*} [CommRing R] [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra R (L i)] [∀ i, TopologicalSpace (L i)] [AddCommGroup Z] [Module R Z]

variable (R L Z) in
/-- Pull a continuous class on one factor back along the coordinate projection. -/
def continuousSecondCohomologyPiInflate (i : ι) :
    continuousSecondCohomology R (L i) (TrivialLieModule R (L i) Z) →ₗ[R]
      continuousSecondCohomology R (∀ j, L j) (TrivialLieModule R (∀ j, L j) Z) :=
  continuousSecondCohomologyMap
    ((TrivialLieModule.equiv R (L i) Z).trans
      (TrivialLieModule.equiv R (∀ j, L j) Z).symm).toLinearMap
    (LieHom.proj i) (LieHom.continuous_proj i)

/-- Inflation is pullback along the projection with the canonical change of trivial module. -/
theorem continuousSecondCohomologyPiInflate_eq_map (i : ι) :
    continuousSecondCohomologyPiInflate R L Z i =
      continuousSecondCohomologyMap
        ((TrivialLieModule.equiv R (L i) Z).trans
          (TrivialLieModule.equiv R (∀ j, L j) Z).symm).toLinearMap
        (LieHom.proj i) (LieHom.continuous_proj i) := (rfl)

@[simp]
theorem continuousSecondCohomologyPiInflate_mk (i : ι)
    (c : continuousTwoCocycle R (L i) (TrivialLieModule R (L i) Z)) :
    continuousSecondCohomologyPiInflate R L Z i (continuousSecondCohomologyMk _ _ _ c) =
      continuousSecondCohomologyMk _ _ _ (continuousTwoCocycleMap
        ((TrivialLieModule.equiv R (L i) Z).trans
          (TrivialLieModule.equiv R (∀ j, L j) Z).symm).toLinearMap
        (LieHom.proj i) (LieHom.continuous_proj i) c) :=
  continuousSecondCohomologyMap_mk ..

variable [DecidableEq ι]

variable (R L Z) in
/-- Restrict a continuous class to the Lie subalgebra supported in one coordinate. -/
def continuousSecondCohomologyPiRestrict (i : ι) :
    continuousSecondCohomology R (∀ j, L j) (TrivialLieModule R (∀ j, L j) Z) →ₗ[R]
      continuousSecondCohomology R (L i) (TrivialLieModule R (L i) Z) :=
  continuousSecondCohomologyMap
    ((TrivialLieModule.equiv R (∀ j, L j) Z).trans
      (TrivialLieModule.equiv R (L i) Z).symm).toLinearMap
    (LieHom.single R L i) (LieHom.continuous_single i)

/-- Restriction is pullback along the inclusion with the canonical change of trivial module. -/
theorem continuousSecondCohomologyPiRestrict_eq_map (i : ι) :
    continuousSecondCohomologyPiRestrict R L Z i =
      continuousSecondCohomologyMap
        ((TrivialLieModule.equiv R (∀ j, L j) Z).trans
          (TrivialLieModule.equiv R (L i) Z).symm).toLinearMap
        (LieHom.single R L i) (LieHom.continuous_single i) := (rfl)

@[simp]
theorem continuousSecondCohomologyPiRestrict_mk (i : ι)
    (c : continuousTwoCocycle R (∀ j, L j) (TrivialLieModule R (∀ j, L j) Z)) :
    continuousSecondCohomologyPiRestrict R L Z i (continuousSecondCohomologyMk _ _ _ c) =
      continuousSecondCohomologyMk _ _ _ (continuousTwoCocycleMap
        ((TrivialLieModule.equiv R (∀ j, L j) Z).trans
          (TrivialLieModule.equiv R (L i) Z).symm).toLinearMap
        (LieHom.single R L i) (LieHom.continuous_single i) c) :=
  continuousSecondCohomologyMap_mk ..

/-- Restriction to the original factor recovers the inflated class. -/
@[simp]
theorem continuousSecondCohomologyPiRestrict_inflate (i : ι)
    (a : continuousSecondCohomology R (L i) (TrivialLieModule R (L i) Z)) :
    continuousSecondCohomologyPiRestrict R L Z i
      (continuousSecondCohomologyPiInflate R L Z i a) = a := by
  obtain ⟨c, rfl⟩ := continuousSecondCohomologyMk_surjective a
  rw [continuousSecondCohomologyPiInflate_mk, continuousSecondCohomologyPiRestrict_mk]
  congr 1
  apply Subtype.ext
  ext x y
  simp

/-- Restriction to any other factor kills an inflated class. -/
@[simp]
theorem continuousSecondCohomologyPiRestrict_inflate_of_ne {i j : ι} (hij : i ≠ j)
    (a : continuousSecondCohomology R (L j) (TrivialLieModule R (L j) Z)) :
    continuousSecondCohomologyPiRestrict R L Z i
      (continuousSecondCohomologyPiInflate R L Z j a) = 0 := by
  obtain ⟨c, rfl⟩ := continuousSecondCohomologyMk_surjective a
  rw [continuousSecondCohomologyPiInflate_mk, continuousSecondCohomologyPiRestrict_mk,
    ← map_zero (continuousSecondCohomologyMk R (L i) (TrivialLieModule R (L i) Z))]
  congr 1
  apply Subtype.ext
  ext x y
  simp [Pi.single_eq_of_ne hij.symm]

variable [Fintype ι]

open _root_.LieAlgebra (derivedSeries_def derivedSeriesOfIdeal_succ derivedSeriesOfIdeal_zero)

/-- For perfect factors, the diagonal restrictions determine the whole class. -/
-- State perfectness in bracket form because it is the simp normal form of `derivedSeries` at one.
@[simp]
theorem sum_continuousSecondCohomologyPiInflate_restrict
    (hL : ∀ i, ⁅(⊤ : LieIdeal R (L i)), (⊤ : LieIdeal R (L i))⁆ = ⊤)
    (a : continuousSecondCohomology R (∀ j, L j) (TrivialLieModule R (∀ j, L j) Z)) :
    ∑ i, continuousSecondCohomologyPiInflate R L Z i
      (continuousSecondCohomologyPiRestrict R L Z i a) = a := by
  obtain ⟨c, rfl⟩ := continuousSecondCohomologyMk_surjective a
  simp only [continuousSecondCohomologyPiRestrict_mk, continuousSecondCohomologyPiInflate_mk,
    ← map_sum]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext₂
  intro x y
  simp only [Submodule.coe_sum, LinearMap.sum_apply, twoCochain_val_apply,
    coe_continuousTwoCocycleMap, twoCochainMap_apply_apply, LieHom.single_apply,
    LieHom.proj_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact (twoCocycle_apply_eq_sum (mem_continuousTwoCocycle_iff.mp c.property).2 (fun i ↦ by
    simpa only [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      using hL i) x y).symm

variable (Z) in
/-- Restriction to the factors of a finite product of perfect Lie algebras is an equivalence
on continuous second cohomology with discrete trivial coefficients. -/
def continuousSecondCohomologyPiEquiv
    (hL : ∀ i, _root_.LieAlgebra.derivedSeries R (L i) 1 = ⊤) :
    continuousSecondCohomology R (∀ j, L j) (TrivialLieModule R (∀ j, L j) Z) ≃ₗ[R]
      (∀ i, continuousSecondCohomology R (L i) (TrivialLieModule R (L i) Z)) where
  toFun a i := continuousSecondCohomologyPiRestrict R L Z i a
  invFun a := ∑ i, continuousSecondCohomologyPiInflate R L Z i (a i)
  map_add' a b := funext fun i ↦ map_add (continuousSecondCohomologyPiRestrict R L Z i) a b
  map_smul' r a := funext fun i ↦ map_smul (continuousSecondCohomologyPiRestrict R L Z i) r a
  left_inv := sum_continuousSecondCohomologyPiInflate_restrict (fun i ↦ by
    simpa only [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      using hL i)
  right_inv a := by
    funext i
    dsimp only
    rw [map_sum, Fintype.sum_eq_single i, continuousSecondCohomologyPiRestrict_inflate]
    exact fun j hji ↦ continuousSecondCohomologyPiRestrict_inflate_of_ne hji.symm _

@[simp]
theorem continuousSecondCohomologyPiEquiv_apply
    (hL : ∀ i, _root_.LieAlgebra.derivedSeries R (L i) 1 = ⊤)
    (a : continuousSecondCohomology R (∀ j, L j) (TrivialLieModule R (∀ j, L j) Z)) (i : ι) :
    continuousSecondCohomologyPiEquiv Z hL a i = continuousSecondCohomologyPiRestrict R L Z i a :=
  (rfl)

@[simp]
theorem continuousSecondCohomologyPiEquiv_symm_apply
    (hL : ∀ i, _root_.LieAlgebra.derivedSeries R (L i) 1 = ⊤)
    (a : ∀ i, continuousSecondCohomology R (L i) (TrivialLieModule R (L i) Z)) :
    (continuousSecondCohomologyPiEquiv Z hL).symm a =
      ∑ i, continuousSecondCohomologyPiInflate R L Z i (a i) :=
  (rfl)

end TauCeti.LieModule.Cohomology
