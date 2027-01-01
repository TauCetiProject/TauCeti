/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.Family
public import TauCeti.AlgebraicGeometry.Curves.Family
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# The genus of a family of curves

For a family of curves with geometrically reduced and geometrically connected fibres, in particular
for a prestable family, `H²(X_s, 𝒪) = 0` and `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on every fibre. So the
results of `TauCeti.AlgebraicGeometry.Cohomology.Genus.Family` apply. Over a locally Noetherian
scheme, the family has genus `g` exactly when `dim_{κ(s)} H¹(X_s, 𝒪) = g` for every point `s`
(`AlgebraicGeometry.Scheme.Hom.hasGenus_iff_forall_fiberCohomologyFinrank_eq_of_familyOfCurves`),
and it has a genus if the base is also preconnected
(`AlgebraicGeometry.Scheme.Hom.exists_hasGenus_of_familyOfCurves`).

For every family of curves over a locally Noetherian scheme the formation of `R¹ f_* 𝒪_X` commutes
with base change (`higherDirectImageCommutesWithBaseChange_one_trivial_of_familyOfCurves`).

## References

* [The Stacks Project, Lemma 0E1J](https://stacks.math.columbia.edu/tag/0E1J).
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

section FamilyOfCurves

variable (f : X ⟶ S) [FamilyOfCurves f] [GeometricallyReduced f] [GeometricallyConnected f]
  [IsLocallyNoetherian S]

/-- **The genus of a family of curves is the genus of its fibres.** Let `f : X ⟶ S` be a family of
curves over a locally Noetherian scheme with geometrically reduced and geometrically connected
fibres, for instance a prestable family. Then `f` has genus `g` exactly when
`dim_{κ(s)} H¹(X_s, 𝒪) = g` for every point `s` of `S`. -/
theorem hasGenus_iff_forall_fiberCohomologyFinrank_eq_of_familyOfCurves (g : ℕ) :
    f.HasGenus g ↔ ∀ s : S, fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 1 s = g :=
  f.hasGenus_iff_forall_fiberCohomologyFinrank_eq
    (fun s ↦ f.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one s _ 2 le_rfl)
    (fun s ↦ f.fiberCohomologyFinrank_zero_trivial_eq_one s) g

/-- **A family of curves over a preconnected base has a genus.** Let `f : X ⟶ S` be a family of
curves with geometrically reduced and geometrically connected fibres, for instance a prestable
family, over a preconnected locally Noetherian scheme, possibly empty. Then `f` has genus `g` for
some `g`. -/
theorem exists_hasGenus_of_familyOfCurves [PreconnectedSpace S] : ∃ g : ℕ, f.HasGenus g :=
  f.exists_hasGenus
    (fun s ↦ f.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one s _ 2 le_rfl)
    fun s ↦ f.fiberCohomologyFinrank_zero_trivial_eq_one s

end FamilyOfCurves

/-- For a family of curves `f : X ⟶ S` over a locally Noetherian scheme, the formation of
`R¹ f_* 𝒪_X` commutes with every base change `S' ⟶ S`. -/
theorem higherDirectImageCommutesWithBaseChange_one_trivial_of_familyOfCurves (f : X ⟶ S)
    [IsLocallyNoetherian S] [FamilyOfCurves f] :
    f.HigherDirectImageCommutesWithBaseChange (InvertibleSheaf.trivial X).obj 1 :=
  (f.higherDirectImageCommutesWithBaseChange_iff _ 1).2 fun _ _ _ _ _ H ↦
    f.isIso_higherDirectImageBaseChange_one_trivial
      (f.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one · _ 2 le_rfl) H

end AlgebraicGeometry.Scheme.Hom
