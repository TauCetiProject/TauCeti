/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Orbits

/-!
# Permutation modules with formation coefficients

For a formation and a normal layer with Galois group `Γ`,
`TauCeti.ClassFieldTheory.Formation.subsingleton_groupCohomology_ihom_ofMulAction` gives
vanishing in degree `n` for maps out of a permutation module if cohomology in degree `n`
vanishes on the layers of the point stabilizers.

For a layer with Galois group `Γ` and coefficient module `C` in a class formation,
`TauCeti.ClassFieldTheory.ClassFormation.subsingleton_h1_ihom_ofMulAction` gives
`H¹(Γ, Hom(ℤ[X], C)) = 0` for every `Γ`-set `X`. For the global class formation,
one can take the places of an intermediate Galois extension with the action by restriction.
This is the vanishing used to compare lifts of Tate's classes.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §8.4, equation (8.17).
* For the orbit argument, see `TauCeti.isZero_groupCohomology_one_ihom_ofMulAction_res_units`.
* For the change of coefficients, see
  `TauCeti.ClassFieldTheory.ClassFormation.cup_fundamentalClass_bijective_of_lTensor_injective`.
-/

public section

open MulAction

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- For a formation `F`, a normal layer `L` and an `L.Gal`-set `X`, suppose degree-`n`
cohomology vanishes on the subgroup layer of every point stabilizer. Then degree-`n`
cohomology vanishes for maps from the permutation module on `X` to the coefficient module
of `L`. -/
theorem Formation.subsingleton_groupCohomology_ihom_ofMulAction (F : Formation G)
    (L : NormalLayer G) (X : Type) [MulAction L.Gal X] (n : ℕ)
    (h : ∀ x : X, Subsingleton ((L.subgroupLayer (stabilizer L.Gal x)).H F n)) :
    Subsingleton (groupCohomology ((Rep.ihom (Rep.ofMulAction ℤ L.Gal X)).obj (L.rep F)) n) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  refine (Rep.groupCohomologyIhom_eq_zero_iff_of_surjective _ n
    (x := fun x : X ↦ x) (fun q ↦ Quotient.exists_rep q) z).mpr fun x ↦ ?_
  have : Subsingleton (groupCohomology (Rep.res (stabilizer L.Gal x).subtype (L.rep F)) n) := by
    rw [← L.range_galHom_subgroupRestriction (stabilizer L.Gal x)]
    exact ((L.subgroupRestriction (stabilizer L.Gal x)).cohomologyRangeIso F n).toLinearEquiv
      |>.toEquiv.subsingleton_congr.mp (h x)
  exact Subsingleton.elim _ _

/-- For a layer `L` of a class formation and any `L.Gal`-set `X`, the first cohomology of
the maps from the permutation module on `X` to the coefficient module of `L` vanishes. -/
theorem ClassFormation.subsingleton_h1_ihom_ofMulAction (cf : ClassFormation F) (L : NormalLayer G)
    (X : Type) [MulAction L.Gal X] :
    Subsingleton (groupCohomology ((Rep.ihom (Rep.ofMulAction ℤ L.Gal X)).obj (L.rep F)) 1) :=
  F.subsingleton_groupCohomology_ihom_ofMulAction L X 1 fun x ↦
    cf.h1_subgroupLayer L (stabilizer L.Gal x)

end TauCeti.ClassFieldTheory
