/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Orbits

/-!
# Hilbert 90 for permutation modules

For a group acting on a set `X` and on a field `L`, the first cohomology of
`Hom(ℤ[X], Lˣ)` vanishes if the stabilizers are finite and act faithfully on `L`.
In particular this applies to every set with an action of a finite Galois group,
including infinite sets of places.

This is the vanishing condition in degree one for permutation lattices in the
Tate–Nakayama setting. See R. Kottwitz, *B(G) for all local and global fields*, §4.1.
-/

public section

open CategoryTheory CategoryTheory.Limits MulAction

namespace TauCeti

variable {K L G X : Type} [Field K] [Field L] [Algebra K L] [Group G] [MulAction G X]

/-- **Hilbert 90 for permutation modules.** For the action on units through `f`, the
group `H¹(G, Hom(ℤ[X], Lˣ))` vanishes when each point stabilizer is finite and its
restriction of `f` is injective. Neither `G` nor `X` needs to be finite. -/
theorem isZero_groupCohomology_one_ihom_ofMulAction_res_units
    [∀ x : X, Finite (stabilizer G x)] {f : G →* Gal(L/K)}
    (hf : ∀ x : X, Function.Injective (f.comp (stabilizer G x).subtype)) :
    IsZero (groupCohomology ((Rep.ihom (Rep.ofMulAction ℤ G X)).obj
      (Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))) 1) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  refine (Rep.groupCohomologyIhom_eq_zero_iff_of_surjective _ 1
    (x := fun x : X ↦ x) (fun q ↦ Quotient.exists_rep q) z).mpr fun x ↦ ?_
  have h := isZero_groupCohomology_one_res_units (hf x)
  -- The composition lemma rewrites functors, so expose the object of the restriction functor.
  change IsZero (groupCohomology ((Rep.resFunctor (f.comp (stabilizer G x).subtype)).obj
    (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) 1) at h
  rw [MonoidHom.resFunctor_comp, Functor.comp_obj] at h
  exact @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp h) _ _

end TauCeti
