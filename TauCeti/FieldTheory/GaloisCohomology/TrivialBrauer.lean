/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.Algebra.BrauerGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import Mathlib.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.Algebra.CrossedProduct.Cohomology
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.RepresentationTheory.Homological.TateCohomology.TrivialityCriterion

/-!
# Units of a Galois extension whose intermediate fields have trivial Brauer group

Let `L/K` be a finite Galois extension. A class in `H²(Gal(L/K), Lˣ)` is zero when its crossed
product algebra is split, so this group vanishes if `K` has trivial Brauer group. The group
`H¹(Gal(L/K), Lˣ)` vanishes by Hilbert 90. If the Brauer group of every intermediate field over
which `L` is Galois is trivial, both statements hold for every subgroup of `Gal(L/K)`, and Tate's
criterion shows that `Lˣ` is cohomologically trivial.

The hypothesis holds if `L/K` is finite and every finite extension of `K` has trivial Brauer group,
for example if `K` is a finite field.

## Main results

* `TauCeti.isZero_groupCohomology_two_units`: if `L/K` is finite Galois and the Brauer group of `K`
  is trivial, then `H²(Gal(L/K), Lˣ) = 0`.
* `TauCeti.isZero_groupCohomology_two_res_units`: the same for a finite group that acts on `L`
  through an injective homomorphism to `Gal(L/K)`, with its fixed field in place of `K`.
* `TauCeti.isZero_tateCohomology_res_units`: if the Brauer groups of the intermediate fields over
  which `L` is Galois are trivial, then the Tate cohomology of `Lˣ` vanishes in every degree for
  every finite group that acts on `L` through an injective homomorphism to `Gal(L/K)`.

## References

* J.-P. Serre, *Local Fields*, Chapter IX, §§3–5 (cohomological triviality), and Chapter X, §7
  (fields all of whose finite extensions have trivial Brauer group).
-/

public section

open CategoryTheory Limits IntermediateField

namespace TauCeti

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **`H²` of the units vanishes over a field with trivial Brauer group.** If `L/K` is a finite
Galois extension and the Brauer group of `K` is trivial, then `H²(Gal(L/K), Lˣ) = 0`. -/
theorem isZero_groupCohomology_two_units [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton (BrauerGroup.{0, 0} K)] :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) := by
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := TwoCocycle.exists_cohomologyClass_eq x
  obtain ⟨w, rfl⟩ := TwoCocycle.exists_cohomologyClass_eq y
  exact (TwoCocycle.cohomologyClass_eq_iff z w).2
    (BrauerGroup.crossedProductClass_eq_iff.1 (Subsingleton.elim _ _))

/-- **`H²` of the units for a finite group of automorphisms.** If `H` is finite,
`f : H →* Gal(L/K)` is injective, and the fixed field of the image of `f` has trivial Brauer group,
then `H²(H, Lˣ) = 0` for the action of `H` on `Lˣ` through `f`. The analogue in degree one is
`TauCeti.isZero_groupCohomology_one_res_units`, without a hypothesis on Brauer groups. -/
theorem isZero_groupCohomology_two_res_units {H : Type} [Group H] [Finite H] {f : H →* Gal(L/K)}
    (hf : Function.Injective f) [Subsingleton (BrauerGroup.{0, 0} (fixedField f.range))] :
    IsZero (groupCohomology (Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) 2) := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have : FiniteDimensional (fixedField f.range) L :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield f.range L) L)
  have : IsGalois (fixedField f.range) L := IsGaloisGroup.isGalois f.range _ L
  exact isZero_groupCohomology_two_units.of_iso (groupCohomologyResUnitsIso hf 2)

/-- **The units are cohomologically trivial when Brauer groups vanish.** Let a finite group `H` act
on `L` through an injective homomorphism `f : H →* Gal(L/K)`. If every intermediate field over which
`L` is Galois has trivial Brauer group, then the Tate cohomology of `H` with values in `Lˣ` vanishes
in every degree. The inclusion of a subgroup of `Gal(L/K)` and the identity are examples of `f`. -/
theorem isZero_tateCohomology_res_units {H : Type} [Group H] [Fintype H] {f : H →* Gal(L/K)}
    (hf : Function.Injective f)
    (hBr : ∀ F : IntermediateField K L, [IsGalois F L] → Subsingleton (BrauerGroup.{0, 0} F))
    (n : ℤ) :
    IsZero (tateCohomology (Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) n) := by
  let A := Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)
  have hinj (P : Subgroup H) : Function.Injective (f.comp P.subtype) :=
    hf.comp P.subtype_injective
  let _ : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
  have key : IsZero (tateCohomology (Rep.res (⊤ : Subgroup H).subtype A) n) := by
    refine TateCohomology.isZero_of_forall_isPGroup A (q := 1) (fun _ _ P _ _ ↦ ?_)
      (fun _ _ P _ _ ↦ ?_) ⊤ n
    · exact (isZero_groupCohomology_one_res_units (hinj P)).of_iso
        ((_root_.TateCohomology.isoGroupCohomology 1).app _)
    · have : Finite (f.comp P.subtype).range :=
        Finite.of_surjective _ (f.comp P.subtype).rangeRestrict_surjective
      have : IsGalois (fixedField (f.comp P.subtype).range) L :=
        IsGaloisGroup.isGalois (f.comp P.subtype).range _ L
      have := hBr (fixedField (f.comp P.subtype).range)
      exact (isZero_groupCohomology_two_res_units (hinj P)).of_iso
        ((_root_.TateCohomology.isoGroupCohomology 2).app _)
  -- The criterion is stated for subgroups. The subgroup `⊤` is isomorphic to `H`.
  exact key.of_iso (_root_.TateCohomology.mapIso Subgroup.topEquiv.symm (LinearEquiv.refl ℤ _)
    (fun _ ↦ rfl) n)

end TauCeti
