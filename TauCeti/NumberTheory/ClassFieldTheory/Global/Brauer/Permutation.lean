/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Orbits

/-!
# Local detection for permutation modules with coefficients in field units

Let `L/K` be an extension of number fields, and let a group `G` act on a set `X` and on `L`
through a homomorphism `f : G → Gal(L/K)`, such that `f` is injective on the stabilizers. A class
in `H²(G, Hom(ℤ[X], Lˣ))` is zero if and only if, for a family of points that meets every orbit,
each of its components is zero at all places. The component at a point `x` is the restriction to
the stabilizer of `x` followed by evaluation at `x`. It is a class with values in `Lˣ`, and it is
read in the Brauer group of the fixed field of the image of the stabilizer. The set of orbits may
be infinite.

The criterion reduces, orbit by orbit, to the Hasse principle for the Brauer groups of these fixed
fields. The extension `L/K` need not be Galois, because `L` is Galois over the fixed field of each
subgroup of `Gal(L/K)`.

## Main results

* `TauCeti.ClassFieldTheory.groupCohomology_two_res_units_eq_zero_iff_brLocalization`: the
  criterion for a finite group that acts on `Lˣ` through an injective homomorphism to `Gal(L/K)`.
* `TauCeti.ClassFieldTheory.groupCohomology_two_ihom_ofMulAction_units_eq_zero_iff_brLocalization`:
  the criterion for the coefficients `Hom(ℤ[X], Lˣ)`.
-/

public section

open IntermediateField MulAction Rep

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Let a finite group `H` act on `Lˣ` through an injective homomorphism `f : H →* Gal(L/K)`, and
let `E` be the fixed field of the image of `f`. A class in `H²(H, Lˣ)` is zero if and only if its
image in the Brauer group of `E` has zero localization at every place of `E`. -/
theorem groupCohomology_two_res_units_eq_zero_iff_brLocalization {H : Type} [Group H] [Finite H]
    {f : H →* Gal(L/K)} (hf : Function.Injective f)
    (σ : L →ₐ[fixedField f.range] SeparableClosure (fixedField f.range))
    (z : groupCohomology (Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) 2) :
    z = 0 ↔ brLocalization (fixedField f.range)
      (relBrInfl _ L σ ((groupCohomologyResUnitsIso hf 2).hom z)) = 0 := by
  rw [map_eq_zero_iff _ (brLocalization_injective _),
    map_eq_zero_iff _ (relBrInfl_injective _ L σ)]
  exact (map_eq_zero_iff _ (ModuleCat.mono_iff_injective
    (groupCohomologyResUnitsIso hf 2).hom |>.mp inferInstance)).symm

/-- Let a group `G` act on `X` and, through `f : G →* Gal(L/K)`, on `Lˣ`. Let `x i` be a family
of points of `X` that meets every orbit, such that `f` is injective on the stabilizer of each
`x i`. A class in `H²(G, Hom(ℤ[X], Lˣ))` is zero if and only if, for every `i`, its component at
`x i` has zero localization at every place of the fixed field of the image of the stabilizer of
`x i`. The component is the restriction to the stabilizer followed by evaluation at `x i`, read
in the Brauer group of that fixed field. -/
theorem groupCohomology_two_ihom_ofMulAction_units_eq_zero_iff_brLocalization
    {G X : Type} [Group G] [MulAction G X] {f : G →* Gal(L/K)} {ι : Type*} {x : ι → X}
    (hx : Function.Surjective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X))
    [∀ i, Finite (stabilizer G (x i))]
    (hf : ∀ i, Function.Injective (f.comp (stabilizer G (x i)).subtype))
    (σ : ∀ i, L →ₐ[fixedField (f.comp (stabilizer G (x i)).subtype).range]
      SeparableClosure (fixedField (f.comp (stabilizer G (x i)).subtype).range))
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction ℤ G X)).obj
      (Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))) 2) :
    z = 0 ↔ ∀ i, brLocalization (fixedField (f.comp (stabilizer G (x i)).subtype).range)
      (relBrInfl _ L (σ i) ((groupCohomologyResUnitsIso (hf i) 2).hom
        (_root_.groupCohomology.map (stabilizer G (x i)).subtype
          (stabilizerEvalHom (x i) (Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))) 2 z))) =
        0 := by
  rw [Rep.groupCohomologyIhom_eq_zero_iff_of_surjective _ 2 hx]
  exact forall_congr' fun i ↦
    groupCohomology_two_res_units_eq_zero_iff_brLocalization (hf i) (σ i) _

end TauCeti.ClassFieldTheory
