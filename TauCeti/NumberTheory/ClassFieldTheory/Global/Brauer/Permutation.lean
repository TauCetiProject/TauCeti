/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Orbits

/-!
# Local detection for permutation modules with coefficients in field units

A class in `H²(G, Hom(ℤ[X], Lˣ))` is determined by local data over the fixed
fields of the point stabilizers. It suffices to test a family meeting every orbit.
The set of orbits may be infinite.

The component at a point is restriction to its stabilizer followed by evaluation
at that point. The local test uses all places of the stabilizer's fixed field.
-/

public section

open IntermediateField MulAction Rep

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- For a finite group of field automorphisms, test a degree-two class by inflating
to the Brauer group of the fixed field and localizing there. -/
theorem res_units_eq_zero_iff_brLocalization {H : Type} [Group H] [Finite H]
    {f : H →* Gal(L/K)} (hf : Function.Injective f) [NumberField (fixedField f.range)]
    (σ : L →ₐ[fixedField f.range] SeparableClosure (fixedField f.range))
    (z : groupCohomology (Rep.res f (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) 2) :
    z = 0 ↔ brLocalization (fixedField f.range)
      (relBrInfl _ L σ ((groupCohomologyResUnitsIso hf 2).hom z)) = 0 := by
  rw [map_eq_zero_iff _ (brLocalization_injective _),
    map_eq_zero_iff _ (relBrInfl_injective _ L σ)]
  exact (map_eq_zero_iff _ (ModuleCat.mono_iff_injective
    (groupCohomologyResUnitsIso hf 2).hom |>.mp inferInstance)).symm

variable [NumberField K] {X : Type} [MulAction Gal(L/K) X]

/-- The fixed field of a subgroup is a number field because it is finite over `K`. -/
local instance fixedFieldNumberField (H : Subgroup Gal(L/K)) : NumberField (fixedField H) :=
  .of_module_finite K _

/-- Detect a class on a permutation module by the localizations of its components
at any family of points meeting every orbit. -/
theorem ihom_units_eq_zero_iff_brLocalization {ι : Type*} {x : ι → X}
    (hx : Function.Surjective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient Gal(L/K) X))
    (σ : ∀ i, L →ₐ[fixedField (stabilizer Gal(L/K) (x i)).subtype.range]
      SeparableClosure (fixedField (stabilizer Gal(L/K) (x i)).subtype.range))
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction ℤ Gal(L/K) X)).obj
      (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) 2) :
    z = 0 ↔ ∀ i, brLocalization (fixedField (stabilizer Gal(L/K) (x i)).subtype.range)
      (relBrInfl _ L (σ i) ((groupCohomologyResUnitsIso
        (stabilizer Gal(L/K) (x i)).subtype_injective 2).hom
          (_root_.groupCohomology.map (stabilizer Gal(L/K) (x i)).subtype
            (stabilizerEvalHom (x i) (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) 2 z))) = 0 := by
  rw [Rep.groupCohomologyIhom_eq_zero_iff_of_surjective _ 2 hx]
  exact forall_congr' fun i ↦ res_units_eq_zero_iff_brLocalization
    (stabilizer Gal(L/K) (x i)).subtype_injective (σ i) _

end TauCeti.ClassFieldTheory
