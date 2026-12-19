/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Jordan–Hölder multiplicity additivity for finitely generated modules

Over an Artinian ring, the Jordan–Hölder multiplicity of a finitely generated module is
additive in short exact sequences of finitely generated modules. This is the
`FGModuleCat` form of the type-level additivity already available for modules, placed
below Grothendieck-group and Cartan-map theory so that multiplicity consumers can use
it without importing those theories.

## Main results

* `TauCeti.jordanHolderMultiplicity_eq_add_of_shortExact`: additivity of the multiplicity
  in a short exact sequence of finitely generated modules.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

variable (R : Type u) [Ring R] [IsArtinianRing R]

/-- **Additivity of the Jordan–Hölder multiplicity in a short exact sequence** of finitely
generated modules over an Artinian ring: `[X₂ : T] = [X₁ : T] + [X₃ : T]`. This is the
`FGModuleCat` form of `TauCeti.jordanHolderMultiplicity_eq_add_of_exact`. -/
theorem jordanHolderMultiplicity_eq_add_of_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)} (hC : C.ShortExact) (T : Type w)
    [AddCommGroup T] [Module R T] :
    jordanHolderMultiplicity R C.X₂ T =
      jordanHolderMultiplicity R C.X₁ T + jordanHolderMultiplicity R C.X₃ T := by
  have hC' : (C.map (ModuleCat.isFG R).ι).ShortExact :=
    (shortExact_map_isFG_ι_iff R).mpr hC
  have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hC'.exact
  exact jordanHolderMultiplicity_eq_add_of_exact (C.map (ModuleCat.isFG R).ι).f.hom
    (C.map (ModuleCat.isFG R).ι).g.hom hC'.moduleCat_injective_f
    hC'.moduleCat_surjective_g hexact

end TauCeti
