/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Semilocal.Units
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.UnitsLayer
import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation

/-!
# The third cohomology of the semi-local units

For a finite Galois extension `K/F` of number fields and a place `v` of `F`, Shapiro's lemma
identifies the cohomology of the semi-local units at `v` with the cohomology of the units of the
completion `K_w` over `F_v`, for a place `w` above `v`. The local class formation at a finite place
and the archimedean class formation at an infinite place show that this `H³` vanishes.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.subsingleton_groupCohomology_three_semilocalUnitsRep`,
  `NumberField.InfinitePlace.subsingleton_groupCohomology_three_infiniteSemilocalUnitsRep`: `H³` of
  the semi-local units at a finite or an infinite place vanishes, with Tate versions.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At a finite place `v` of `F`, the third Tate cohomology of the semi-local units of a finite
Galois extension `K/F` vanishes. -/
theorem subsingleton_tateCohomology_three_semilocalUnitsRep (v : HeightOneSpectrum (𝓞 F)) :
    Subsingleton (tateCohomology (semilocalUnitsRep K v) 3) := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 K) v
  have := isGalois_adicCompletion (w.under (𝓞 F)) w
  have := finite_of_valuativeExtension ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K)
  have := (localClassFormation ((w.under (𝓞 F)).adicCompletion F)
    ).subsingleton_groupCohomology_three_ofAlgebraAutOnUnits (L := w.adicCompletion K)
  let e : tateCohomology (semilocalUnitsRep K (w.under (𝓞 F))) 3 ≃+ groupCohomology
      (Rep.ofAlgebraAutOnUnits ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K)) 3 :=
    (semilocalUnitsTateCohomologyIsoPos _ w 3 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app _).toLinearEquiv.toAddEquiv
  exact e.toEquiv.subsingleton

/-- At a finite place `v` of `F`, the third cohomology of the semi-local units of a finite Galois
extension `K/F` vanishes. -/
theorem subsingleton_groupCohomology_three_semilocalUnitsRep (v : HeightOneSpectrum (𝓞 F)) :
    Subsingleton (groupCohomology (semilocalUnitsRep K v) 3) := by
  have := subsingleton_tateCohomology_three_semilocalUnitsRep (K := K) v
  exact ((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app
    (semilocalUnitsRep K v)).symm.toLinearEquiv.toEquiv.subsingleton

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

open TauCeti TauCeti.ClassFieldTheory

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At an infinite place `v` of `F`, the third Tate cohomology of the semi-local units of a finite
Galois extension `K/F` vanishes. -/
theorem subsingleton_tateCohomology_three_infiniteSemilocalUnitsRep (v : InfinitePlace F) :
    Subsingleton (tateCohomology (infiniteSemilocalUnitsRep K v) 3) := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := K) v
  have := isGalois_completion (w.comap (algebraMap F K)) w
  have := (infiniteClassFormation (w.comap (algebraMap F K))
    ).subsingleton_groupCohomology_three_ofAlgebraAutOnUnits (L := w.Completion)
  let e : tateCohomology (infiniteSemilocalUnitsRep K (w.comap (algebraMap F K))) 3 ≃+
      groupCohomology (Rep.ofAlgebraAutOnUnits (w.comap (algebraMap F K)).Completion
        w.Completion) 3 :=
    (infiniteSemilocalUnitsTateCohomologyIsoPos _ w 3 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app _).toLinearEquiv.toAddEquiv
  exact e.toEquiv.subsingleton

/-- At an infinite place `v` of `F`, the third cohomology of the semi-local units of a finite
Galois extension `K/F` vanishes. -/
theorem subsingleton_groupCohomology_three_infiniteSemilocalUnitsRep (v : InfinitePlace F) :
    Subsingleton (groupCohomology (infiniteSemilocalUnitsRep K v) 3) := by
  have := subsingleton_tateCohomology_three_infiniteSemilocalUnitsRep (K := K) v
  exact ((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app
    (infiniteSemilocalUnitsRep K v)).symm.toLinearEquiv.toEquiv.subsingleton

end NumberField.InfinitePlace
