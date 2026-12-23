/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Semilocal.Units
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer

/-!
# The second cohomology of the semi-local units

Let `K/F` be a finite Galois extension of number fields with group `G` and `v` a place of `F`.
This file computes the exponent of `H²(G, (F_v ⊗[F] K)ˣ)`, the semi-local factor at `v` of the
second cohomology of the ideles: it is the local degree at `v`. This determines which natural
numbers annihilate every semi-local class simultaneously, as is needed to compute orders in the
cohomology of the ideles place by place.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exponent_groupCohomology_two_semilocalUnitsRep`: at a
  finite place, the exponent of `H²` of the semi-local units is the local degree.
* `NumberField.InfinitePlace.exponent_groupCohomology_two_infiniteSemilocalUnitsRep`: the same at
  an infinite place.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §§2 and 5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §§7 and 11.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At a finite place `v` of `F` with a place `w` of `K` above it, the exponent of `H²` of the
semi-local units is the local degree, the order of the decomposition group of `w`. -/
theorem exponent_groupCohomology_two_semilocalUnitsRep (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal] :
    AddMonoid.exponent (groupCohomology (semilocalUnitsRep K v) 2) =
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) := by
  have := isGalois_adicCompletion v w
  have := finite_of_valuativeExtension (v.adicCompletion F) (w.adicCompletion K)
  let e : groupCohomology (semilocalUnitsRep K v) 2 ≃+
      groupCohomology (Rep.ofAlgebraAutOnUnits (v.adicCompletion F) (w.adicCompletion K)) 2 :=
    (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).symm ≪≫
      semilocalUnitsTateCohomologyIsoPos v w 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).toLinearEquiv.toAddEquiv
  rw [card_stabilizer_eq_finrank_adicCompletion v w,
    AddMonoid.exponent_eq_of_addEquiv e,
    (localClassFormation (v.adicCompletion F)).exponent_groupCohomology_two_ofAlgebraAutOnUnits]

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At an infinite place `v` of `F` with a place `w` of `K` above it, the exponent of `H²` of the
semi-local units is the local degree, the order of the decomposition group of `w`. -/
theorem exponent_groupCohomology_two_infiniteSemilocalUnitsRep (v : InfinitePlace F)
    (w : InfinitePlace K) [w.LiesOver v] :
    AddMonoid.exponent (groupCohomology (infiniteSemilocalUnitsRep K v) 2) =
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) := by
  have := isGalois_completion v w
  have : FiniteDimensional v.Completion w.Completion := inferInstance
  let e : groupCohomology (infiniteSemilocalUnitsRep K v) 2 ≃+
      groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2 :=
    (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).symm ≪≫
      infiniteSemilocalUnitsTateCohomologyIsoPos v w 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).toLinearEquiv.toAddEquiv
  rw [card_stabilizer_eq_finrank_completion v w,
    AddMonoid.exponent_eq_of_addEquiv e,
    (infiniteClassFormation v).exponent_groupCohomology_two_ofAlgebraAutOnUnits]

end NumberField.InfinitePlace
