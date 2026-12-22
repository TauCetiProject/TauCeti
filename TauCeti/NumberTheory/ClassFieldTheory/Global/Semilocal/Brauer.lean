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

* `forall_nsmul_groupCohomology_two_semilocalUnitsRep_eq_zero_iff`, in the namespace
  `IsDedekindDomain.HeightOneSpectrum`: at a finite place, `H²` of the semi-local units is
  killed by `m` exactly when the local degree divides `m`.
* `forall_nsmul_groupCohomology_two_infiniteSemilocalUnitsRep_eq_zero_iff`, in the namespace
  `NumberField.InfinitePlace`: the same at an infinite place.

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

/-- At a finite place `v` of `F` with a place `w` of `K` above it, `H²` of the semi-local units is
killed by `m` exactly when the local degree, the order of the decomposition group of `w`, divides
`m`. -/
theorem forall_nsmul_groupCohomology_two_semilocalUnitsRep_eq_zero_iff (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal] (m : ℕ) :
    (∀ a : groupCohomology (semilocalUnitsRep K v) 2, m • a = 0) ↔
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ m := by
  have := isGalois_adicCompletion v w
  have := finite_of_valuativeExtension (v.adicCompletion F) (w.adicCompletion K)
  rw [card_stabilizer_eq_finrank_adicCompletion v w]
  exact (localClassFormation (v.adicCompletion F)).forall_nsmul_eq_zero_iff_finrank_dvd
    (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).symm ≪≫
      semilocalUnitsTateCohomologyIsoPos v w 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).toLinearEquiv.toAddEquiv m

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At an infinite place `v` of `F` with a place `w` of `K` above it, `H²` of the semi-local units
is killed by `m` exactly when the local degree, the order of the decomposition group of `w`,
divides `m`. -/
theorem forall_nsmul_groupCohomology_two_infiniteSemilocalUnitsRep_eq_zero_iff (v : InfinitePlace F)
    (w : InfinitePlace K) [w.LiesOver v] (m : ℕ) :
    (∀ a : groupCohomology (infiniteSemilocalUnitsRep K v) 2, m • a = 0) ↔
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ m := by
  have := isGalois_completion v w
  have : FiniteDimensional v.Completion w.Completion := inferInstance
  rw [card_stabilizer_eq_finrank_completion v w]
  exact (infiniteClassFormation v).forall_nsmul_eq_zero_iff_finrank_dvd
    (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).symm ≪≫
      infiniteSemilocalUnitsTateCohomologyIsoPos v w 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).toLinearEquiv.toAddEquiv m

end NumberField.InfinitePlace
