/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.SemilocalUnits
import TauCeti.Algebra.AddCircle
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer

/-!
# The second cohomology of the semi-local units

Let `K/F` be a finite Galois extension of number fields with group `G` and `v` a place of `F`.
This file computes the exponent of `H²(G, (F_v ⊗[F] K)ˣ)`, the semi-local factor at `v` of the
second cohomology of the ideles: it is the local degree at `v`. This says which multiples of a
semi-local class vanish, as is needed to compute orders in the cohomology of the ideles place by
place.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.forall_nsmul_semilocalUnitsCohomology_two_eq_zero_iff`: at a
  finite place, `H²` of the semi-local units is killed by `m` exactly when the local degree divides
  `m`.
* `NumberField.InfinitePlace.forall_nsmul_infiniteSemilocalUnitsCohomology_two_eq_zero_iff`: the
  same at an infinite place.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §§2 and 5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §§7 and 11.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

/-- If `A` is isomorphic to `H²(Gal(M/E), Mˣ)` and the units formation of `E` is a class
formation, then `A` is killed by `m` exactly when `[M : E]` divides `m`. -/
private theorem forall_nsmul_eq_zero_iff_finrank_dvd {E M A : Type} [Field E] [Field M]
    [Algebra E M] [FiniteDimensional E M] [IsGalois E M] [AddMonoid A]
    (cf : ClassFormation (unitsFormation E))
    (e : A ≃+ groupCohomology (Rep.ofAlgebraAutOnUnits E M) 2) (m : ℕ) :
    (∀ a : A, m • a = 0) ↔ Module.finrank E M ∣ m := by
  let σ : M →ₐ[E] SeparableClosure E := IsSepClosed.lift
  let V := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup E M)
  let c := (layerCohomologyEquiv σ 2).symm
  have hd : V.degree = Module.finrank E M := by
    rw [V.degree_eq_natCard_gal, Nat.card_congr (layerGalEquiv σ).toEquiv,
      IsGalois.card_aut_eq_finrank]
  rw [← hd]
  exact AddCircle.forall_nsmul_eq_zero_iff_of_injective_of_range_eq_torsionBy 1
    (f := (cf.inv V).comp (c.toAddMonoidHom.comp e.toAddMonoidHom))
    ((cf.inv_injective V).comp (c.injective.comp e.injective))
    (((c.surjective.comp e.surjective).range_comp _).trans (cf.range_inv V))

end TauCeti.ClassFieldTheory

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At a finite place `v` of `F` with a place `w` of `K` above it, `H²` of the semi-local units is
killed by `m` exactly when the local degree, the order of the decomposition group of `w`, divides
`m`. -/
theorem forall_nsmul_semilocalUnitsCohomology_two_eq_zero_iff (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal] (m : ℕ) :
    (∀ a : groupCohomology (semilocalUnitsRep K v) 2, m • a = 0) ↔
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ m := by
  have := isGalois_adicCompletion v w
  have := finite_of_valuativeExtension (v.adicCompletion F) (w.adicCompletion K)
  rw [card_stabilizer_eq_finrank_adicCompletion v w]
  exact forall_nsmul_eq_zero_iff_finrank_dvd (localClassFormation (v.adicCompletion F))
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
theorem forall_nsmul_infiniteSemilocalUnitsCohomology_two_eq_zero_iff (v : InfinitePlace F)
    (w : InfinitePlace K) [w.LiesOver v] (m : ℕ) :
    (∀ a : groupCohomology (infiniteSemilocalUnitsRep K v) 2, m • a = 0) ↔
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ m := by
  have := isGalois_completion v w
  have : FiniteDimensional v.Completion w.Completion := inferInstance
  rw [card_stabilizer_eq_finrank_completion v w]
  exact forall_nsmul_eq_zero_iff_finrank_dvd (infiniteClassFormation v)
    (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).symm ≪≫
      infiniteSemilocalUnitsTateCohomologyIsoPos v w 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).toLinearEquiv.toAddEquiv m

end NumberField.InfinitePlace
