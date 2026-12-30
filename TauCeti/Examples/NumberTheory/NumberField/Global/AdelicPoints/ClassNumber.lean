/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.DiagonalTorus
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Parabolic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Semidirect
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Torus
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Unipotent
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Examples for class numbers

## The class number of `GLₙ` over a number field

The general statements on the class set of `GLₙ` over the fraction field of a Dedekind domain apply
to the ring of integers of a number field `F`.

* The class set of `GLₙ` is finite at every open level.
* At the level `GLₙ(Ô)`, for `n ≥ 1`, it has as many elements as the class number of `F`. Over `ℚ`,
  with the Dedekind domain `ℤ`, it has one element.

## Unipotent and upper-triangular groups

A unipotent group over a field of characteristic zero has class number one.

The group `B` of upper-triangular matrices in `GL_n` over a number field `F` is the dynamic
parabolic subgroup of a diagonal cocharacter with distinct weights, and its Levi subgroup is the
diagonal torus. So the class set `B(F)\B(𝔸_{F,f})/U` is finite for every open subgroup `U`.
-/

public section

section GeneralLinear

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti TauCeti.AdelicPoints

namespace TauCeti.ClassNumberExample

/-- Over a number field, the class set of `GLₙ` is finite at every open level. -/
theorem finite_classSet (F : Type*) [Field F] [NumberField F] (n : ℕ)
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F (GeneralLinear.coordinateHopfAlgebra F n))}
    (hU : IsOpen
      (U : Set (FiniteAdelicPoints (𝓞 F) F (GeneralLinear.coordinateHopfAlgebra F n)))) :
    Finite (ClassSet U) :=
  finite_classSet_generalLinear hU

/-- Over a number field `F`, the class set of `GLₙ` at the level `GLₙ(Ô)` has as many elements as
the class number of `F`, for `n ≥ 1`. -/
theorem card_classSet (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    Nat.card (ClassSet ((integralGL F (Fin n) (R := 𝓞 F)).range.comap
      (GeneralLinear.pointsMulEquiv (R := F) (A := FiniteAdeleRing (𝓞 F) F) n :
        FiniteAdelicPoints (𝓞 F) F (GeneralLinear.coordinateHopfAlgebra F n) →* _))) =
        classNumber F := by
  rw [Nat.card_congr (classSetGeneralLinearEquiv (𝓞 F) F n), classNumber, Nat.card_eq_fintype_card]

/-- Over `ℚ`, the class set of `GLₙ` at the level `GLₙ(ℤ̂)` has one element, for `n ≥ 1`. -/
theorem card_classSet_rat (n : ℕ) [NeZero n] :
    Nat.card (ClassSet ((integralGL ℚ (Fin n) (R := ℤ)).range.comap
      (GeneralLinear.pointsMulEquiv (R := ℚ) (A := FiniteAdeleRing ℤ ℚ) n :
        FiniteAdelicPoints ℤ ℚ (GeneralLinear.coordinateHopfAlgebra ℚ n) →* _))) = 1 := by
  rw [Nat.card_congr (classSetGeneralLinearEquiv ℤ ℚ n), Nat.card_unique]

end TauCeti.ClassNumberExample

end GeneralLinear

section Semidirect

open CategoryTheory IsDedekindDomain NumberField TauCeti TauCeti.AdelicPoints TauCeti.GeneralLinear

universe u

/-- **A unipotent group has class number one**: `N(𝔸_{K,f}) = N(K) U` for every open subgroup
`U`. -/
example (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [CharZero K]
    [Algebra R K] [IsFractionRing R K] (N : _root_.CommHopfAlgCat K)
    (hN : unipotentCommHopfAlgProperty K N) {U : Subgroup (FiniteAdelicPoints R K N)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K N))) (x : FiniteAdelicPoints R K N) :
    ∃ g : WithConv (N →ₐ[K] K), ∃ u ∈ U, finiteDiagonal R K N g * u = x :=
  (hN.hasStrongApproximation R ∅).exists_finiteDiagonal_mul_eq hU x

/-- Let `N` be a normal unipotent closed subgroup of an affine group `G` in characteristic zero, and
let `L` be a complement. Every double coset in `G(K)\G(𝔸_{K,f})/U`, for `U` open, meets
`L(𝔸_{K,f})`. -/
example (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [CharZero K]
    [Algebra R K] [IsFractionRing R K] (G : _root_.CommHopfAlgCat.{u} K) {I J : HopfIdeal K G}
    (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient G I))
    {U : Subgroup (FiniteAdelicPoints R K G)} (hU : IsOpen (U : Set (FiniteAdelicPoints R K G)))
    (q : ClassSet U) :
    ∃ y : FiniteAdelicPoints R K (CommHopfAlgCat.quotient G J),
      DoubleCoset.mk _ _ (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G J).hom y) = q := by
  obtain ⟨p, rfl⟩ := ClassSet.map_surjective_of_isComplement hIJ hI
    (hN.hasStrongApproximation R ∅) hU le_rfl q
  exact p.inductionOn fun y ↦ ⟨y, (ClassSet.map_mk _ _ y).symm⟩

/-- The class sets of the upper-triangular subgroup of `GL_n` over a number field are finite. -/
example (F : Type u) [Field F] [NumberField F] (n : ℕ)
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F (UpperTriangular.coordinateHopfAlgebra F n))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F
      (UpperTriangular.coordinateHopfAlgebra F n)))) : Finite (ClassSet U) := by
  let G := FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n)
  let l : G →ₐc[F] LaurentPolynomial F := weightCocharacter (R := F) (UpperTriangular.weights n)
  -- The Levi subgroup is a split torus, so its class sets are finite.
  have hL : torusCommHopfAlgProperty F
      (FiniteTypeCommHopfAlgCat.quotient G (Cocharacter.leviDefiningHopfIdeal l)) := by
    rw [Dynamic.leviDefiningHopfIdeal_weightCocharacter]
    exact splitTorusCommHopfAlgProperty.torus F _ <| (splitTorusCommHopfAlgProperty_iff _ _).2
      ⟨n, ⟨ObjectProperty.isoMk _
        (weightLeviDiagonalCoordinateIso F _ (UpperTriangular.weights_injective n)).symm⟩⟩
  -- The upper-triangular subgroup is the dynamic parabolic.
  suffices h : ∀ I, Cocharacter.parabolicDefiningHopfIdeal l = I →
      ∀ U : Subgroup (FiniteAdelicPoints (𝓞 F) F (CommHopfAlgCat.quotient G.obj I)),
        IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F (CommHopfAlgCat.quotient G.obj I))) →
          Finite (ClassSet U) from
    h _ (Dynamic.parabolicDefiningHopfIdeal_weightCocharacter _ _) U hU
  rintro _ rfl U hU
  have : Finite (ClassSet (U.comap (BialgHom.mapDomain (CommHopfAlgCat.quotientMapOfLe G.obj
      (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom))) :=
    finite_doubleCosetQuotient_finiteDiagonal (𝓞 F) hL
      (hU.preimage (BialgHom.continuous_mapDomain _))
  exact finite_classSet_parabolic l hU

end Semidirect
