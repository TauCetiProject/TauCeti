/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Compact
import TauCeti.NumberTheory.LocalField.UnitFiltration.UnitProOrder

/-!
# A compact induction that is not a compact object

Let `E` be a nonarchimedean local field with residue field of order `q`, and let `ℓ` be a prime
number that divides `q - 1`. The compact induction of the trivial representation from the maximal
compact subgroup `𝒪[E]ˣ` to `Eˣ` is not a compact object of the derived category of smooth
representations, with coefficients in `𝔽_ℓ` or in `ℤ_ℓ`. So the compact induction of the trivial
representation from a compact open subgroup is not always compact: the finite quotient `𝓀[E]ˣ` of
`𝒪[E]ˣ` has order divisible by `ℓ`.
-/

public section

open CategoryTheory DerivedCategory Representation ValuativeRel

universe t u

namespace TauCeti.SmoothRep

/-- Let `E` be a nonarchimedean local field with residue field of order `q`, and let `A` be a ring
in which `q` is a unit and `q - 1` is not. Then the compact induction of the trivial
representation from `𝒪[E]ˣ` to `Eˣ`, placed in some degree, is not compact in the derived category
of smooth representations of `Eˣ` over `A`. -/
theorem not_isCompactForCoproducts_cIndFunctor_unitFiltration_zero {A E : Type u} [CommRing A]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [HasDerivedCategory.{t} (SmoothRep.{u} A Eˣ)] [UnivLE.{u, t}]
    (hq : IsUnit (Nat.card 𝓀[E] : A)) (hq' : ¬ IsUnit ((Nat.card 𝓀[E] - 1 : ℕ) : A)) (n : ℤ) :
    ¬ IsCompactForCoproducts ((singleFunctor (SmoothRep.{u} A Eˣ) n).obj
      ((cIndFunctor A (unitFiltration E 0)).obj (of (trivial A (unitFiltration E 0) A)))) :=
  fun h ↦ hq' <| (hasUnitProOrder_unitFiltration_zero_iff hq).1 <|
    hasUnitProOrder_of_isCompactForCoproducts_cIndFunctor_trivial
      (hasCofinalUnitProOrder_units E hq) (isOpen_unitFiltration 0) (isCompact_unitFiltration 0) h

section

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- A prime number that divides `q - 1` does not divide `q`. -/
private theorem not_dvd_natCard_residueField (h : ℓ ∣ Nat.card 𝓀[E] - 1) :
    ¬ ℓ ∣ Nat.card 𝓀[E] := fun h' ↦
  (Fact.out : ℓ.Prime).one_lt.ne' <| Nat.dvd_one.1 <| by
    have hq : 1 < Nat.card 𝓀[E] := Finite.one_lt_card
    simpa [Nat.sub_sub_self hq.le] using Nat.dvd_sub h' h

/-- The case of `𝔽_ℓ`-coefficients. -/
example [HasDerivedCategory.{t} (SmoothRep.{0} (ZMod ℓ) Eˣ)] (h : ℓ ∣ Nat.card 𝓀[E] - 1) (n : ℤ) :
    ¬ IsCompactForCoproducts ((singleFunctor (SmoothRep.{0} (ZMod ℓ) Eˣ) n).obj
      ((cIndFunctor (ZMod ℓ) (unitFiltration E 0)).obj
        (of (trivial (ZMod ℓ) (unitFiltration E 0) (ZMod ℓ))))) := by
  refine not_isCompactForCoproducts_cIndFunctor_unitFiltration_zero (A := ZMod ℓ) (E := E) ?_ ?_ n
  · rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, (Fact.out : ℓ.Prime).coprime_iff_not_dvd]
    exact not_dvd_natCard_residueField h
  · rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, (Fact.out : ℓ.Prime).coprime_iff_not_dvd,
      not_not]
    exact h

/-- The case of `ℤ_ℓ`-coefficients. -/
example [HasDerivedCategory.{t} (SmoothRep.{0} ℤ_[ℓ] Eˣ)] (h : ℓ ∣ Nat.card 𝓀[E] - 1) (n : ℤ) :
    ¬ IsCompactForCoproducts ((singleFunctor (SmoothRep.{0} ℤ_[ℓ] Eˣ) n).obj
      ((cIndFunctor ℤ_[ℓ] (unitFiltration E 0)).obj
        (of (trivial ℤ_[ℓ] (unitFiltration E 0) ℤ_[ℓ])))) := by
  refine not_isCompactForCoproducts_cIndFunctor_unitFiltration_zero (A := ℤ_[ℓ]) (E := E) ?_ ?_ n
  · rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
      (Fact.out : ℓ.Prime).coprime_iff_not_dvd]
    exact not_dvd_natCard_residueField h
  · rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
      (Fact.out : ℓ.Prime).coprime_iff_not_dvd, not_not]
    exact h

end

end TauCeti.SmoothRep
