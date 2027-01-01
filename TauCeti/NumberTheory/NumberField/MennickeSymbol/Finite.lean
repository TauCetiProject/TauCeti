/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.MennickeSymbol.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Exponent
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Trivial
import TauCeti.NumberTheory.NumberField.SpecialLinearGroup.FinitelyGenerated
import TauCeti.RingTheory.DedekindDomain.Localization.Basic
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.MennickeSymbol.Kubota

/-!
# Finiteness of the universal Mennicke group of an arithmetic ring

Let `K` be a number field and `A` a localization of `𝓞 K`, for instance a ring of `S`-integers. This
file shows that the universal Mennicke group `C_I` of every ideal `I` of `A` is finite.

If some prime of `𝓞 K` generates the unit ideal of `A`, then `C_I` is trivial. Otherwise `A` is
isomorphic to `𝓞 K`, and `SL₂(A)` is finitely generated. For `I ≠ 0` its subgroup `SL₂(A, I)` has
finite index, so it is finitely generated too, and Kubota's homomorphism maps it onto `C_I`. So
`C_I` is a finitely generated commutative group, and it is killed by the number of roots of unity
in `K`.

## Main results

* `NumberField.finite_mennickeGroup`: the group `C_I` is finite.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3.
-/

public section

open Ideal IsDedekindDomain TauCeti
open scoped IsMulCommutative

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [CommRing A] [Algebra (𝓞 K) A]
  (M : Submonoid (𝓞 K)) [IsLocalization M A] {I : Ideal A}

include M in
/-- **The universal Mennicke group of an arithmetic ring is finite**: `C_I` is finite for every
ideal `I` of a localization `A` of the ring of integers of a number field. -/
theorem finite_mennickeGroup : Finite (MennickeGroup I) := by
  by_cases hv : ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤
  · have := subsingleton_mennickeGroup M (.inr hv) (I := I)
    infer_instance
  -- no prime of `𝓞 K` is inverted, so `A` is isomorphic to `𝓞 K`
  have hM := IsLocalization.le_isUnit_submonoid_of_forall_map_ne_top
    (RingOfIntegers.not_isField K) M A (not_exists.1 hv)
  let e := IsLocalization.atUnits (𝓞 K) M hM (S := A)
  have : IsLocalization.Away (1 : 𝓞 K) (𝓞 K) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  have : IsLocalization.Away (1 : 𝓞 K) A := IsLocalization.isLocalization_of_algEquiv _ e
  have := isMulFG_specialLinearGroup_of_isLocalization_away (A := A) (1 : 𝓞 K)
  have : Nontrivial A := e.injective.nontrivial
  have := IsLocalization.isDedekindDomain_of_nontrivial M A
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  rcases eq_or_ne I ⊥ with rfl | hI
  · infer_instance
  have := Ring.HasFiniteQuotients.finiteQuotient hI
  have : IsMulFG (MennickeGroup I) := .of_surjective _ MennickeGroup.kubotaSL_surjective
  exact CommGroup.finite_of_fg_isMulTorsion _ fun x ↦ orderOf_pos_iff.1 <|
    Nat.pos_of_dvd_of_pos (orderOf_mennickeGroup_dvd_torsionOrder M x) (Units.torsionOrder_pos K)

end NumberField
