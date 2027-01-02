/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
public import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient
import Mathlib.Algebra.Field.Shrink
-- Proof-only: the class group is finite, so a ring of `S`-integers is a localization of `𝓞 K`.
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Trivial
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Mennicke
import TauCeti.NumberTheory.NumberField.SpecialLinearGroup.RelativeElementary
import TauCeti.RingTheory.DedekindDomain.Localization.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum
import TauCeti.RingTheory.MennickeSymbol.RelativeK1.FiniteRank
import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Kubota

/-!
# The congruence subgroup property for `SLₙ` over arithmetic rings

Let `K` be a number field, `A` a nonzero localization of `𝓞 K`, for instance the ring of
`S`-integers for a set `S` of primes, and `n ≥ 3`. The group `SLₙ(A)` has the **congruence subgroup
property** if each of its subgroups of finite index contains the principal congruence subgroup of
some nonzero level. By `TauCeti.SpecialLinearGroup.congruenceKernel_eq_bot_iff`, this means that the
congruence kernel of `SLₙ(A)` is trivial. This file proves the theorem of Bass, Milnor and Serre
that decides when the property holds: exactly when `K` has a real place or some prime of `𝓞 K`
generates the unit ideal of `A`. For the ring of `S`-integers the second condition says that `S` is
not empty. For example, `SLₙ(ℤ)` has the property, and `SLₙ(ℤ[i])` does not.

*The property holds.* A subgroup of finite index contains the relative elementary subgroup
`Eₙ(A, I)` of some nonzero ideal `I`. Under either condition the universal Mennicke group `C_I` is
trivial, so `Eₙ(A, I)` is the whole principal congruence subgroup `SLₙ(A, I)`.

*The property fails.* In the remaining case `A` is isomorphic to `𝓞 K` and `K` is totally complex.
Let `m` be the number of roots of unity of `K`. At the level `I = (m ^ 2)` the `m`-th power residue
symbol `(a, b) ↦ (b / a)_m` is a Mennicke symbol with values in the group of `m`-th roots of unity,
and it takes all these values. As `m ≥ 2` it is not trivial, and the kernel of the homomorphism that
it defines on `SLₙ(𝓞 K, I)` is a subgroup of finite index that contains no principal congruence
subgroup of nonzero level. This works for every `n ≥ 2`.

## Main results

* `TauCeti.NumberField.exists_ker_map_quotientMk_le_of_isLocalization`,
  `TauCeti.NumberField.exists_ker_map_quotientMk_le_integer`: the congruence subgroup property.
* `TauCeti.NumberField.exists_finiteIndex_forall_not_ker_map_le`: a noncongruence subgroup of finite
  index in `SLₙ(𝓞 K)`, for `K` totally complex and `n ≥ 2`.
* `TauCeti.NumberField.congruenceKernel_ringOfIntegers_ne_bot`: in that case the congruence kernel
  is not trivial.
* `TauCeti.NumberField.congruenceKernel_eq_bot_iff_of_isLocalization`,
  `TauCeti.NumberField.congruenceKernel_integer_eq_bot_iff`: for `n ≥ 3`, the congruence kernel is
  trivial if and only if `K` has a real place or a prime is inverted.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Theorem 3.6, Corollary 4.3
  and Theorem 14.1.
* J.-P. Serre, *Le problème des groupes de congruence pour `SL₂`*, Ann. of Math. 92 (1970),
  489–527, for the failure of the property for `n = 2`.
-/

public section

open Ideal IsDedekindDomain Matrix NumberField NumberField.Units

namespace TauCeti.NumberField

/-! ### The congruence subgroup property -/

section Holds

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
include hn

/-- **The congruence subgroup property** (Bass, Milnor and Serre). Let `A` be a nonzero localization
of the ring of integers of a number field `K`, and suppose that `K` has a real place or that some
prime of `𝓞 K` generates the unit ideal of `A`. For `n ≥ 3`, every subgroup of finite index in
`SLₙ(A)` contains the principal congruence subgroup of some nonzero level. -/
theorem exists_ker_map_quotientMk_le_of_isLocalization {A : Type*} [CommRing A] [Nontrivial A]
    [Algebra (𝓞 K) A] (M : Submonoid (𝓞 K)) [IsLocalization M A]
    (hK : (∃ w : InfinitePlace K, w.IsReal) ∨
      ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤)
    (H : Subgroup (SpecialLinearGroup (Fin n) A)) [H.FiniteIndex] :
    ∃ I : Ideal A, I ≠ ⊥ ∧ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker ≤ H := by
  have := IsLocalization.isDedekindDomain_of_nontrivial M A
  obtain ⟨I, hI, hIH⟩ :=
    (finiteIndex_iff_exists_comap_toGL_relativeElementarySubgroupGL_le M hn).1 ‹_›
  exact ⟨I, hI, (comap_toGL_relativeElementarySubgroupGL_eq_ker_map_quotientMk_iff hn).2
    (subsingleton_mennickeGroup M hK) ▸ hIH⟩

/-- **The congruence subgroup property over the `S`-integers** (Bass, Milnor and Serre). Suppose
that the number field `K` has a real place or that the set `S` of primes is not empty. For `n ≥ 3`,
every subgroup of finite index in `SLₙ` of the ring of `S`-integers contains the principal
congruence subgroup of some nonzero level. -/
theorem exists_ker_map_quotientMk_le_integer {S : Set (HeightOneSpectrum (𝓞 K))}
    (hK : (∃ w : InfinitePlace K, w.IsReal) ∨ S.Nonempty)
    (H : Subgroup (SpecialLinearGroup (Fin n) (S.integer K))) [H.FiniteIndex] :
    ∃ I : Ideal (S.integer K), I ≠ ⊥ ∧
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker ≤ H :=
  exists_ker_map_quotientMk_le_of_isLocalization hn (Localization.submonoid S)
    (hK.imp_right fun ⟨v, hv⟩ ↦ ⟨v, integer_map_asIdeal_eq_top K S hv⟩) H

end Holds

/-! ### Failure over the integers of a totally complex number field -/

section Fails

variable {n : ℕ} (hn : 2 ≤ n)
include hn

/-- The noncongruence subgroup defined by the power residue symbol, for a number field in `Type`. -/
private theorem exists_finiteIndex_forall_not_ker_map_le_zero (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] :
    ∃ H : Subgroup (SpecialLinearGroup (Fin n) (𝓞 K)), H.FiniteIndex ∧
      ∀ J : Ideal (𝓞 K), J ≠ ⊥ → ¬(SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker ≤ H := by
  set I := span {(torsionOrder K : 𝓞 K) ^ 2}
  have hI : I ≠ ⊥ := by simp [I, torsionOrder_ne_zero]
  -- the power residue symbol of degree the number of roots of unity, at a level of full depth
  have hs := isMennickeSymbol_powerResidueSymbol (I := I) (n := torsionOrder K)
    (localDepthOrder_span_torsionOrder_sq (F := K)).symm.dvd
  refine ⟨(hs.stableKubotaSL n).ker.map (Subgroup.subtype _), ⟨?_⟩, fun J hJ h ↦
    MennickePair.powerResidueSymbol_ne_one hI (fun h1 ↦ ?_)
      (hs.eq_one_of_ker_map_le_map_ker_stableKubotaSL hn hJ h)⟩
  · have := Ring.HasFiniteQuotients.finiteQuotient hI
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  · simpa [h1] using even_torsionOrder K

variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]

/-- For `n ≥ 2`, the congruence kernel of `SLₙ(𝓞 K)` is not trivial when `K` is a totally complex
number field. -/
theorem congruenceKernel_ringOfIntegers_ne_bot :
    SpecialLinearGroup.congruenceKernel (Fin n) (𝓞 K) ≠ ⊥ := by
  -- replace `K` by an isomorphic number field in `Type`
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  have : NumberField (Shrink.{0} K) := .of_ringEquiv K _ e
  let _ : Algebra K (Shrink.{0} K) := e.toRingHom.toAlgebra
  have : IsTotallyComplex (Shrink.{0} K) := isTotallyComplex_of_algebra K _
  rw [ne_eq, (RingOfIntegers.mapRingEquiv e).congruenceKernel_eq_bot_iff,
    SpecialLinearGroup.congruenceKernel_eq_bot_iff]
  intro h
  obtain ⟨H, hH, hHJ⟩ := exists_finiteIndex_forall_not_ker_map_le_zero hn (Shrink.{0} K)
  obtain ⟨J, hJ, hJH⟩ := h H hH
  exact hHJ J hJ hJH

/-- **Failure of the congruence subgroup property over a totally complex number field `K`.** For
`n ≥ 2`, some subgroup of finite index in `SLₙ(𝓞 K)` contains no principal congruence subgroup of
nonzero level. -/
theorem exists_finiteIndex_forall_not_ker_map_le :
    ∃ H : Subgroup (SpecialLinearGroup (Fin n) (𝓞 K)), H.FiniteIndex ∧
      ∀ J : Ideal (𝓞 K), J ≠ ⊥ → ¬(SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker ≤ H := by
  simpa [SpecialLinearGroup.congruenceKernel_eq_bot_iff] using
    congruenceKernel_ringOfIntegers_ne_bot hn K

end Fails

/-! ### The exact criterion -/

section Criterion

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
include hn

/-- **The congruence subgroup problem for `SLₙ`, `n ≥ 3`** (Bass, Milnor and Serre). Let `A` be a
localization of the ring of integers of a number field `K`. The congruence kernel of
`SLₙ(A)` is trivial if and only if `K` has a real place or some prime of `𝓞 K` generates the unit
ideal of `A`. Both hold if `A` is the zero ring. -/
theorem congruenceKernel_eq_bot_iff_of_isLocalization {A : Type*} [CommRing A]
    [Ring.HasFiniteQuotients A] [Algebra (𝓞 K) A] (M : Submonoid (𝓞 K)) [IsLocalization M A] :
    SpecialLinearGroup.congruenceKernel (Fin n) A = ⊥ ↔
      (∃ w : InfinitePlace K, w.IsReal) ∨
        ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤ := by
  rcases subsingleton_or_nontrivial A with _ | _
  · obtain ⟨P, hP, h⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField K)
    exact iff_of_true (SpecialLinearGroup.congruenceKernel_eq_bot_iff_of_finite.2 fun _ _ ↦
      SpecialLinearGroup.ext _ _ fun _ _ ↦ Subsingleton.elim _ _)
      (.inr ⟨⟨P, h, hP⟩, Subsingleton.elim _ _⟩)
  have := IsLocalization.isDedekindDomain_of_nontrivial M A
  refine ⟨fun h ↦ ?_, fun hK ↦ SpecialLinearGroup.congruenceKernel_eq_bot_iff.2 fun H _ ↦
    exists_ker_map_quotientMk_le_of_isLocalization hn M hK H⟩
  by_contra! hK
  -- `K` is totally complex and `A` is isomorphic to `𝓞 K`
  have : IsTotallyComplex K := ⟨fun w ↦ InfinitePlace.not_isReal_iff_isComplex.1 (hK.1 w)⟩
  have hM := IsLocalization.le_isUnitSubmonoid_of_forall_map_ne_top
    (RingOfIntegers.not_isField K) M A hK.2
  let e := IsLocalization.atUnits (𝓞 K) M hM (S := A)
  exact congruenceKernel_ringOfIntegers_ne_bot (by lia) K
    (e.toRingEquiv.congruenceKernel_eq_bot_iff.2 h)

/-- **The congruence subgroup problem for `SLₙ` over the `S`-integers, `n ≥ 3`** (Bass, Milnor and
Serre). The congruence kernel is trivial if and only if the number field has a real place or the set
`S` of primes is not empty. -/
theorem congruenceKernel_integer_eq_bot_iff (S : Set (HeightOneSpectrum (𝓞 K))) :
    SpecialLinearGroup.congruenceKernel (Fin n) (S.integer K) = ⊥ ↔
      (∃ w : InfinitePlace K, w.IsReal) ∨ S.Nonempty := by
  rw [congruenceKernel_eq_bot_iff_of_isLocalization hn (Localization.submonoid S)]
  exact or_congr_right <| exists_congr fun v ↦
    ⟨not_imp_not.1 (integer_map_asIdeal_ne_top K S), integer_map_asIdeal_eq_top K S⟩

end Criterion

end TauCeti.NumberField
