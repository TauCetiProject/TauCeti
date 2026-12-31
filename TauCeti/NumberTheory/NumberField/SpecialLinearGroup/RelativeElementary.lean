/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Index
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Finite
import TauCeti.RingTheory.DedekindDomain.Localization.Basic
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.MennickeSymbol.RelativeK1.FiniteRank

/-!
# Relative elementary subgroups over arithmetic rings

Let `K` be a number field, `A` a nonzero localization of `𝓞 K`, for instance a ring of `S`-integers,
and `n ≥ 3`. This file shows that the relative elementary subgroups `Eₙ(A, I)` with `I ≠ 0` have
finite index in `SLₙ(A)`, and that a subgroup of `SLₙ(A)` has finite index exactly when it contains
one of them.

The index of `Eₙ(A, I)` in the principal congruence subgroup `SLₙ(A, I)` is the order of the
universal Mennicke group `C_I`, which is finite. Conversely, every finite-index subgroup of `SLₙ(A)`
contains some `Eₙ(A, I)` with `I ≠ 0`, over any infinite commutative ring `A`.

The groups `Eₙ(A, I)` are in general smaller than the `SLₙ(A, I)`. If all the `C_I` are trivial the
two agree, and then every finite-index subgroup contains a principal congruence subgroup of nonzero
level: this is the congruence subgroup property.

## Main results

* `NumberField.finiteIndex_comap_toGL_relativeElementarySubgroupGL`: `Eₙ(A, I)` has finite index in
  `SLₙ(A)` for `I ≠ 0`.
* `NumberField.finiteIndex_iff_exists_comap_toGL_relativeElementarySubgroupGL_le`: a subgroup of
  `SLₙ(A)` has finite index if and only if it contains `Eₙ(A, I)` for some `I ≠ 0`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Corollary 4.3.
-/

public section

open TauCeti
open Matrix (SpecialLinearGroup)

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [CommRing A]
  [Algebra (𝓞 K) A] (M : Submonoid (𝓞 K)) [IsLocalization M A] {n : ℕ} (hn : 3 ≤ n)
include M hn

/-- **Relative elementary subgroups have finite index over arithmetic rings.** For a nonzero ideal
`I` of a localization `A` of the ring of integers of a number field, and for `n ≥ 3`, the
relative elementary subgroup `Eₙ(A, I)` has finite index in `SLₙ(A)`. -/
theorem finiteIndex_comap_toGL_relativeElementarySubgroupGL {I : Ideal A} (hI : I ≠ ⊥) :
    ((relativeElementarySubgroupGL (Fin n) I.toTwoSided).comap
      SpecialLinearGroup.toGL).FiniteIndex := by
  have : Nontrivial A := (Submodule.nontrivial_iff A).1 ⟨I, ⊥, hI⟩
  have := IsLocalization.isDedekindDomain_of_nontrivial M A
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  have := Ring.HasFiniteQuotients.finiteQuotient hI
  have := finite_mennickeGroup M (I := I)
  have : Fact (3 ≤ n) := ⟨hn⟩
  have : Finite (unstableSpecialIdealAlgebraicK1 n I) :=
    .of_equiv _ (unstableSpecialIdealAlgebraicK1.mennickeGroupEquiv n I).toEquiv
  have := Subgroup.finiteIndex_iff_finite_quotient.2 this
  exact Subgroup.finiteIndex_of_finiteIndex_subgroupOf _
    (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker

/-- **Finite-index subgroups of `SLₙ` over arithmetic rings.** Let `A` be a nonzero localization of
the ring of integers of a number field, and let `n ≥ 3`. A subgroup of `SLₙ(A)` has finite index if
and only if it contains the relative elementary subgroup `Eₙ(A, I)` of some nonzero ideal `I`. -/
theorem finiteIndex_iff_exists_comap_toGL_relativeElementarySubgroupGL_le [Nontrivial A]
    {H : Subgroup (SpecialLinearGroup (Fin n) A)} :
    H.FiniteIndex ↔ ∃ I : Ideal A, I ≠ ⊥ ∧
      (relativeElementarySubgroupGL (Fin n) I.toTwoSided).comap SpecialLinearGroup.toGL ≤ H := by
  refine ⟨fun _ ↦ ?_, fun ⟨I, hI, hIH⟩ ↦ ?_⟩
  · have : Infinite A := .of_injective (algebraMap (𝓞 K) A)
      (IsLocalization.injective A (IsLocalization.le_nonZeroDivisors_of_nontrivial M A))
    exact H.exists_ne_bot_comap_toGL_relativeElementarySubgroupGL_le (by simpa using hn)
  · have := finiteIndex_comap_toGL_relativeElementarySubgroupGL M hn hI
    exact Subgroup.finiteIndex_of_le hIH

end NumberField
