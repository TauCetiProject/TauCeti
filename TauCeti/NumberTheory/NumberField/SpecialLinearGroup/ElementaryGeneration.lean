/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Determinant
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Trivial
import TauCeti.RingTheory.DedekindDomain.Localization.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Localization
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Equiv

/-!
# Elementary generation of `SLₙ` over the `S`-integers of a number field

Let `K` be a number field and `A` a localization of `𝓞 K`, for instance the ring of `S`-integers for
a set `S` of primes. Bass, Milnor and Serre show that every matrix of determinant one over `A` of
size `n ≥ 3` is a product of elementary matrices, so that `SK₁(A) = 1` and the determinant is an
isomorphism `K₁(A) ≃* Aˣ`. No condition on `S`, on the class number or on the units is needed. For
`n = 2` the statement fails, for instance over the ring of integers of `ℚ(√-19)`.

If `K` has a real place, or if some prime of `𝓞 K` generates the unit ideal of `A`, then also
`SK₁(A, I) = 1` for every ideal `I` of `A`, and every matrix of `SLₙ(A)` congruent to `1` modulo
`I`, `n ≥ 3`, lies in `⁅Eₙ(A), SLₙ(A, I)⁆`. The condition says that `A` is not the ring of integers
of a totally imaginary field, for which `SK₁(A, I)` is nontrivial for small `I`.

Both follow from the triviality of the universal Mennicke group
(`NumberField.subsingleton_mennickeGroup`, `NumberField.subsingleton_mennickeGroup_top`), as
`C_I ≃* SK₁(A, I)`.

## Main results

* `NumberField.specialAlgebraicK1_eq_bot`: `SK₁(A) = 1`.
* `NumberField.elementarySubgroup_eq_ker_det`: `Eₙ(A) = SLₙ(A)` for `n ≥ 3`.
* `NumberField.subsingleton_specialIdealAlgebraicK1`: `SK₁(A, I) = 1` if `K` has a real place or if
  some prime of `𝓞 K` generates the unit ideal of `A`.
* `NumberField.commutator_eq_ker_map_quotientMk`: under the same condition
  `⁅Eₙ(A), SLₙ(A, I)⁆ = SLₙ(A, I)` for `n ≥ 3`.
* `NumberField.specialAlgebraicK1_integer_eq_bot`,
  `NumberField.elementarySubgroup_integer_eq_ker_det`,
  `NumberField.subsingleton_specialIdealAlgebraicK1_integer`,
  `NumberField.commutator_eq_ker_map_quotientMk_integer`: the same for rings of `S`-integers, where
  the condition is that `K` has a real place or that `S` is not empty.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Theorem 4.1 and Corollary
  4.3, pp. 94–96.
* P. M. Cohn, *On the structure of the `GL₂` of a ring*, Publ. Math. IHÉS 30 (1966), 5–53, for the
  failure in size two.
-/

public section

open Ideal IsDedekindDomain Matrix TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section Localization

variable {A : Type*} [CommRing A] [Algebra (𝓞 K) A] (M : Submonoid (𝓞 K)) [IsLocalization M A]
include M

/-- **`SK₁` of an arithmetic ring vanishes**: `SK₁(A) = 1` for every localization `A` of the ring of
integers of a number field. The determinant is therefore an isomorphism `K₁(A) ≃* Aˣ`,
`TauCeti.AlgebraicK1.detEquiv`. -/
theorem specialAlgebraicK1_eq_bot : specialAlgebraicK1 A = ⊥ := by
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  have := subsingleton_mennickeGroup_top M (A := A)
  exact specialAlgebraicK1_eq_bot_of_subsingleton_mennickeGroup_top
    (hasStableRangeLE_two_of_dimensionLEOne A)

/-- **Elementary generation over an arithmetic ring**: for a localization `A` of the ring of
integers of a number field, an invertible matrix over `A` of size at least three is a product of
elementary matrices exactly when its determinant is one. -/
theorem elementarySubgroup_eq_ker_det {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n) : elementarySubgroup n A = GeneralLinearGroup.det.ker := by
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  exact elementarySubgroup_eq_ker_det_of_specialAlgebraicK1_eq_bot
    (hasStableRangeLE_two_of_dimensionLEOne A) (specialAlgebraicK1_eq_bot M) hn

variable (hK : (∃ w : InfinitePlace K, w.IsReal) ∨
  ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤)
include hK

/-- **Relative `SK₁` of an arithmetic ring vanishes** if the number field `K` has a real place, or
if some prime of `𝓞 K` generates the unit ideal of the localization `A`. -/
theorem subsingleton_specialIdealAlgebraicK1 (I : Ideal A) :
    Subsingleton (specialIdealAlgebraicK1 I.toTwoSided) := by
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  have := subsingleton_mennickeGroup M hK (I := I)
  exact (specialIdealAlgebraicK1.ofMennickeGroup_surjective
    (hasStableRangeLE_two_of_dimensionLEOne A)).subsingleton

/-- **Congruence matrices are products of commutators.** Let `A` be a localization of `𝓞 K`, where
`K` has a real place or some prime of `𝓞 K` generates the unit ideal of `A`. For `n ≥ 3`, the
matrices of `SLₙ(A)` congruent to `1` modulo an ideal `I` form the commutator subgroup
`⁅Eₙ(A), SLₙ(A, I)⁆`. -/
theorem commutator_eq_ker_map_quotientMk (I : Ideal A) {n : ℕ} (hn : 3 ≤ n) :
    ⁅(elementarySubgroup (Fin n) A).comap SpecialLinearGroup.toGL,
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ =
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker := by
  refine le_antisymm (Subgroup.commutator_le_right _ _) fun g hg ↦ ?_
  rcases subsingleton_or_nontrivial A with _ | _
  · rw [show g = 1 from SpecialLinearGroup.ext _ _ fun _ _ ↦ Subsingleton.elim _ _]
    exact one_mem _
  have := IsLocalization.isDedekindDomain_of_nontrivial M A
  have := subsingleton_specialIdealAlgebraicK1 M hK I
  exact (specialIdealAlgebraicK1.mkSL_eq_one_iff_mem_commutator hn (g := ⟨g, hg⟩)).mp
    (Subsingleton.elim _ _)

end Localization

/-! ### Rings of `S`-integers -/

section SInteger

variable (S : Set (HeightOneSpectrum (𝓞 K)))

/-- The ring of `S`-integers of a number field is a localization of the ring of integers, since the
class group is finite. -/
private theorem isLocalization_integer :
    IsLocalization (Localization.submonoid S) (S.integer K) := by
  have : Fact (IsMulTorsion (ClassGroup (𝓞 K))) := ⟨isMulTorsion_of_finite⟩
  exact isLocalizationSInteger (𝓞 K) S K

variable {S} in
private theorem exists_map_eq_top (hK : (∃ w : InfinitePlace K, w.IsReal) ∨ S.Nonempty) :
    (∃ w : InfinitePlace K, w.IsReal) ∨ ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.map (algebraMap (𝓞 K) (S.integer K)) = ⊤ := by
  have : Fact (IsMulTorsion (ClassGroup (𝓞 K))) := ⟨isMulTorsion_of_finite⟩
  have := isLocalization_integer S
  refine hK.imp_right fun ⟨v, hv⟩ ↦ ⟨v, ?_⟩
  obtain ⟨m, hm, hmv⟩ := exists_mem_submonoid_mem_asIdeal S hv
  exact eq_top_of_isUnit_mem _ (mem_map_of_mem _ hmv)
    (IsLocalization.map_units (S.integer K) ⟨m, hm⟩)

/-- **`SK₁` of a ring of `S`-integers vanishes**, for every set `S` of primes of a number field. -/
theorem specialAlgebraicK1_integer_eq_bot : specialAlgebraicK1 (S.integer K) = ⊥ :=
  have := isLocalization_integer S
  specialAlgebraicK1_eq_bot (Localization.submonoid S)

/-- **Elementary generation over the `S`-integers of a number field**: for every set `S` of primes,
an invertible matrix of size at least three over the ring of `S`-integers is a product of elementary
matrices exactly when its determinant is one. -/
theorem elementarySubgroup_integer_eq_ker_det {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n) :
    elementarySubgroup n (S.integer K) = GeneralLinearGroup.det.ker :=
  have := isLocalization_integer S
  elementarySubgroup_eq_ker_det (Localization.submonoid S) hn

variable {S} (hK : (∃ w : InfinitePlace K, w.IsReal) ∨ S.Nonempty)
include hK

/-- **Relative `SK₁` of a ring of `S`-integers vanishes** if the number field has a real place or if
`S` is not empty. -/
theorem subsingleton_specialIdealAlgebraicK1_integer (I : Ideal (S.integer K)) :
    Subsingleton (specialIdealAlgebraicK1 I.toTwoSided) :=
  have := isLocalization_integer S
  subsingleton_specialIdealAlgebraicK1 (Localization.submonoid S) (exists_map_eq_top hK) I

/-- **Congruence matrices over the `S`-integers are products of commutators**: if the number field
has a real place or if `S` is not empty, then for `n ≥ 3` the matrices of determinant one congruent
to `1` modulo an ideal `I` form the commutator subgroup `⁅Eₙ(A), SLₙ(A, I)⁆`, for `A` the ring of
`S`-integers. -/
theorem commutator_eq_ker_map_quotientMk_integer (I : Ideal (S.integer K)) {n : ℕ} (hn : 3 ≤ n) :
    ⁅(elementarySubgroup (Fin n) (S.integer K)).comap SpecialLinearGroup.toGL,
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ =
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker :=
  have := isLocalization_integer S
  commutator_eq_ker_map_quotientMk (Localization.submonoid S) (exists_map_eq_top hK) I hn

end SInteger

end NumberField
