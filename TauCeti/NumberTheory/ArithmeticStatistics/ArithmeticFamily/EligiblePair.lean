/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.EllipticCurve

/-!
# Eligible invariant pairs as an arithmetic family

A pair `(I, J)` of integers is eligible when it is the pair of invariants of an integral binary
quartic form (`TauCeti.BinaryQuartic.IsEligible`). Bhargava and Shankar count integral binary
quartic forms, and through them `2`-Selmer elements of elliptic curves, fibred over the eligible
pairs ordered by the height `H(I, J) = max (|I|³, J²/4)`. This file packages these pairs as an
arithmetic family and connects it with the family of elliptic curves over `ℚ`.

The curve `E : y² = x³ + Ax + B` of the family of elliptic curves over `ℚ` (a minimal pair) has the
eligible invariant pair `(-3A, -27B)`. This map is injective, and the height of the pair is the
invariant height `H'(E) = 27/4 · max (4|A|³, 27B²)` of the curve. So the family of curves ordered by
`H'` is the pullback of the family of eligible pairs, and counting the pairs coming from a set of
curves is counting those curves. The map is not surjective: the invariants of a curve lie in
`3ℤ × 27ℤ`, while for instance `(1, 2)`, the pair of `x³y - x²y²`, is eligible.

Eligible pairs include degenerate ones, with `4I³ = J²`. The three eligible pairs of height at
most one, `(0, 0)` and `(1, ±2)`, are all of this kind.

## Main definitions

* `TauCeti.BinaryQuartic.eligibleFamily`: the eligible pairs, ordered by `H(I, J)`.
* `TauCeti.BinaryQuartic.ofCurve`: a curve `E_{A,B}` of the family of elliptic curves over `ℚ`
  goes to its eligible invariant pair `(-3A, -27B)`.

## Main results

* `TauCeti.BinaryQuartic.image_val_setOf_height_eligibleFamily_le_one` and
  `TauCeti.BinaryQuartic.count_eligibleFamily_univ_one`: exactly three eligible pairs have height
  at most one, namely `(0, 0)`, `(1, 2)` and `(1, -2)`.
* `TauCeti.BinaryQuartic.ofCurve_injective`: distinct curves have distinct invariant pairs.
* `TauCeti.BinaryQuartic.twentySeven_mul_height_eq_four_mul_height_ofCurve`:
  `27 H(E) = 4 H(ofCurve E)`.
* `TauCeti.BinaryQuartic.eligibleFamily_comap_ofCurve`: the family of curves ordered by the
  invariant height is the pullback of `eligibleFamily` along `ofCurve`, and
  `TauCeti.BinaryQuartic.count_eligibleFamily_image_ofCurve` compares the counts.
* `TauCeti.BinaryQuartic.not_surjective_ofCurve`: not every eligible pair comes from a curve.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §1.1, §2,
  (3)–(6), Theorem 1.7 and Proposition 2.10, and §3, (48)–(49).
-/

public section

namespace TauCeti

namespace BinaryQuartic

open EllipticFamily

/-- **The arithmetic family of eligible pairs**: the pairs `(I, J)` of invariants of integral
binary quartic forms, ordered by the height `H(I, J) = max (|I|³, J²/4)`. The height is Northcott
on all of `ℤ × ℤ`, hence on the eligible pairs. -/
noncomputable def eligibleFamily : ArithmeticFamily {p : ℤ × ℤ // IsEligible p.1 p.2} where
  height p := pairHeight (p.val.1 : ℝ) (p.val.2 : ℝ)
  northcott :=
    haveI := Filter.tendstoCofinite_of_injective
      (Subtype.val_injective (p := fun p : ℤ × ℤ ↦ IsEligible p.1 p.2))
    Northcott.comp_of_finite_fibers Subtype.val fun p : ℤ × ℤ ↦ pairHeight (p.1 : ℝ) (p.2 : ℝ)

/-- The height of an eligible pair `(I, J)` in `eligibleFamily` is `H(I, J)`. -/
@[simp]
theorem height_eligibleFamily (p : {p : ℤ × ℤ // IsEligible p.1 p.2}) :
    eligibleFamily.height p = pairHeight ((p : ℤ × ℤ).1 : ℝ) ((p : ℤ × ℤ).2 : ℝ) :=
  (rfl)

/-- **The eligible pairs of height at most one** are `(0, 0)`, the pair of `x⁴`, and `(1, ±2)`, the
pairs of `x³y ∓ x²y²`; all three are degenerate, with `4I³ = J²`. -/
theorem isEligible_and_pairHeight_le_one_iff {I J : ℤ} :
    IsEligible I J ∧ pairHeight (I : ℝ) (J : ℝ) ≤ 1 ↔
      (I, J) = (0, 0) ∨ (I, J) = (1, 2) ∨ (I, J) = (1, -2) := by
  constructor
  · rintro ⟨hE, hH⟩
    -- `H(I, J) ≤ 1` confines the pair to the box `|I| ≤ 1`, `|J| ≤ 2`.
    have hI : |(I : ℝ)| ≤ 1 := by simpa using abs_le_rpow_of_pairHeight_le hH
    have hJ : |(J : ℝ)| ≤ 2 := by simpa using abs_le_two_mul_sqrt_of_pairHeight_le hH
    rw [abs_le] at hI hJ
    have hI₁ : -1 ≤ I := by exact_mod_cast hI.1
    have hI₂ : I ≤ 1 := by exact_mod_cast hI.2
    have hJ₁ : -2 ≤ J := by exact_mod_cast hJ.1
    have hJ₂ : J ≤ 2 := by exact_mod_cast hJ.2
    interval_cases I <;> interval_cases J <;> revert hE <;> decide
  · rintro (h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
      exact ⟨by decide, by norm_num [pairHeight_def]⟩

/-- **Exactly three eligible pairs have height at most one**: `(0, 0)`, `(1, 2)` and `(1, -2)`. -/
theorem image_val_setOf_height_eligibleFamily_le_one :
    Subtype.val '' {p | eligibleFamily.height p ≤ 1} = {(0, 0), (1, 2), (1, -2)} := by
  ext ⟨I, J⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, height_eligibleFamily, Subtype.exists,
    exists_and_right, exists_eq_right, exists_prop, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact isEligible_and_pairHeight_le_one_iff

/-- The number of eligible pairs of height at most one is three. -/
theorem count_eligibleFamily_univ_one : eligibleFamily.count Set.univ 1 = 3 := by
  rw [ArithmeticFamily.count_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  simp only [Set.mem_univ, true_and]
  rw [image_val_setOf_height_eligibleFamily_le_one, Set.ncard_eq_toFinset_card']
  rfl

/-! ### Eligible pairs of elliptic curves -/

/-- **The eligible invariant pair of an elliptic curve**: the member `E : y² = x³ + Ax + B` of the
family of elliptic curves over `ℚ` goes to its invariant pair `(-3A, -27B)`, which is eligible. -/
def ofCurve (E : Carrier) : {p : ℤ × ℤ // IsEligible p.1 p.2} :=
  ⟨(E.invI, E.invJ), E.isEligible_invI_invJ⟩

/-- The eligible pair of `E` is its invariant pair `(I(E), J(E)) = (-3A, -27B)`. -/
@[simp]
theorem coe_ofCurve (E : Carrier) : (ofCurve E : ℤ × ℤ) = (E.invI, E.invJ) :=
  (rfl)

/-- Distinct curves of the family have distinct eligible invariant pairs. -/
theorem ofCurve_injective : Function.Injective ofCurve := fun E F h ↦
  Carrier.invariants_injective <| by simpa using congrArg Subtype.val h

/-- `ofCurve` has finite fibres, so `eligibleFamily` can be pulled back along it. -/
instance instTendstoCofiniteOfCurve : Filter.TendstoCofinite ofCurve :=
  Filter.tendstoCofinite_of_injective ofCurve_injective

/-- The height of the eligible pair of `E` is the invariant height `H'(E)` of the curve. -/
theorem height_eligibleFamily_ofCurve (E : Carrier) :
    eligibleFamily.height (ofCurve E) = E.heightPrime := by
  simp [Carrier.heightPrime_def]

/-- **Quartic and curve heights**: the height `H(E) = max (4|A|³, 27B²)` of a curve and the height
of its eligible pair satisfy `27 H(E) = 4 H(ofCurve E)`. -/
theorem twentySeven_mul_height_eq_four_mul_height_ofCurve (E : Carrier) :
    27 * family.height E = 4 * eligibleFamily.height (ofCurve E) := by
  rw [height_family, height_eligibleFamily_ofCurve,
    E.twentySeven_mul_height_eq_four_mul_heightPrime]

/-- The family of elliptic curves over `ℚ` ordered by the invariant height `H'` is the pullback of
the family of eligible pairs along `ofCurve`. -/
theorem eligibleFamily_comap_ofCurve : eligibleFamily.comap ofCurve = familyPrime := by
  ext E
  rw [ArithmeticFamily.height_comap, height_familyPrime, height_eligibleFamily_ofCurve]

/-- Counting the eligible pairs of a set `S` of curves up to height `X` counts the curves of `S`
of invariant height `H' ≤ X`, that is of height `H ≤ 4X/27` (`EllipticFamily.count_familyPrime`). -/
theorem count_eligibleFamily_image_ofCurve (S : Set Carrier) (X : ℝ) :
    eligibleFamily.count (ofCurve '' S) X = familyPrime.count S X := by
  rw [eligibleFamily.count_image_of_injOn ofCurve_injective.injOn, eligibleFamily_comap_ofCurve]

/-- The eligible pair `(I, J)` of a curve has `3 ∣ I` and `27 ∣ J`. -/
theorem three_dvd_and_twentySeven_dvd_ofCurve (E : Carrier) :
    3 ∣ (ofCurve E : ℤ × ℤ).1 ∧ 27 ∣ (ofCurve E : ℤ × ℤ).2 := by
  simp only [coe_ofCurve, Carrier.invI_def, Carrier.invJ_def]
  exact ⟨⟨-E.model.a₄, by ring⟩, ⟨-E.model.a₆, by ring⟩⟩

/-- Not every eligible pair comes from a curve: `(1, 2)`, the pair of `x³y - x²y²`, does not. -/
theorem not_surjective_ofCurve : ¬Function.Surjective ofCurve := fun h ↦ by
  obtain ⟨E, hE⟩ := h ⟨(1, 2), by decide⟩
  have h3 := (three_dvd_and_twentySeven_dvd_ofCurve E).1
  rw [hE] at h3
  exact absurd h3 (by decide)

/-- The curve `y² = x³ - x`, the member `(A, B) = (-1, 0)`, has the eligible pair `(3, 0)`, of
height `27`. -/
example :
    let E := Carrier.ofNeZero (WeierstrassCurve.shortCurve (-1) 0)
      (WeierstrassCurve.IsMinimalPairNF.of_forall_le 1 (by simp) (by simp)
        fun ℓ hℓ hp ↦ absurd hp.two_le (by omega))
      (by simp)
    (ofCurve E : ℤ × ℤ) = (3, 0) ∧ eligibleFamily.height (ofCurve E) = 27 := by
  norm_num [Carrier.invI_def, Carrier.invJ_def, pairHeight_def]

end BinaryQuartic

end TauCeti
