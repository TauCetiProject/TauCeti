/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.HodgeVector
import TauCeti.NumberTheory.SatoTate.Hodge.Numbers

/-!
# Parity laws, the Hodge-normalisation exponent and the motive type

This file proves the two parity laws for hypergeometric cyclotomic data and defines the
Hodge-normalisation exponent `δ` and the orthogonal/symplectic type.

For a parameter pair stable under negation and of positive degree, the recorded heights satisfy
`minHeight + maxHeight = β.count 0 - α.count 0 - 1` (Hodge symmetry, `Parameters`). Since
`weight = maxHeight - minHeight`, the parity of the weight is the parity of this sum, which gives
the first parity law. The second parity law follows from the symmetry of the Hodge numbers: in odd
weight the involution `p ↦ w - p` has no fixed point, so the Hodge numbers pair up and their sum,
the degree, is even.

In a cyclotomic datum `(A, B)`, the index `1` occurs in at most one of `A` and `B`, with arbitrary
multiplicity within each. Writing `m_A` and `m_B` for these multiplicities, the twist
`δ = (w + 1 - m_A - m_B) / 2` is the exponent of `q` used to normalise finite hypergeometric sums
by `q^δ`. `hodgeTwist` is defined by natural-number division; on the empty datum the numerator is
`1`, so it returns `0`. For positive degree the division is exact (`two_mul_hodgeTwist`).

## Main results

* `TauCeti.Hypergeometric.Parameters.even_weight_iff_odd_count_zero`
* `TauCeti.Hypergeometric.Parameters.even_degree_of_odd_weight`
* `TauCeti.Hypergeometric.CyclotomicData.even_weight_iff`
* `TauCeti.Hypergeometric.CyclotomicData.hodgeTwist`, `hodgeTwist_def`, `two_mul_hodgeTwist`,
  `hodgeTwist_eq_neg_minHeight`, `hodgeTwist_eq_maxHeight_add_one`, `hodgeTwist_default` and
  `hodgeTwist_swap`
* `TauCeti.Hypergeometric.CyclotomicData.even_degree_of_odd_weight`
* `TauCeti.Hypergeometric.CyclotomicData.MotiveType`, `type`, `type_def`,
  `type_eq_orthogonal_iff`, `type_eq_symplectic_iff`, `type_symplectic_iff`, `type_default` and
  `type_swap`

## References

* NIST DLMF, §15; D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer.
  Math. Soc. 69 (2022), §2.
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*.
-/

public section

open scoped BigOperators

namespace TauCeti.Hypergeometric

namespace Parameters

/-- **First parity law for negation-stable parameter pairs.**  If `-P = P` and `0 < P.degree`,
then `weight` is even exactly when the total number of zero classes in `α` and `β` is odd. Both
hypotheses are needed: the empty pair has zero weight and even zero count, and a pair whose
negation is not itself can have even weight with an even zero count. -/
theorem even_weight_iff_odd_count_zero {P : Parameters} (hneg : -P = P) (hd : 0 < P.degree) :
    Even P.weight ↔ Odd (P.α.count 0 + P.β.count 0) := by
  have hsum : P.minHeight + P.maxHeight = P.β.count 0 - P.α.count 0 - 1 :=
    P.minHeight_add_maxHeight_of_neg_eq hneg hd
  have hweight : Even P.weight ↔ Even (P.minHeight + P.maxHeight) := by
    rw [← Int.even_natCast P.weight, P.natCast_weight, Int.even_sub, ← Int.even_add,
      add_comm P.maxHeight P.minHeight]
  rw [hweight, hsum, Int.even_sub_one, Int.even_sub, Int.even_natCast, Int.even_natCast,
    ← Nat.not_even_iff_odd, Nat.even_add]
  exact not_congr iff_comm

/-- **Second parity law for negation-stable parameter pairs.**  If `-P = P` and `P.weight` is
odd, then `P.degree` is even. The proof views the Hodge numbers of `P` as a
`SatoTate.HodgeNumbers` and applies `SatoTate.HodgeNumbers.even_of_odd_weight`; negation
stability supplies the symmetry of the Hodge numbers. -/
theorem even_degree_of_odd_weight {P : Parameters} (hneg : -P = P) (hw : Odd P.weight) :
    Even P.degree := by
  let H : SatoTate.HodgeNumbers P.weight P.degree :=
    { h := fun p ↦ P.hodgeNumber p.val
      sum_eq := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ P.hodgeNumber i) (P.weight + 1)]
        exact P.sum_range_hodgeNumber
      symm := by
        intro _ p
        rw [Fin.val_rev]
        have hp : (P.weight + 1) - (p.val + 1) = P.weight - p.val := by omega
        rw [hp]
        exact P.hodgeNumber_symm hneg (Nat.le_of_lt_succ p.isLt) }
  exact SatoTate.HodgeNumbers.even_of_odd_weight H hw

end Parameters

namespace CyclotomicData

variable (D : CyclotomicData)

/-- **First parity law.**  For a positive-degree cyclotomic datum, `weight` is even iff
`m_A + m_B` is odd. The positive-degree hypothesis is needed: the empty datum has even weight
and even `m_A + m_B`. -/
theorem even_weight_iff (hd : 0 < D.degree) :
    Even D.weight ↔ Odd (D.multOneA + D.multOneB) := by
  have hd' : 0 < D.toParameters.degree := by
    simpa [degree_toParameters] using hd
  have h := Parameters.even_weight_iff_odd_count_zero (P := D.toParameters)
    D.neg_toParameters hd'
  rw [CyclotomicData.weight_def]
  simpa only [toParameters_α, toParameters_β, count_primitiveClasses, addOrderOf_zero,
    count_one_A, count_one_B] using h

/-! ### The Hodge-normalisation exponent -/

/-- The Hodge-normalisation exponent `δ = (w + 1 - m_A - m_B) / 2`, the power of `q` normalising
finite hypergeometric sums. It is defined by natural-number division, so it is `0` on the empty
datum; for positive degree the division is exact (`two_mul_hodgeTwist`). -/
noncomputable def hodgeTwist : ℕ := (D.weight + 1 - D.multOneA - D.multOneB) / 2

/-- The defining formula of `hodgeTwist`. -/
theorem hodgeTwist_def :
    D.hodgeTwist = (D.weight + 1 - D.multOneA - D.multOneB) / 2 := (rfl)

/-- On the empty datum, `hodgeTwist` is `0`: the numerator is `1`, and natural-number division
truncates it to `0`. -/
@[simp]
theorem hodgeTwist_default : (default : CyclotomicData).hodgeTwist = 0 := by
  rw [hodgeTwist_def]
  simp [weight_default]

/-- The shared integer identity behind the Hodge twist. For positive degree,
`w + 1 - m_A - m_B` is both `-2 (minHeight + m_A)` and `2 (maxHeight + 1 - m_B)`. -/
private theorem hodgeTwist_int_identity (hd : 0 < D.degree) :
    (D.weight : ℤ) + 1 - D.multOneA - D.multOneB =
        -2 * (D.toParameters.minHeight + D.multOneA) ∧
      (D.weight : ℤ) + 1 - D.multOneA - D.multOneB =
        2 * (D.toParameters.maxHeight + 1 - D.multOneB) := by
  have hd' : 0 < D.toParameters.degree := by
    simpa [degree_toParameters] using hd
  have hsum : D.toParameters.minHeight + D.toParameters.maxHeight =
      D.toParameters.β.count 0 - D.toParameters.α.count 0 - 1 :=
    D.toParameters.minHeight_add_maxHeight_of_neg_eq D.neg_toParameters hd'
  have hw : (D.weight : ℤ) = D.toParameters.maxHeight - D.toParameters.minHeight := by
    rw [CyclotomicData.weight_def]
    exact D.toParameters.natCast_weight
  have ha : (D.toParameters.α.count 0 : ℤ) = D.multOneA := by
    simp only [toParameters_α, count_primitiveClasses, addOrderOf_zero, count_one_A]
  have hb : (D.toParameters.β.count 0 : ℤ) = D.multOneB := by
    simp only [toParameters_β, count_primitiveClasses, addOrderOf_zero, count_one_B]
  constructor <;> (rw [hw, ← ha, ← hb]; linarith)

/-- For every cyclotomic datum, `minHeight + m_A ≤ 0`: if `1 ∉ A`, then `m_A = 0` and
`minHeight ≤ 0`; if `1 ∉ B`, then `m_B = 0`, so `minHeight + maxHeight = -m_A - 1` and
`-1 ≤ maxHeight` give `minHeight + m_A = -maxHeight - 1 ≤ 0`. -/
private theorem minHeight_add_multOneA_nonpos :
    D.toParameters.minHeight + (D.multOneA : ℤ) ≤ 0 := by
  rcases Nat.eq_zero_or_pos D.degree with hd0 | hd
  · have hdP : D.toParameters.degree = 0 := by
      simpa [degree_toParameters] using hd0
    have hmin : D.toParameters.minHeight = 0 :=
      D.toParameters.minHeight_of_degree_eq_zero hdP
    have hA : D.A = 0 := (D.degree_eq_zero_iff.1 hd0).1
    have hmA : D.multOneA = 0 := by
      rw [← D.count_one_A, hA]
      simp
    simp [hmin, hmA]
  · have hd' : 0 < D.toParameters.degree := by
      simpa [degree_toParameters] using hd
    have hsum : D.toParameters.minHeight + D.toParameters.maxHeight =
        D.toParameters.β.count 0 - D.toParameters.α.count 0 - 1 :=
      D.toParameters.minHeight_add_maxHeight_of_neg_eq D.neg_toParameters hd'
    have ha : (D.toParameters.α.count 0 : ℤ) = D.multOneA := by
      simp only [toParameters_α, count_primitiveClasses, addOrderOf_zero, count_one_A]
    have hb : (D.toParameters.β.count 0 : ℤ) = D.multOneB := by
      simp only [toParameters_β, count_primitiveClasses, addOrderOf_zero, count_one_B]
    rcases Nat.mul_eq_zero.1 D.multOneA_mul_multOneB_eq_zero with hA | hB
    · simpa [hA] using D.toParameters.minHeight_le_zero
    · have hmax : -1 ≤ D.toParameters.maxHeight := D.toParameters.neg_one_le_maxHeight
      rw [← ha]
      rw [hB] at hb
      omega

/-- For positive degree, the division in the definition of `hodgeTwist` is exact:
`2δ + m_A + m_B = w + 1`. The positive-degree hypothesis is needed: the empty datum has `δ = 0`,
`m_A = m_B = 0` and `w + 1 = 1`. -/
theorem two_mul_hodgeTwist (hd : 0 < D.degree) :
    2 * D.hodgeTwist + D.multOneA + D.multOneB = D.weight + 1 := by
  have hid := hodgeTwist_int_identity (D := D) hd
  have hnonpos := minHeight_add_multOneA_nonpos (D := D)
  let k : ℤ := -(D.toParameters.minHeight + (D.multOneA : ℤ))
  have hk : 0 ≤ k := by dsimp [k]; omega
  have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  have hN : D.weight + 1 - D.multOneA - D.multOneB = 2 * k.toNat := by
    omega
  have hδ : D.hodgeTwist = k.toNat := by
    rw [hodgeTwist_def, hN, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [hδ, hkcast]
  dsimp [k]
  linarith [hid.1]

/-- For `1 ∉ A`, the Hodge-normalisation exponent is minus the least recorded height. No
positive-degree hypothesis is needed: for the empty datum both sides are `0`. -/
theorem hodgeTwist_eq_neg_minHeight (hA : 1 ∉ D.A) :
    (D.hodgeTwist : ℤ) = -D.toParameters.minHeight := by
  have hA0 : D.multOneA = 0 := D.multOneA_eq_zero_iff.mpr hA
  rcases Nat.eq_zero_or_pos D.degree with hd0 | hd
  · have hdP : D.toParameters.degree = 0 := by
      simpa [degree_toParameters] using hd0
    have hmin0 : D.toParameters.minHeight = 0 :=
      D.toParameters.minHeight_of_degree_eq_zero hdP
    have hw0 : D.weight = 0 := by
      rw [CyclotomicData.weight_def, D.toParameters.weight_of_degree_eq_zero hdP]
    have hBeq : D.B = 0 := (D.degree_eq_zero_iff.1 hd0).2
    have hB0 : D.multOneB = 0 := by
      rw [← D.count_one_B]
      simp [hBeq]
    rw [hodgeTwist_def, hw0, hA0, hB0, hmin0]
    norm_num
  · have hid := hodgeTwist_int_identity (D := D) hd
    have hN : (D.weight : ℤ) + 1 - D.multOneA - D.multOneB =
        -2 * D.toParameters.minHeight := by
      rw [hid.1, hA0]
      ring
    have htw := congrArg (Nat.cast : ℕ → ℤ) (two_mul_hodgeTwist (D := D) hd)
    push_cast at htw
    rw [hA0] at hN htw
    omega

/-- For positive degree and `1 ∉ B`, the Hodge-normalisation exponent is the greatest recorded
height plus one. Both hypotheses are needed: the empty datum has `hodgeTwist = 0` and
`maxHeight + 1 = 1`, while for `A = {4}`, `B = {1, 2}` the twist is `0` and `maxHeight + 1 = 1`. -/
theorem hodgeTwist_eq_maxHeight_add_one (hd : 0 < D.degree) (hB : 1 ∉ D.B) :
    (D.hodgeTwist : ℤ) = D.toParameters.maxHeight + 1 := by
  have hB0 : D.multOneB = 0 := D.multOneB_eq_zero_iff.mpr hB
  have hid := hodgeTwist_int_identity (D := D) hd
  have hN : (D.weight : ℤ) + 1 - D.multOneA - D.multOneB =
      2 * (D.toParameters.maxHeight + 1) := by
    simpa [hB0] using hid.2
  have htw := congrArg (Nat.cast : ℕ → ℤ) (two_mul_hodgeTwist (D := D) hd)
  push_cast at htw
  rw [hB0] at hN htw
  omega

/-- Swapping the datum exchanges the two copies-of-`1` multiplicities and preserves the weight,
so it preserves the Hodge-normalisation exponent. -/
@[simp]
theorem hodgeTwist_swap : D.swap.hodgeTwist = D.hodgeTwist := by
  rw [hodgeTwist_def, hodgeTwist_def]
  simp only [multOneA_swap, multOneB_swap, weight_swap]
  congr 1
  omega

/-! ### The second parity law and the type -/

/-- **Second parity law.**  For a cyclotomic datum, odd weight forces even degree. -/
theorem even_degree_of_odd_weight (hw : Odd D.weight) : Even D.degree := by
  have hw' : Odd D.toParameters.weight := by
    simpa [CyclotomicData.weight_def] using hw
  have h := Parameters.even_degree_of_odd_weight (P := D.toParameters)
    D.neg_toParameters hw'
  simpa [degree_toParameters] using h

/-- The orthogonal/symplectic type of a hypergeometric motive. -/
inductive MotiveType
  /-- The orthogonal type, arising in even weight. -/
  | orthogonal
  /-- The symplectic type, arising in odd weight. -/
  | symplectic
  deriving DecidableEq

/-- The type of a cyclotomic datum (the LMFDB knowl `hgm.type`): orthogonal for even weight and
symplectic for odd weight. -/
noncomputable def type : MotiveType := if Even D.weight then .orthogonal else .symplectic

/-- The defining formula of `type`. -/
theorem type_def : D.type = if Even D.weight then .orthogonal else .symplectic := (rfl)

/-- A cyclotomic datum has orthogonal type exactly when its weight is even. -/
@[simp]
theorem type_eq_orthogonal_iff : D.type = .orthogonal ↔ Even D.weight := by
  rw [type_def]
  by_cases h : Even D.weight <;> simp [h]

/-- A cyclotomic datum has symplectic type exactly when its weight is odd. -/
@[simp]
theorem type_eq_symplectic_iff : D.type = .symplectic ↔ Odd D.weight := by
  rw [type_def]
  by_cases h : Even D.weight
  · have ho : ¬ Odd D.weight := fun hw ↦ (Nat.not_even_iff_odd.mpr hw) h
    simp [h, ho]
  · have ho : Odd D.weight := Nat.not_even_iff_odd.mp h
    simp [h, ho]

/-- A cyclotomic datum has symplectic type exactly when its weight is odd and its degree is
even. -/
theorem type_symplectic_iff : D.type = .symplectic ↔ Odd D.weight ∧ Even D.degree := by
  rw [type_eq_symplectic_iff]
  exact ⟨fun hw ↦ ⟨hw, D.even_degree_of_odd_weight hw⟩, fun h ↦ h.1⟩

/-- The empty datum has orthogonal type, since its weight is `0`. -/
@[simp]
theorem type_default : (default : CyclotomicData).type = .orthogonal := by
  rw [type_def]
  simp [weight_default]

/-- Swapping the datum preserves the weight, hence the orthogonal/symplectic type. -/
@[simp]
theorem type_swap : D.swap.type = D.type := by
  rw [type_def, type_def, weight_swap]

end CyclotomicData

end TauCeti.Hypergeometric
