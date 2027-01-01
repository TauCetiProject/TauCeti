/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.HodgeVector

/-!
# Parity of the weight, the type and the Hodge twist of a cyclotomic datum

Let `(A, B)` be a cyclotomic datum of degree `d` and weight `w`, and let `m_A`, `m_B` be the
multiplicities of `1` in `A` and `B`. The recorded heights of its zigzag walk are symmetric about
`(m_B - m_A - 1) / 2`, so for `d > 0` the least of them, `m`, satisfies `w + 1 = m_B - m_A - 2m`.
This file draws the consequences:

* the *first parity law*: for `d > 0`, the weight is even exactly when `m_A + m_B` is odd;
* the *second parity law*: if the weight is odd then the degree is even;
* the *type* of the datum, orthogonal for even weight and symplectic for odd weight. It is the
  type of the bilinear form carried by a motive of weight `w` which is self-dual up to a Tate
  twist, and by the second parity law symplectic data have even degree;
* the *Hodge twist* `δ = (w + 1 - m_A - m_B) / 2`. For `d > 0` the division is exact. For every
  datum `δ = -m - m_A`, which is nonnegative because the walk goes down to `-m_A`; the empty datum
  has `w = δ = 0`. The twist is the exponent for which `q ^ δ` times the finite hypergeometric sum
  over a field of `q` elements is the Frobenius trace of the motive with Hodge numbers
  `h^{p, w-p}`, `0 ≤ p ≤ w`.

The two parity laws hold for every parameter pair stable under negation, with the multiplicities
of the class `0` in place of `m_A` and `m_B`, and are proved in that form first.

## Main declarations

* `TauCeti.Hypergeometric.Parameters.even_weight_iff` and
  `TauCeti.Hypergeometric.Parameters.even_degree_of_odd_weight`: the parity laws for a pair stable
  under negation.
* `TauCeti.Hypergeometric.CyclotomicData.even_weight_iff` and
  `TauCeti.Hypergeometric.CyclotomicData.even_degree_of_odd_weight`: the parity laws for a
  cyclotomic datum.
* `TauCeti.Hypergeometric.MotiveType` and `TauCeti.Hypergeometric.CyclotomicData.type`: the type.
* `TauCeti.Hypergeometric.CyclotomicData.hodgeTwist`: the exponent `δ`, with
  `two_mul_hodgeTwist` (the division is exact for `d > 0`), `natCast_hodgeTwist`
  (`δ = -m - m_A`) and `hodgeTwist_swap`.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022).
* The LMFDB knowl `hgm.type`.
* Sage, the module `sage.modular.hypergeometric_motive` (F. Chapoton, K. Kedlaya), whose method
  `padic_H_value` carries the factor `q ^ δ`.
-/

public section

namespace TauCeti.Hypergeometric

namespace Parameters

variable (P : Parameters)

/-- For a pair stable under negation, the weight `w` and the least recorded height `m` satisfy
`w + 1 = β.count 0 - α.count 0 - 2m`. The hypothesis on the degree is needed: for the pair of
degree `0` the left side is `1` and the right side `0`. -/
theorem weight_add_one_of_neg_eq (hneg : -P = P) (hd : 0 < P.degree) :
    (P.weight : ℤ) + 1 = P.β.count 0 - P.α.count 0 - 2 * P.minHeight := by
  linarith [P.minHeight_add_maxHeight_of_neg_eq hneg hd, P.natCast_weight]

/-- **The first parity law**, for a pair stable under negation: the weight is even exactly when the
class `0` occurs an odd number of times in `α` and `β` together. The hypothesis on the degree is
needed: the pair of degree `0` has weight `0`. -/
theorem even_weight_iff (hneg : -P = P) (hd : 0 < P.degree) :
    Even P.weight ↔ Odd (P.α.count 0 + P.β.count 0) := by
  have h := P.weight_add_one_of_neg_eq hneg hd
  rw [Nat.even_iff, Nat.odd_iff]
  omega

/-- **The second parity law**, for a pair stable under negation: if the weight is odd, then the
degree is even. The Hodge numbers `h_0, …, h_w` then come in pairs `h_p = h_{w-p}` with
`p ≠ w - p`. -/
theorem even_degree_of_odd_weight (hneg : -P = P) (hw : Odd P.weight) : Even P.degree := by
  obtain ⟨k, hk⟩ := hw
  refine ⟨∑ p ∈ Finset.range (k + 1), P.hodgeNumber p, ?_⟩
  rw [← P.sum_range_hodgeNumber, show P.weight + 1 = k + 1 + (k + 1) by omega,
    Finset.sum_range_add, ← Finset.sum_range_reflect fun p ↦ P.hodgeNumber (k + 1 + p)]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  rw [P.hodgeNumber_symm hneg (by omega : p ≤ P.weight)]
  congr 1
  omega

end Parameters

/-- The type of a motive with a nondegenerate bilinear pairing: the pairing is symmetric for
`orthogonal` and alternating for `symplectic`. -/
inductive MotiveType
  /-- The pairing is symmetric. -/
  | orthogonal
  /-- The pairing is alternating. -/
  | symplectic
  deriving DecidableEq

namespace CyclotomicData

variable (D : CyclotomicData)

/-! ### The parity laws -/

/-- **The first parity law.** For a cyclotomic datum of positive degree, the weight is even exactly
when `1` occurs an odd number of times in `A` and `B` together. The hypothesis is needed: the empty
datum has weight `0` and `m_A + m_B = 0`. -/
theorem even_weight_iff (hd : 0 < D.degree) :
    Even D.weight ↔ Odd (D.multOneA + D.multOneB) := by
  rw [weight_def, D.toParameters.even_weight_iff D.neg_toParameters (by simpa using hd),
    count_zero_toParameters_α, count_zero_toParameters_β]

/-- **The second parity law.** A cyclotomic datum of odd weight has even degree. -/
theorem even_degree_of_odd_weight (hw : Odd D.weight) : Even D.degree := by
  rw [weight_def] at hw
  simpa using D.toParameters.even_degree_of_odd_weight D.neg_toParameters hw

/-! ### The type -/

/-- The type of a cyclotomic datum: orthogonal if its weight is even, symplectic if its weight is
odd. -/
noncomputable def type : MotiveType := if Even D.weight then .orthogonal else .symplectic

@[simp]
theorem type_eq_orthogonal_iff : D.type = .orthogonal ↔ Even D.weight := by
  simp [type]

@[simp]
theorem type_eq_symplectic_iff : D.type = .symplectic ↔ Odd D.weight := by
  simp [type]

/-- A cyclotomic datum is symplectic exactly when its weight is odd and its degree is even: by the
second parity law, odd weight forces even degree. -/
theorem type_eq_symplectic_iff_odd_weight_and_even_degree :
    D.type = .symplectic ↔ Odd D.weight ∧ Even D.degree := by
  rw [type_eq_symplectic_iff]
  exact ⟨fun hw ↦ ⟨hw, D.even_degree_of_odd_weight hw⟩, And.left⟩

/-- A symplectic cyclotomic datum has even degree. -/
theorem even_degree_of_type_eq_symplectic (h : D.type = .symplectic) : Even D.degree :=
  (D.type_eq_symplectic_iff_odd_weight_and_even_degree.1 h).2

/-- The empty datum has orthogonal type. -/
theorem type_of_degree_eq_zero (hd : D.degree = 0) : D.type = .orthogonal := by
  simp [D.weight_of_degree_eq_zero hd]

/-- Swapping `A` and `B` preserves the type. -/
@[simp]
theorem type_swap : D.swap.type = D.type := by
  simp [type]

/-! ### The Hodge twist -/

/-- The Hodge twist `δ = (w + 1 - m_A - m_B) / 2`. For positive degree neither the subtraction nor
the division truncates (`two_mul_hodgeTwist`); the empty datum has `δ = 0`. -/
noncomputable def hodgeTwist : ℕ := (D.weight + 1 - D.multOneA - D.multOneB) / 2

theorem hodgeTwist_def :
    D.hodgeTwist = (D.weight + 1 - D.multOneA - D.multOneB) / 2 := (rfl)

/-- The Hodge twist is `-m - m_A`, with `m` the least recorded height of the zigzag walk. -/
theorem natCast_hodgeTwist :
    (D.hodgeTwist : ℤ) = -D.toParameters.minHeight - D.multOneA := by
  rcases Nat.eq_zero_or_pos D.degree with hd | hd
  · obtain ⟨hA, hB⟩ := D.degree_eq_zero_iff.1 hd
    simp [hodgeTwist_def, D.weight_of_degree_eq_zero hd, ← count_one_A, ← count_one_B, hA, hB,
      D.toParameters.minHeight_of_degree_eq_zero (by simpa using hd)]
  have h₁ := D.toParameters.weight_add_one_of_neg_eq D.neg_toParameters (by simpa using hd)
  have h₂ := D.toParameters.minHeight_le_neg_count_zero
  rw [count_zero_toParameters_α] at h₁ h₂
  rw [count_zero_toParameters_β, ← weight_def] at h₁
  rw [hodgeTwist_def]
  omega

/-- If `1 ∉ A`, the Hodge twist is minus the least recorded height of the zigzag walk. -/
theorem hodgeTwist_eq_neg_minHeight (hA : 1 ∉ D.A) :
    (D.hodgeTwist : ℤ) = -D.toParameters.minHeight := by
  rw [natCast_hodgeTwist, D.multOneA_eq_zero_iff.2 hA, Nat.cast_zero, sub_zero]

/-- The division defining the Hodge twist is exact: `2δ + m_A + m_B = w + 1`. The hypothesis is
needed: for the empty datum the left side is `0` and the right side `1`. -/
theorem two_mul_hodgeTwist (hd : 0 < D.degree) :
    2 * D.hodgeTwist + D.multOneA + D.multOneB = D.weight + 1 := by
  have h₁ := D.toParameters.weight_add_one_of_neg_eq D.neg_toParameters (by simpa using hd)
  rw [count_zero_toParameters_α, count_zero_toParameters_β, ← weight_def] at h₁
  have h₂ := D.natCast_hodgeTwist
  omega

/-- The empty datum has Hodge twist `0`. -/
theorem hodgeTwist_of_degree_eq_zero (hd : D.degree = 0) : D.hodgeTwist = 0 := by
  rw [hodgeTwist_def, D.weight_of_degree_eq_zero hd]
  omega

/-- Swapping `A` and `B` preserves the Hodge twist. -/
@[simp]
theorem hodgeTwist_swap : D.swap.hodgeTwist = D.hodgeTwist := by
  rw [hodgeTwist_def, hodgeTwist_def, weight_swap, multOneA_swap, multOneB_swap, Nat.sub_right_comm]

/-! ### Examples -/

/-- The Legendre datum `A = [2, 2]`, `B = [1, 1]` has weight `1`, symplectic type and Hodge
twist `0`. -/
example (hA : D.A = {2, 2}) (hB : D.B = {1, 1}) :
    D.weight = 1 ∧ D.type = .symplectic ∧ D.hodgeTwist = 0 := by
  have hd : D.degree = 2 := by simp [← sum_map_totient_A, hA]
  have hmA : D.multOneA = 0 := by simp [← count_one_A, hA]
  have hmB : D.multOneB = 2 := by simp [← count_one_B, hB]
  have h₁ := D.weight_lt_degree (by omega)
  have h₂ := D.two_mul_hodgeTwist (by omega)
  have hw : D.weight = 1 := by omega
  exact ⟨hw, by simp [hw], by omega⟩

/-- The datum `A = [2, 2]`, `B = [4]` has weight `1`, symplectic type and Hodge
twist `1`. -/
example (hA : D.A = {2, 2}) (hB : D.B = {4}) :
    D.weight = 1 ∧ D.type = .symplectic ∧ D.hodgeTwist = 1 := by
  have hd : D.degree = 2 := by simp [← sum_map_totient_A, hA]
  have hmA : D.multOneA = 0 := by simp [← count_one_A, hA]
  have hmB : D.multOneB = 0 := by simp [← count_one_B, hB]
  have h₁ := D.weight_lt_degree (by omega)
  have h₂ := D.two_mul_hodgeTwist (by omega)
  have hw : D.weight = 1 := by omega
  exact ⟨hw, by simp [hw], by omega⟩

end CyclotomicData

end TauCeti.Hypergeometric
