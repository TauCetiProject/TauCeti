/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Hodge.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity laws, Hodge twist, and motive type

For a negation-stable parameter pair of positive degree, the height-reflection identity
`minHeight + maxHeight = β.count 0 - α.count 0 - 1` yields both parity laws and the Hodge
twist `δ`:

* **First parity law**: `w` is even if and only if `m_A + m_B` is odd, where `m_A`, `m_B` are the
  multiplicities of `1` in `A`, `B` (the multiplicities of `0` in `α`, `β`). Consequently
  `w + 1 - m_A - m_B` is even and nonnegative, defining the Hodge-normalisation exponent
  `δ = (w + 1 - m_A - m_B) / 2`, which satisfies `2δ + m_A + m_B = w + 1`, `δ(swap D) = δ(D)`,
  and `δ = -minHeight` whenever `1 ∉ A`.
* **Second parity law and type**: when `w` is odd, `m_A + m_B` is even; disjointness forces both
  `m_A` and `m_B` to be even, and pairing non-`2`-torsion classes with their negatives modulo the
  unique nonzero `2`-torsion class `1/2` forces the degree `d` to be even. The LMFDB type is
  `MotiveType.orthogonal` when `w` is even and `MotiveType.symplectic` when `w` is odd.

## Main declarations

* `TauCeti.Hypergeometric.Parameters.minHeight_add_count_zero_nonpos`,
  `TauCeti.Hypergeometric.Parameters.count_zero_add_count_zero_le_weight_add_one`,
  `TauCeti.Hypergeometric.Parameters.even_weight_iff_odd_count_zero`,
  `TauCeti.Hypergeometric.Parameters.even_degree_of_odd_weight`: multiplicity bounds and the two
  parity laws for negation-stable parameter pairs.
* `TauCeti.Hypergeometric.CyclotomicData.even_weight_iff`,
  `TauCeti.Hypergeometric.CyclotomicData.hodgeTwist`,
  `TauCeti.Hypergeometric.CyclotomicData.two_mul_hodgeTwist`,
  `TauCeti.Hypergeometric.CyclotomicData.hodgeTwist_eq_neg_minHeight`: the first parity law and
  Hodge twist for cyclotomic data.
* `TauCeti.Hypergeometric.MotiveType`, `TauCeti.Hypergeometric.CyclotomicData.type`,
  `TauCeti.Hypergeometric.CyclotomicData.even_degree_of_odd_weight`,
  `TauCeti.Hypergeometric.CyclotomicData.type_eq_symplectic_iff_odd_weight_and_even_degree`: the
  second parity law and the orthogonal/symplectic type of a cyclotomic datum.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022), §2.
* F. Beukers, H. Cohen and A. Mellit, *Finite hypergeometric functions*, Pure Appl. Math. Q. 11
  (2015), §1, §3.
-/

public section

namespace TauCeti.Hypergeometric

namespace Parameters

variable (P : Parameters)

/-! ### Parity laws for negation-stable parameter pairs -/

private theorem neg_count_zero_mem_recordedHeights (h0 : (0 : AddCircle (1 : ℚ)) ∈ P.α) :
    -(P.α.count 0 : ℤ) ∈ P.recordedHeights := by
  rw [P.mem_recordedHeights]
  have hc : 1 ≤ P.α.count 0 := Multiset.count_pos.mpr h0
  refine ⟨0, h0, P.α.count 0 - 1, Nat.sub_lt hc one_pos, ?_⟩
  rw [rep_zero, P.countingFunction_of_one_le le_rfl]
  push_cast [Nat.cast_sub hc]
  ring

/-- The least recorded height is at most `-α.count 0`. -/
theorem minHeight_add_count_zero_nonpos : P.minHeight + (P.α.count 0 : ℤ) ≤ 0 := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [P.minHeight_of_degree_eq_zero hd, (P.degree_eq_zero_iff.mp hd).1, Multiset.count_zero]
    norm_num
  by_cases h0 : (0 : AddCircle (1 : ℚ)) ∈ P.α
  · linarith [P.minHeight_le (P.neg_count_zero_mem_recordedHeights h0)]
  · rw [Multiset.count_eq_zero.mpr h0, Nat.cast_zero, add_zero]
    have hlen : 0 < P.sortedReps.length := by simpa [P.length_sortedReps] using hd
    by_cases hα0 : (P.sortedReps[0] : AddCircle (1 : ℚ)) ∈ P.α
    · exact P.minHeight_le
        (P.mem_recordedHeights_iff_exists_height.mpr ⟨0, hlen, hα0, P.height_zero⟩)
    · have h1 : P.height 1 = -1 := by
        rw [P.height_succ hlen, P.height_zero, P.step_of_notMem hα0, zero_add]
      obtain ⟨k, -, hk, hkh, hkh1⟩ := P.exists_height_eq_of_le_of_lt (h := -1) (b := 1)
        (by omega : 1 ≤ 2 * P.degree) (le_refl (2 * P.degree))
        (by omega) (by rw [P.height_two_mul_degree]; omega)
      have hmem : (-1 : ℤ) ∈ P.recordedHeights :=
        P.mem_recordedHeights_iff_exists_height_succ.mpr ⟨k, hk, hkh, hkh1⟩
      linarith [P.minHeight_le hmem]

/-- The least recorded height is nonpositive. -/
theorem minHeight_nonpos : P.minHeight ≤ 0 := by
  have := P.minHeight_add_count_zero_nonpos
  omega

private theorem count_zero_le_weight_add_one : P.α.count 0 ≤ P.weight + 1 := by
  by_cases h0 : (0 : AddCircle (1 : ℚ)) ∈ P.α
  · have hc : 1 ≤ P.α.count 0 := Multiset.count_pos.mpr h0
    have hmax_mem : (-1 : ℤ) ∈ P.recordedHeights := by
      rw [P.mem_recordedHeights]
      refine ⟨0, h0, 0, hc, ?_⟩
      rw [rep_zero, P.countingFunction_of_one_le le_rfl]
      ring
    have hmin := P.minHeight_le (P.neg_count_zero_mem_recordedHeights h0)
    have hmax := P.le_maxHeight hmax_mem
    have hw := P.natCast_weight
    omega
  · rw [Multiset.count_eq_zero.mpr h0]
    exact Nat.zero_le _

/-- The total multiplicity of `0` in `α + β` cannot exceed `w + 1`. -/
theorem count_zero_add_count_zero_le_weight_add_one :
    P.α.count 0 + P.β.count 0 ≤ P.weight + 1 := by
  by_cases h0 : (0 : AddCircle (1 : ℚ)) ∈ P.α
  · rw [Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α h0), add_zero]
    exact P.count_zero_le_weight_add_one
  · rw [Multiset.count_eq_zero.mpr h0, zero_add]
    simpa [swap_α, weight_swap] using P.swap.count_zero_le_weight_add_one

private theorem two_dvd_weight_add_one_sub_count_zero {P : Parameters} (hneg : -P = P)
    (hd : 0 < P.degree) :
    (P.weight : ℤ) + 1 - P.α.count 0 - P.β.count 0 = 2 * (-P.minHeight - P.α.count 0) := by
  have hw : (P.weight : ℤ) = P.maxHeight - P.minHeight := P.natCast_weight
  have hsum := minHeight_add_maxHeight_of_neg_eq hneg hd
  linarith

/-- **First parity law** for negation-stable parameter pairs of positive degree: the weight is even
if and only if `0` occurs an odd number of times in `α + β`. -/
theorem even_weight_iff_odd_count_zero {P : Parameters} (hneg : -P = P) (hd : 0 < P.degree) :
    Even P.weight ↔ Odd (P.α.count 0 + P.β.count 0) := by
  have hid := two_dvd_weight_add_one_sub_count_zero hneg hd
  rw [Nat.even_iff, Nat.odd_iff]
  omega

private theorem card_eq_card_lt_half_add_gt_half_add_count (s : Multiset (AddCircle (1 : ℚ))) :
    s.card = (s.filter fun x ↦ rep x < 1 / 2).card +
      (s.filter fun x ↦ 1 / 2 < rep x ∧ rep x < 1).card +
      s.count 0 + s.count ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxmem := rep_mem_Ioc x
    have hx0 : (0 = x) ↔ rep x = 1 := by rw [eq_comm, ← rep_eq_one_iff]
    have hxh : (((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = x) ↔ rep x = 1 / 2 := by
      rw [eq_comm, ← rep_inj, rep_coe_of_mem (by norm_num)]
    simp only [Multiset.card_cons, Multiset.filter_cons, Multiset.count_cons, hx0, hxh]
    split_ifs <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] <;>
      first | omega | (simp only [not_and, not_lt] at *; linarith [hxmem.1, hxmem.2]) |
        (exfalso; grind)

/-- Partitioning a negation-stable multiset in `ℚ/ℤ` around `1/2` pairs elements outside
`{0, 1/2}` with their negatives, so `s.card ≡ s.count 0 + s.count (1/2) (mod 2)`. -/
private theorem card_eq_two_mul_add_count_zero_add_half {s : Multiset (AddCircle (1 : ℚ))}
    (hs : s.map Neg.neg = s) :
    s.card = 2 * (s.filter fun x ↦ rep x < 1 / 2).card +
      s.count 0 + s.count ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  have hmap : (s.map Neg.neg).filter (fun y ↦ rep y < 1 / 2) =
      (s.filter fun x ↦ 1 / 2 < rep x ∧ rep x < 1).map Neg.neg := by
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun x _ ↦ ?_
    simp only [Function.comp_apply]
    by_cases hx : x = 0
    · subst hx
      simp only [neg_zero, rep_zero]
      norm_num
    · rw [rep_neg_of_ne_zero hx]
      have hx1 : rep x < 1 := (rep_le_one x).lt_of_ne (mt rep_eq_one_iff.mp hx)
      exact ⟨fun h ↦ ⟨by linarith, hx1⟩, fun h ↦ by linarith⟩
  have hupper := congrArg Multiset.card hmap
  rw [hs, Multiset.card_map, eq_comm] at hupper
  have hpart := card_eq_card_lt_half_add_gt_half_add_count s
  rw [hupper] at hpart
  linarith

/-- **Second parity law** for negation-stable parameter pairs: odd weight forces even degree. -/
theorem even_degree_of_odd_weight {P : Parameters} (hneg : -P = P) (hw : Odd P.weight) :
    Even P.degree := by
  have hd : 0 < P.degree := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [P.weight_of_degree_eq_zero h] at hw
    exact Nat.not_odd_zero hw
  have hodd : ¬ Odd (P.α.count 0 + P.β.count 0) :=
    (even_weight_iff_odd_count_zero hneg hd).not.mp (Nat.not_even_iff_odd.mpr hw)
  have heven0 : Even (P.α.count 0 + P.β.count 0) := Nat.not_odd_iff_even.mp hodd
  have hdisj0 : P.α.count 0 = 0 ∨ P.β.count 0 = 0 := by
    by_cases h : (0 : AddCircle (1 : ℚ)) ∈ P.α
    · exact .inr (Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α h))
    · exact .inl (Multiset.count_eq_zero.mpr h)
  have hα0 : Even (P.α.count 0) := by
    rcases hdisj0 with h | h
    · exact h ▸ Even.zero
    · rwa [h, add_zero] at heven0
  have hβ0 : Even (P.β.count 0) := by
    rcases hdisj0 with h | h
    · rwa [h, zero_add] at heven0
    · exact h ▸ Even.zero
  have hnegα : P.α.map Neg.neg = P.α := congrArg Parameters.α hneg
  have hnegβ : P.β.map Neg.neg = P.β := congrArg Parameters.β hneg
  have hcα := card_eq_two_mul_add_count_zero_add_half hnegα
  have hcβ := card_eq_two_mul_add_count_zero_add_half hnegβ
  let half : AddCircle (1 : ℚ) := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hdisjh : P.α.count half = 0 ∨ P.β.count half = 0 := by
    by_cases h : half ∈ P.α
    · exact .inr (Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α h))
    · exact .inl (Multiset.count_eq_zero.mpr h)
  rcases hdisjh with h | h
  · rw [← card_α, hcα, h, add_zero]
    exact (even_two_mul _).add hα0
  · rw [← card_β, hcβ, h, add_zero]
    exact (even_two_mul _).add hβ0

end Parameters

/-! ### Cyclotomic data: parity laws, twist, and type -/

/-- The type of a hypergeometric motive of a cyclotomic datum: orthogonal in even weight and
symplectic in odd weight. -/
inductive MotiveType
  | orthogonal
  | symplectic
  deriving DecidableEq, Repr

namespace CyclotomicData

variable (D : CyclotomicData)

private theorem count_zero_toParameters_α : D.toParameters.α.count 0 = D.multOneA := by
  classical
  rw [toParameters_α, count_primitiveClasses]
  simp [count_one_A]

private theorem count_zero_toParameters_β : D.toParameters.β.count 0 = D.multOneB := by
  classical
  rw [toParameters_β, count_primitiveClasses]
  simp [count_one_B]

/-- The total multiplicity `m_A + m_B` of `1` in `A + B` is at most `w + 1`. -/
theorem multOneA_add_multOneB_le_weight_add_one : D.multOneA + D.multOneB ≤ D.weight + 1 := by
  rw [← D.count_zero_toParameters_α, ← D.count_zero_toParameters_β, weight_def]
  exact D.toParameters.count_zero_add_count_zero_le_weight_add_one

/-- **First parity law**: for positive degree, the weight `w` is even if and only if `m_A + m_B`
is odd. -/
theorem even_weight_iff (hd : 0 < D.degree) : Even D.weight ↔ Odd (D.multOneA + D.multOneB) := by
  rw [weight_def, ← D.count_zero_toParameters_α, ← D.count_zero_toParameters_β]
  exact Parameters.even_weight_iff_odd_count_zero D.neg_toParameters (by rwa [degree_toParameters])

/-- The Hodge-normalisation exponent `δ = (w + 1 - m_A - m_B) / 2`: the power of `q` turning the
finite hypergeometric sum `H_q` into the Frobenius trace of the Hodge-normalised motive. For
positive degree the division is exact (`two_mul_hodgeTwist`), and for degree `0` it gives `0`. -/
noncomputable def hodgeTwist : ℕ := (D.weight + 1 - D.multOneA - D.multOneB) / 2

theorem hodgeTwist_def : D.hodgeTwist = (D.weight + 1 - D.multOneA - D.multOneB) / 2 := (rfl)

theorem hodgeTwist_eq_zero_of_degree_eq_zero (hd : D.degree = 0) : D.hodgeTwist = 0 := by
  obtain ⟨hA, hB⟩ := D.degree_eq_zero_iff.mp hd
  have hmA : D.multOneA = 0 := D.multOneA_eq_zero_iff.mpr (by simp [hA])
  have hmB : D.multOneB = 0 := D.multOneB_eq_zero_iff.mpr (by simp [hB])
  rw [hodgeTwist_def, weight_def, D.toParameters.weight_of_degree_eq_zero (by simpa using hd), hmA,
    hmB]

@[simp]
theorem hodgeTwist_default : (default : CyclotomicData).hodgeTwist = 0 :=
  hodgeTwist_eq_zero_of_degree_eq_zero _ degree_default

@[simp]
theorem hodgeTwist_swap : D.swap.hodgeTwist = D.hodgeTwist := by
  rw [hodgeTwist_def, hodgeTwist_def, weight_swap, multOneA_swap, multOneB_swap, Nat.sub_sub,
    add_comm D.multOneB D.multOneA, ← Nat.sub_sub]

/-- For positive degree, the division defining `hodgeTwist` is exact:
`2 * δ + m_A + m_B = w + 1`. -/
theorem two_mul_hodgeTwist (hd : 0 < D.degree) :
    2 * D.hodgeTwist + D.multOneA + D.multOneB = D.weight + 1 := by
  have hle := D.multOneA_add_multOneB_le_weight_add_one
  have hev : Even (D.weight + 1 - (D.multOneA + D.multOneB)) := by
    by_cases hw : Even D.weight
    · have hodd := (D.even_weight_iff hd).mp hw
      rw [Nat.even_iff]
      rw [Nat.even_iff] at hw
      rw [Nat.odd_iff] at hodd
      omega
    · have hev' : Even (D.multOneA + D.multOneB) :=
        Nat.not_odd_iff_even.mp ((D.even_weight_iff hd).not.mp hw)
      have hodd : Odd D.weight := Nat.not_even_iff_odd.mp hw
      rw [Nat.even_iff] at hev' ⊢
      rw [Nat.odd_iff] at hodd
      omega
  rw [hodgeTwist_def, Nat.sub_sub, Nat.mul_div_cancel' hev.two_dvd]
  omega

/-- General form of the minimum-height identity for `hodgeTwist`: `δ = -minHeight - m_A`. -/
theorem hodgeTwist_eq_neg_minHeight_sub_multOneA :
    (D.hodgeTwist : ℤ) = -D.toParameters.minHeight - D.multOneA := by
  rcases Nat.eq_zero_or_pos D.degree with hd | hd
  · obtain ⟨hA, _⟩ := D.degree_eq_zero_iff.mp hd
    rw [D.hodgeTwist_eq_zero_of_degree_eq_zero hd,
      D.toParameters.minHeight_of_degree_eq_zero (by simpa using hd),
      D.multOneA_eq_zero_iff.mpr (by simp [hA])]
    simp
  · have h2 := congrArg (Nat.cast : ℕ → ℤ) (D.two_mul_hodgeTwist hd)
    have hsum := Parameters.minHeight_add_maxHeight_of_neg_eq D.neg_toParameters
      (by rwa [degree_toParameters])
    have hw : (D.weight : ℤ) = D.toParameters.maxHeight - D.toParameters.minHeight := by
      rw [weight_def]
      exact D.toParameters.natCast_weight
    rw [D.count_zero_toParameters_α, D.count_zero_toParameters_β] at hsum
    push_cast at h2
    linarith

/-- When `1 ∉ A`, the Hodge twist equals minus the least recorded height of the zigzag. -/
theorem hodgeTwist_eq_neg_minHeight (hA : 1 ∉ D.A) :
    (D.hodgeTwist : ℤ) = -D.toParameters.minHeight := by
  rw [D.hodgeTwist_eq_neg_minHeight_sub_multOneA, D.multOneA_eq_zero_iff.mpr hA, Nat.cast_zero,
    sub_zero]

/-- **Second parity law**: odd weight forces even degree. -/
theorem even_degree_of_odd_weight (hw : Odd D.weight) : Even D.degree := by
  rw [← degree_toParameters]
  rw [weight_def] at hw
  exact Parameters.even_degree_of_odd_weight D.neg_toParameters hw

/-- The type of a cyclotomic datum: orthogonal for even weight and symplectic for odd weight. -/
noncomputable def type : MotiveType := if Even D.weight then .orthogonal else .symplectic

theorem type_def : D.type = if Even D.weight then .orthogonal else .symplectic := (rfl)

theorem type_of_degree_eq_zero (hd : D.degree = 0) : D.type = .orthogonal := by
  simp [type_def, weight_def, D.toParameters.weight_of_degree_eq_zero (by simpa using hd)]

@[simp]
theorem type_default : (default : CyclotomicData).type = .orthogonal :=
  type_of_degree_eq_zero _ degree_default

@[simp]
theorem type_swap : D.swap.type = D.type := by
  simp [type_def]

theorem type_eq_orthogonal_iff : D.type = .orthogonal ↔ Even D.weight := by
  rw [type_def]
  split_ifs with hw
  · exact iff_of_true rfl hw
  · exact iff_of_false (by decide) hw

theorem type_eq_symplectic_iff : D.type = .symplectic ↔ Odd D.weight := by
  rw [type_def]
  split_ifs with hw
  · exact iff_of_false (by decide) (Nat.not_odd_iff_even.mpr hw)
  · exact iff_of_true rfl (Nat.not_even_iff_odd.mp hw)

theorem type_eq_orthogonal_iff_odd_multOne (hd : 0 < D.degree) :
    D.type = .orthogonal ↔ Odd (D.multOneA + D.multOneB) := by
  rw [D.type_eq_orthogonal_iff, D.even_weight_iff hd]

theorem type_eq_symplectic_iff_even_multOne (hd : 0 < D.degree) :
    D.type = .symplectic ↔ Even (D.multOneA + D.multOneB) := by
  rw [D.type_eq_symplectic_iff, ← Nat.not_even_iff_odd, D.even_weight_iff hd, Nat.not_odd_iff_even]

theorem even_degree_of_type_eq_symplectic (ht : D.type = .symplectic) : Even D.degree :=
  D.even_degree_of_odd_weight (D.type_eq_symplectic_iff.mp ht)

/-- A cyclotomic datum is symplectic if and only if its weight is odd and its degree is even. -/
theorem type_eq_symplectic_iff_odd_weight_and_even_degree :
    D.type = .symplectic ↔ Odd D.weight ∧ Even D.degree :=
  ⟨fun ht ↦ ⟨D.type_eq_symplectic_iff.mp ht, D.even_degree_of_type_eq_symplectic ht⟩,
    fun ⟨hw, _⟩ ↦ D.type_eq_symplectic_iff.mpr hw⟩

end CyclotomicData

end TauCeti.Hypergeometric
