/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.MainPair
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Jumps
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible

/-!
# Main summand weights of admissible data

Let `D` be admissible data, with `m = 2 ^ D.e` lifts, rank `r = 3 ^ D.e'`, string length
`t = 5 r`, half-gap `g = r ^ 8`, gap `Δ = 2 g`, `k = r + 1 - m`, and lift weights
`w_j = D.liftWeight j`. A complex embedding of the host field is recorded by its infinite place
`w` and its sign `ε` (`1` on the CM type, `-1` off it); complex conjugation changes the sign.

Jumps `J w ε` (a multiset of integers for each place and sign) are *main summand weights*
`(r', t')` when `1 ≤ r' ≤ r`, `t' ≤ t`, and: for one `j ≤ m`, every jump `u` is low,
`Δ ≤ 4 |u| ≤ 8 m Δ`, or high, `|ε u + w_j| ≤ t`; at most `r' m / k` jumps at each embedding have
`|u| ≤ 2 g ²`; and at most `r'` jumps at an embedding and its conjugate together are negative.

## Main definitions

* `AdmissibleData.IsMainSummandWeights`: the main summand weight conditions.

## Main results

* `AdmissibleData.two_mul_sq_lt_natAbs_of_abs_sign_mul_add_liftWeight_le`: a jump within `t`
  of `-ε w_j` has `|u| > 2 g ²`.
* `AdmissibleData.isMainSummandWeights_descentPair`: the `r` jumps `descentPairJump` of the
  descent pair for a lift `j ≤ m` are main summand weights `(r, t)`.
* `AdmissibleData.abs_sign_mul_mainPairJump_add_liftWeight_le`,
  `AdmissibleData.isMainSummandWeights_mainPair`: the single jump `z - 1 - ε c` of a main pair
  `(ν, z)` for `j`, with `ν` of weight `-c`, is high, and is a main summand weight `(1, 2 z - 1)`.

## References

The definition and the two instances follow `New.Selmer.IsMainSummandWeights` in
`New/Congruences/LocalLoss/Basic.lean`, and `New.Selmer.isMainSummandWeights_descentPair`,
`New.Selmer.abs_mainPair_weight_add_liftWeight_le` and `New.Selmer.isMainSummandWeights_mainPair`
in `New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean`, of the formal proof in the
folder `grh` of https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e
local notation "E" => P.hostField s

/-- The **main summand weight conditions** `(r', t')` on jumps `J w ε`, one multiset of integers
for each infinite place `w` and sign `ε` of an embedding at `w`. With `m = 2 ^ D.e`,
`r = 3 ^ D.e'`, `t = 5 r`, half-gap `g = r ^ 8` and `k = r + 1 - m`: `1 ≤ r' ≤ r` and `t' ≤ t`;
for one `j ≤ m`, every jump is low, `2 g ≤ 4 |u| ≤ 8 m (2 g)`, or within `t` of `-ε w_j`; at most
`r' m / k` jumps at each embedding have `|u| ≤ 2 g ²`; and at most `r'` jumps at `(w, ε)` and
`(w, -ε)` together are negative. -/
structure IsMainSummandWeights (r' t' : ℕ) (J : InfinitePlace E → ℤˣ → Multiset ℤ) : Prop where
  /-- The rank satisfies `1 ≤ r' ≤ r`. -/
  rank_mem : r' ∈ Set.Icc 1 (3 ^ D.e')
  /-- The string length satisfies `t' ≤ t`. -/
  length_le : t' ≤ 5 * 3 ^ D.e'
  /-- For one `j ≤ m`, every jump is low or within `t` of `-ε w_j`. -/
  low_or_high : ∃ j ≤ 2 ^ D.e, ∀ w ε, ∀ u ∈ J w ε,
    (2 * ((3 : ℕ) ^ D.e') ^ 8 ≤ 4 * u.natAbs ∧
      u.natAbs ≤ 2 * 2 ^ D.e * (2 * ((3 : ℕ) ^ D.e') ^ 8)) ∨
    |(ε : ℤ) * u + D.liftWeight j (P.hostPlaceEquiv s w)| ≤ 5 * 3 ^ D.e'
  /-- At most `r' m / k` jumps at each embedding have `|u| ≤ 2 g ²`. -/
  card_small_le (w : InfinitePlace E) (ε : ℤˣ) :
    (J w ε).countP (·.natAbs ≤ 2 * (((3 : ℕ) ^ D.e') ^ 8) ^ 2) * (3 ^ D.e' + 1 - 2 ^ D.e) ≤
      r' * 2 ^ D.e
  /-- At most `r'` jumps at an embedding and at its conjugate together are negative. -/
  card_neg_le (w : InfinitePlace E) (ε : ℤˣ) :
    (J w ε).countP (· < 0) + (J w (-ε)).countP (· < 0) ≤ r'

/-- The stem radius `⌊t / 2⌋ + ⌊(k - 1) / 2⌋` of the descent-pair jumps is at most `t`. -/
private theorem halfLength_add_half_le_five_mul_rank :
    5 * 3 ^ D.e' / 2 + (3 ^ D.e' + 1 - 2 ^ D.e - 1) / 2 ≤ 5 * 3 ^ D.e' := by
  have hm : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  generalize 2 ^ D.e = m at hm ⊢
  generalize 3 ^ D.e' = r at hm ⊢
  omega

/-- A jump `u` within `t` of `-ε w_j(v)` has `|u| > 2 g ²`. -/
theorem two_mul_sq_lt_natAbs_of_abs_sign_mul_add_liftWeight_le {j : ℕ} {v : (ZMod (P.q₁ s))ˣ}
    {ε : ℤˣ} {u : ℤ} (h : |(ε : ℤ) * u + D.liftWeight j v| ≤ 5 * 3 ^ D.e') :
    2 * (((3 : ℕ) ^ D.e') ^ 8) ^ 2 < u.natAbs := by
  have hlarge := D.two_mul_sq_add_lt_liftWeight j v
  rw [abs_le] at h
  zify at hlarge ⊢
  rw [lt_abs]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg] at h <;> omega

/-- A jump `u = descentPairJump k (cutoffWeight v) g t j ε i` of the descent pair for a lift
`j ≤ m`, with `i < r`, is low, `2 g ≤ 4 |u| ≤ 8 m (2 g)`, or within `t` of `-ε w_j(v)`. -/
theorem descentPairJump_low_or_high {j i : ℕ} (hj : j ≤ 2 ^ D.e) (hi : i < 3 ^ D.e')
    (v : (ZMod (P.q₁ s))ˣ) (ε : ℤˣ) {u : ℤ} (hu : u = descentPairJump (3 ^ D.e' + 1 - 2 ^ D.e)
      (D.cutoffWeight v) (((3 : ℕ) ^ D.e') ^ 8) (5 * 3 ^ D.e') j ε i) :
    (2 * ((3 : ℕ) ^ D.e') ^ 8 ≤ 4 * u.natAbs ∧
      u.natAbs ≤ 2 * 2 ^ D.e * (2 * ((3 : ℕ) ^ D.e') ^ 8)) ∨
    |(ε : ℤ) * u + D.liftWeight j v| ≤ 5 * 3 ^ D.e' := by
  have hm : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  subst hu
  by_cases hik : 3 ^ D.e' + 1 - 2 ^ D.e ≤ i + 1
  · left
    have him : i + 2 ≤ 3 ^ D.e' + 1 - 2 ^ D.e + 2 ^ D.e := by omega
    have h := Set.mem_Icc.1 (abs_descentPairJump_mem_Icc_of_tail (m := 2 ^ D.e)
      (t := 5 * 3 ^ D.e') (D.cutoffWeight v) (((3 : ℕ) ^ D.e') ^ 8) ε hj hik him)
    have hg := D.five_mul_rank_le_halfGap
    have h2 := Nat.div_mul_le_self (5 * 3 ^ D.e') 2
    zify
    constructor <;> push_cast at h ⊢ <;> nlinarith
  · right
    rw [D.liftWeight_eq_cutoffWeight_add]
    exact (abs_sign_mul_descentPairJump_add_liftWeight_le (D.cutoffWeight v) _ j ε
      (by omega)).trans (by exact_mod_cast D.halfLength_add_half_le_five_mul_rank)

/-- The jumps of the descent pair for a lift `j ≤ m`, the `r` integers
`descentPairJump k (cutoffWeight (P.hostPlaceEquiv s w)) g t j ε i`, `i < r`, at the place `w`,
are main summand weights `(r, t)`. -/
theorem isMainSummandWeights_descentPair {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    D.IsMainSummandWeights (3 ^ D.e') (5 * 3 ^ D.e') fun w ε ↦
      (Multiset.range (3 ^ D.e')).map (descentPairJump (3 ^ D.e' + 1 - 2 ^ D.e)
        (D.cutoffWeight (P.hostPlaceEquiv s w)) (((3 : ℕ) ^ D.e') ^ 8) (5 * 3 ^ D.e') j ε) := by
  have hm : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have hm1 : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  refine ⟨⟨by omega, le_rfl⟩, le_rfl, ⟨j, hj, fun w ε u hu ↦ ?_⟩, fun w ε ↦ ?_, fun w ε ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hu
    exact D.descentPairJump_low_or_high hj (Multiset.mem_range.1 hi) _ ε rfl
  · have hlarge := D.two_mul_sq_add_lt_liftWeight j (P.hostPlaceEquiv s w)
    rw [D.liftWeight_eq_cutoffWeight_add] at hlarge
    have hk := D.halfLength_add_half_le_five_mul_rank
    have hg := D.five_mul_rank_le_halfGap
    have hrg : 3 ^ D.e' ≤ ((3 : ℕ) ^ D.e') ^ 8 := Nat.le_self_pow (n := 8) (by norm_num) _
    have hB : (2 * ((2 ^ D.e : ℕ) : ℤ) - 1) * (((3 : ℕ) ^ D.e') ^ 8 : ℕ) +
        (5 * 3 ^ D.e' / 2 : ℕ) ≤ ((2 * (((3 : ℕ) ^ D.e') ^ 8) ^ 2 : ℕ) : ℤ) := by
      have h2 := Nat.div_mul_le_self (5 * 3 ^ D.e') 2
      zify at hm hg hrg h2 ⊢
      nlinarith
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, Multiset.countP_congr rfl
      (p' := fun i ↦ 3 ^ D.e' + 1 - 2 ^ D.e ≤ i + 1) fun i hi ↦ propext ?_]
    · rw [← Finset.range_val, Multiset.countP_eq_card_filter, ← Finset.filter_val,
        Finset.card_val, show (Finset.range (3 ^ D.e')).filter
          (fun i ↦ 3 ^ D.e' + 1 - 2 ^ D.e ≤ i + 1) = Finset.Ico (3 ^ D.e' - 2 ^ D.e) (3 ^ D.e') by
            ext i; simp; omega, Nat.card_Ico, show 3 ^ D.e' - (3 ^ D.e' - 2 ^ D.e) = 2 ^ D.e by
            omega, mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact abs_descentPairJump_le_iff _ _ ε _ hj (by have := Multiset.mem_range.1 hi; omega) hB
        (by rw [← Nat.cast_add, Nat.cast_lt]; omega)
  · rw [Multiset.countP_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← Multiset.countP_eq_card_filter]
    simpa using countP_descentPairJump_neg_add_le _ _ _ _ j ε (Multiset.range (3 ^ D.e'))

variable {D} {t B j : ℕ}

/-- The jump `z - 1 - ε c` of a main pair `(ν, z)` for `j`, with `ν` of weight `-c`, at a place
`w` and sign `ε`, is within `5 r` of `-ε w_j`. -/
theorem abs_sign_mul_mainPairJump_add_liftWeight_le
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} (hp : D.IsMainPair p j)
    (w : InfinitePlace E) (ε : ℤˣ) :
    |(ε : ℤ) * ((p.point : ℤ) - 1 - ε * p.negWeight w) +
      D.liftWeight j (P.hostPlaceEquiv s w)| ≤ 5 * 3 ^ D.e' := by
  have h₁ := hp.negWeight_le w
  have h₂ := hp.le_negWeight w
  have h₃ := hp.point_le_three_pow
  have h₄ := p.point_pos
  zify at h₁ h₂ h₃
  rw [abs_le]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp only [Units.val_one, Units.val_neg] <;>
    constructor <;> omega

/-- The single jump `z - 1 - ε c` of a main pair `(ν, z)` for `j`, with `ν` of weight `-c`, is a
main summand weight `(1, 2 z - 1)`. -/
theorem isMainSummandWeights_mainPair
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} (hp : D.IsMainPair p j) :
    D.IsMainSummandWeights 1 (2 * p.point - 1) fun w ε ↦
      {(p.point : ℤ) - 1 - ε * p.negWeight w} := by
  have hr := hp.point_le_three_pow
  have hz := p.point_pos
  refine ⟨⟨le_rfl, by omega⟩, by omega,
    ⟨j, hp.index_le_two_pow, fun w ε u hu ↦ .inr ?_⟩, fun w ε ↦ ?_, fun w ε ↦ ?_⟩
  · rw [Multiset.mem_singleton.1 hu]
    exact abs_sign_mul_mainPairJump_add_liftWeight_le hp w ε
  · rw [Multiset.countP_eq_zero.2, zero_mul]
    · exact Nat.zero_le _
    intro u hu hsmall
    rw [Multiset.mem_singleton.1 hu] at hsmall
    exact absurd hsmall (not_le.2 (D.two_mul_sq_lt_natAbs_of_abs_sign_mul_add_liftWeight_le
      (abs_sign_mul_mainPairJump_add_liftWeight_le hp w ε)))
  · simp only [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add,
      Units.val_neg, neg_mul, sub_neg_eq_add]
    split_ifs <;> omega

end TauCeti.OneSidedBound.AdmissibleData
