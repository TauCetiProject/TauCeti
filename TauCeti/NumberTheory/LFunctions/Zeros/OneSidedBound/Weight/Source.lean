/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ShortSourceBudget

/-!
# The weight and size budget of the theta-lift source

The source weight has one row of length `xb` at each class-one infinite place and no
boxes at the other places. The number of boxes in columns shorter than the source rank
is therefore the length `xb` times the size of the identity fibre. This count controls
the exponent in the short-basis estimate, leaving a factor of four per infinite place
for taking translation differences.

The weight and its use in the shortness estimate are from `New.Data.weightX_eq` and
`New.Data.sum_height_mul_columnCount_le` in [lsernau/grh-lean][short-proof] at `72fead1`
(`New/UpperBound/Objects/Weights.lean` and `New/UpperBound/Size/ShortColumns.lean`).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Finset NumberField Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The highest weight at an infinite place of the definite source is given by the row lengths
of this diagram, padded with zeros to the source rank. Only places reducing to the identity
modulo `q₀` contribute a nonempty diagram. -/
noncomputable def sourceWeightDiagram (v : InfinitePlace (P.hostField (22 * D.e))) : YoungDiagram :=
  YoungDiagram.rect 1 (if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e))
    (P.hostPlaceEquiv (22 * D.e) v) = 1 then x * D.b else 0)

/-- The source diagram is a one-row rectangle at a class-one place and empty otherwise. -/
theorem sourceWeightDiagram_def (v : InfinitePlace (P.hostField (22 * D.e))) :
    D.sourceWeightDiagram v = YoungDiagram.rect 1 (if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e))
      (P.hostPlaceEquiv (22 * D.e) v) = 1 then x * D.b else 0) := (rfl)

/-- A box belongs to the source diagram precisely when it is in the first row, within
width `xb`, at a place reducing to the identity modulo `q₀`. -/
@[simp] theorem mem_sourceWeightDiagram_iff {v : InfinitePlace (P.hostField (22 * D.e))}
    {c : ℕ × ℕ} : c ∈ D.sourceWeightDiagram v ↔
      c.1 = 0 ∧ c.2 < x * D.b ∧
        ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) (P.hostPlaceEquiv (22 * D.e) v) = 1 := by
  rw [D.sourceWeightDiagram_def, YoungDiagram.mem_rect]
  split_ifs <;> simp_all

/-- Every box of the source diagram is in a column of height one. -/
theorem colLen_sourceWeightDiagram_of_mem {v : InfinitePlace (P.hostField (22 * D.e))}
    {c : ℕ × ℕ} (hc : c ∈ D.sourceWeightDiagram v) :
    (D.sourceWeightDiagram v).colLen c.2 = 1 := by
  rw [D.sourceWeightDiagram_def] at hc ⊢
  rw [YoungDiagram.colLen_rect, ite_eq_left (YoungDiagram.mem_rect.mp hc).2]

/-- The source diagram has at most one row at every place. -/
theorem colLen_sourceWeightDiagram_le_one (v : InfinitePlace (P.hostField (22 * D.e))) (j : ℕ) :
    (D.sourceWeightDiagram v).colLen j ≤ 1 := by
  rw [D.sourceWeightDiagram_def, YoungDiagram.colLen_rect]
  split_ifs <;> omega

/-- At an a-place the source diagram has `x * D.b` boxes. -/
@[simp]
theorem card_sourceWeightDiagram_of_mem_aPlaces {v : InfinitePlace (P.hostField (22 * D.e))}
    (hv : P.hostPlaceEquiv (22 * D.e) v ∈ D.aPlaces) :
    (D.sourceWeightDiagram v).card = x * D.b := by
  rw [D.sourceWeightDiagram_def, ite_eq_left (D.mem_aPlaces.mp hv), YoungDiagram.card_rect, one_mul]

/-- Outside the a-places the source diagram is empty. -/
@[simp]
theorem sourceWeightDiagram_eq_bot_of_notMem_aPlaces
    {v : InfinitePlace (P.hostField (22 * D.e))}
    (hv : P.hostPlaceEquiv (22 * D.e) v ∉ D.aPlaces) : D.sourceWeightDiagram v = ⊥ := by
  rw [D.sourceWeightDiagram_def, ite_eq_right (by rwa [← D.mem_aPlaces]),
    YoungDiagram.rect_zero_right]

/-- The initial definite rank is greater than one, so no column of the source weight has
full height. -/
theorem one_lt_sourceRank : 1 < (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e := by
  have hx : x < x ^ 5 := lt_self_pow₀ ((by decide : 1 < 3 ^ 8).trans_le
    D.three_pow_eight_le_cutoff) (by decide)
  have hm := (D.chainLength_le_cutoff.trans_lt hx).trans_le D.rank_mem.1
  omega

/-- The number of source boxes in columns shorter than the source rank is exactly `xb`
times the number of labels over the identity modulo `q₀`. -/
theorem sum_card_sourceWeightDiagram_shortColumns :
    (∑ v, ((D.sourceWeightDiagram v).cells.filter fun c ↦
      (D.sourceWeightDiagram v).colLen c.2 < (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e).card) =
      towerDeg (22 * D.e) * (x * D.b) := by
  let s := 22 * D.e
  have hf (v : InfinitePlace (P.hostField s)) :
      ((D.sourceWeightDiagram v).cells.filter fun c ↦
        (D.sourceWeightDiagram v).colLen c.2 < (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) =
        (D.sourceWeightDiagram v).cells := by
    refine filter_eq_self.mpr fun c hc ↦ ?_
    rw [D.colLen_sourceWeightDiagram_of_mem ((YoungDiagram.mem_cells c).mp hc)]
    exact D.one_lt_sourceRank
  simp_rw [hf]
  simp only [D.sourceWeightDiagram_def, YoungDiagram.card_rect, one_mul]
  rw [(P.hostPlaceEquiv s).sum_comp (fun u ↦
    if ZMod.unitsMap (P.q₀_dvd_q₁ s) u = 1 then x * D.b else 0)]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [← D.aPlaces_def, D.card_aPlaces]

/-- The short-basis threshold for the actual source weight fits the analytic error budget,
after reserving a factor of four per infinite place for ramification. The integer used in
the short-basis radius is the product of the quadratic conductor and cyclotomic order. -/
theorem sourceWeightThreshold_le_budget :
    let s := 22 * D.e
    let f := Fintype.card (InfinitePlace (P.hostField s))
    let k := (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e
    let M := f * k + ∑ v, ((D.sourceWeightDiagram v).cells.filter fun c ↦
      (D.sourceWeightDiagram v).colLen c.2 < k).card
    (6 * ((P.d : ℝ) * P.q₁ s) * ((f : ℝ) * k) ^ 2) ^ (6 * M) ≤
      exp ((f : ℝ) * x * D.b * log D.b ^ 3) / (4 : ℝ) ^ f := by
  intro s f k M
  have hx : 2 ≤ x := (by decide : 2 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  have hxb : x ^ 53 ≤ D.b := D.pow_x_le_b (by decide)
  have hN₁ : P.d * P.q₁ s ≤ x ^ 12 := by exact_mod_cast D.d_mul_q₁_le_pow_twelve
  have hN : P.d * P.q₁ s ≤ x ^ 13 :=
    hN₁.trans (pow_le_pow_right₀ (by omega) (by decide))
  have hf : f ≤ x ^ 12 := by exact_mod_cast D.host_place_count_le
  have hmk : 0 < (2 : ℕ) ^ D.e := by positivity
  have hk' : k ≤ (3 : ℕ) ^ D.e' := Nat.sub_le_of_le_add (by omega)
  have hk : k ≤ 3 * x ^ 5 := hk'.trans D.rank_mem.2
  have hplaces : towerDeg s ≤ f := by
    simpa only [f, Fintype.card_congr (P.hostPlaceEquiv s), ZMod.card_units_eq_totient] using
      P.towerDeg_le_totient_q₁ s
  have hM : M ≤ f * k + f * (x * D.b) := by
    dsimp only [M, k]
    rw [D.sum_card_sourceWeightDiagram_shortColumns]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (x * D.b) hplaces) _
  simpa only [Nat.cast_mul] using shortSourceFormThreshold_le_budget hx hxb hN hf hk hM

end TauCeti.OneSidedBound.AdmissibleData
