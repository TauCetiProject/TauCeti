/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GenusBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget
import TauCeti.NumberTheory.ModularForms.ThetaLift.MarkedBudget

/-!
# Marked-prime transfer on admissible data

The transfer budget charges the second row of each lift diagram: this is the number
of columns of height greater than one. The column and scale estimates below allow the
marked-prime budget to be used on the actual cyclotomic data without extra size premises.

The application follows `New.Data.IsMarked.card_mul_transferExponent_add_sum_lowColumns_le`
in `New/UpperBound/Divisibility/MarkedPrimes.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {v : ℝ≥0} {x : ℕ}

private theorem liftDiagram_lowColumns_le (D : AdmissibleData P v x) {j aτ κ : ℕ}
    (hj : j < 2 ^ D.e) :
    let r := 3 ^ D.e'
    let k := r + 1 - 2 ^ D.e
    (ThetaLift.liftDiagram k (5 * r + 1) j aτ κ (r ^ 8)).rowLen 1 ≤ κ + x ^ 60 := by
  intro r k
  have hx : 2 ≤ x := (Nat.pow_le_pow_right (by decide) D.e_pos).trans D.chainLength_le_cutoff
  have hx₂ : 3 ≤ x ^ 2 := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hx 2)
  have hr : r ≤ x ^ 7 := calc
    _ ≤ 3 * x ^ 5 := D.rank_mem.2
    _ ≤ x ^ 7 := (Nat.mul_le_mul_right (x ^ 5) hx₂).trans_eq (pow_add x 2 5).symm
  have hc : 2 * j + 3 ≤ x ^ 3 := calc
    _ ≤ 3 * x := by have := hj.trans_le D.chainLength_le_cutoff; omega
    _ ≤ x ^ 3 := (Nat.mul_le_mul_right x hx₂).trans_eq (pow_succ x 2).symm
  have hslack : (2 * j + 3) * r ^ 8 ≤ x ^ 60 := calc
    _ ≤ x ^ 3 * (x ^ 7) ^ 8 := Nat.mul_le_mul hc (Nat.pow_le_pow_left hr 8)
    _ = x ^ 59 := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ D.x_pos (by decide)
  by_cases hi : 1 < k + j * (5 * r + 1)
  · have h := ThetaLift.rowLen_liftDiagram_le (aτ := aτ) (κ := κ) (g := r ^ 8)
      (⟨1, hi⟩ : Fin (k + j * (5 * r + 1)))
    simp only [Nat.one_ne_zero, ite_false, zero_add] at h
    refine h.trans (Nat.add_le_add ?_ hslack)
    split <;> simp
  · rw [ThetaLift.rowLen_liftDiagram_eq_zero (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

open Classical in
/-- The total transfer charge per lift at a marked prime fits the unamplified loss per lift,
plus one low cutoff weight `a / x₁` for each marked inducing place of base class `1`.
The column count is taken from the actual lift diagrams. The fiber premise is the signed
Frobenius orbit description of marked induced primes; no separate rank, weight, or cutoff-scale
estimates are required. -/
theorem card_mul_transferExponent_add_sum_lowColumns_le
    (D : AdmissibleData P v x) {ι : Type*} {p j : ℕ}
    (hpx : p ≤ D.x₁) (hj : j < 2 ^ D.e)
    {g : (ZMod (P.q₁ (22 * D.e)))ˣ}
    {w : (ZMod (P.q₁ (22 * D.e)))ˣ → ι} {Λ : Finset ι}
    (hg : Odd (orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) g)))
    (hgo : orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) g) ≤ Nat.clog p (2 ^ D.e))
    (horbit : ∀ l ∈ Λ, ∃ τ, ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 ∧ w τ = l ∧
      ∀ σ, w σ = l → ∃ i : ℕ, σ = g ^ i * τ) :
    let m : ℕ := 2 ^ D.e
    let r : ℕ := 3 ^ D.e'
    let k : ℕ := r + 1 - m
    let n : ℕ := k + m * (5 * r + 1)
    let f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
    let a := x * D.b
    let ρ := Nat.clog p m
    let S := univ.filter (fun σ ↦ w σ ∈ Λ)
    let cls := ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e))
    (Λ.card : ℝ) * (ρ * f * ((n : ℝ) + ρ)) + ρ * ∑ σ ∈ S,
      ((ThetaLift.liftDiagram k (5 * r + 1) j (if cls σ = 1 then a else 0)
        (if σ ∈ D.bPlaces then D.b else a / D.x₁) (r ^ 8)).rowLen 1 : ℝ) ≤
      (f : ℝ) * a * log (D.b : ℝ) ^ 2 / (m * p) +
        (S.filter (fun σ ↦ cls σ = 1)).card * ((a : ℝ) / D.x₁) := by
  intro m r k n f a _ S cls
  let : Fact (2 < P.q₀) := ⟨(by decide : 2 < 18480).trans_le P.le_q₀⟩
  have hneg : (-1 : (ZMod P.q₀)ˣ) ≠ 1 := fun h ↦ ZMod.neg_one_ne_one (congrArg Units.val h)
  have hm : (m : ℝ) ≤ x := by exact_mod_cast D.chainLength_le_cutoff
  have hn : (n : ℝ) ≤ (x : ℝ) ^ 7 := by
    exact (by exact_mod_cast Nat.le_mul_of_pos_left n (by decide : 0 < 2) :
      (n : ℝ) ≤ ((2 * n : ℕ) : ℝ)).trans D.twice_last_definite_rank_le
  have hf := D.host_place_count_le
  rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))] at hf
  have hX : (x : ℝ) ^ 61 ≤ D.x₁ := by
    exact_mod_cast (pow_le_pow_right₀ D.x_pos (by decide : 61 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
  have ha : (D.x₁ : ℝ) ^ 2 ≤ a := by
    exact_mod_cast ((pow_le_pow_right₀ D.x₁_pos (by decide : 2 ≤ 10 ^ 6)).trans
      D.pow_x₁_le_b).trans (Nat.le_mul_of_pos_left _ D.x_pos)
  let lc := fun σ ↦ (ThetaLift.liftDiagram k (5 * r + 1) j (if cls σ = 1 then a else 0)
    (if σ ∈ D.bPlaces then D.b else a / D.x₁) (r ^ 8)).rowLen 1
  have h := ThetaLift.card_mul_transferExponent_add_sum_lowColumns_le (lc := lc) (b := D.b)
    hm hn hf hX ha (Nat.cast_le.mpr hpx) hneg hg hgo D.bPlaces_class horbit ?_
  · refine h.trans ?_
    have hL : (2 : ℝ) ≤ log (D.b : ℝ) ^ 2 := by nlinarith [D.sixty_four_le_log_b]
    rw [show (2 : ℝ) * f * a = f * a * 2 by ring]
    gcongr
  · intro σ _
    refine (Nat.cast_le.mpr (D.liftDiagram_lowColumns_le hj)).trans ?_
    push_cast
    gcongr
    split
    · exact le_rfl
    · exact Nat.cast_div_le

end TauCeti.OneSidedBound.AdmissibleData
