/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder

/-!
# The signed prime remainder on labelled places

The unit-coordinate remainder can be evaluated on the places themselves. The label equivalence
transports the signed prime-power action, the exceptional set, and the mean of the logarithmic
weights. At order `x * b`, exact division of `x * b` by `x₁` then gives the remainder identity
for the integral weights `b` and `x * b / x₁`.

The normalization is that of `New.Data.totalRemainder_eq` in `New/Reduction/PrimeSums.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh)
(revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The prime sum identity in unit coordinates is `Parameters.totalRemainder_eq_primeRemainder`.
`Parameters.totalRemainder_eq_oneSidedRemainders` applies it to `AdmissibleData`, with its
prescribed order, cutoffs, and exceptional places.
-/

public section

open Finset
open Real (log)
open scoped NNReal

namespace TauCeti.OneSidedBound.Parameters

/-- Evaluate the unit-coordinate total remainder on any finite type of places indexed by the
cyclotomic unit labels. Both the partner of a place and the mean weight are transported by the
same label equivalence. -/
theorem totalRemainder_eq_sum_of_placeEquiv (P : Parameters) {s : ℕ}
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (e : Φ ≃ (ZMod (P.q₁ s))ˣ) (B : Finset Φ)
    (N : ℕ) (a x x₁ : ℝ) :
    let A := univ.filter (fun v : Φ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) (e v) = 1)
    let κ := fun v : Φ ↦ if v ∈ B then a / x else a / x₁
    P.totalRemainder s (B.map e.toEmbedding) N a x x₁ =
      ∑ v ∈ A, ((∑ n ∈ Icc 1 N, primeWeight P.d 1 n *
        max (a / n - κ (e.symm (P.placeOfInt s (-(n : ℤ)) * e v))) 0) -
        a * (log a - (∑ w, log (κ w)) / Fintype.card Φ + (logDerivMean P.d 1 1).re)) := by
  dsimp only
  rw [P.totalRemainder_def]
  dsimp only
  simp_rw [mem_map_equiv]
  rw [← Fintype.card_congr e, ← e.symm.sum_comp]
  refine sum_equiv e.symm (fun u ↦ ?_) (fun u _ ↦ ?_)
  · simp
  · simp [placePrimeSum_def]

/-- At full order `x * b`, the sum over class-one places with integral weights `b` on `B` and
`x * b / x₁` elsewhere is a weighted combination of signed prime remainders at the two cutoffs.
The condition on `B` assigns every exceptional place to the class `-1` modulo `q₀`. If the
order is nonzero, exact division ensures that both cutoffs are within range. -/
theorem totalRemainder_eq_primeRemainder_of_placeEquiv (P : Parameters) {s : ℕ}
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (e : Φ ≃ (ZMod (P.q₁ s))ˣ) {B : Finset Φ}
    (hB : ∀ v ∈ B, ZMod.unitsMap (P.q₀_dvd_q₁ s) (e v) = -1)
    {x x₁ b : ℕ} (hdiv : x₁ ∣ x * b) :
    let a := x * b
    let A := univ.filter (fun v : Φ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) (e v) = 1)
    let κ := fun v : Φ ↦ (if v ∈ B then b else a / x₁ : ℕ)
    (∑ v ∈ A, ((∑ n ∈ Icc 1 a, primeWeight P.d 1 n *
      max ((a : ℝ) / n - κ (e.symm (P.placeOfInt s (-(n : ℤ)) * e v))) 0) -
      a * (log a - (∑ w, log (κ w)) / Fintype.card Φ + (logDerivMean P.d 1 1).re))) =
      a * ((B.card : ℝ) * (primeRemainder P.d P.q₀ x - primeRemainder P.d P.q₀ x₁) +
        (A.card : ℝ) * primeRemainder P.d 1 x₁) := by
  dsimp only
  by_cases ha : x * b = 0
  · simp [ha]
  have hx : 0 < x := Nat.pos_of_ne_zero fun h ↦ ha (by simp [h])
  have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ ha (by simp [h])
  have hx₁ : 0 < x₁ := Nat.pos_of_ne_zero fun h ↦ ha (by simpa [h] using hdiv)
  have hcut : max x x₁ ≤ x * b :=
    max_le (Nat.le_mul_of_pos_right _ hb) (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdiv)
  have hfloor : ⌊max (x : ℝ) (x₁ : ℝ)⌋₊ ≤ x * b := by
    rwa [← Nat.cast_max, Nat.floor_natCast]
  have hweight (v : Φ) : ((if v ∈ B then b else x * b / x₁ : ℕ) : ℝ) =
      if v ∈ B then ((x * b : ℕ) : ℝ) / (x : ℝ) else ((x * b : ℕ) : ℝ) / (x₁ : ℝ) := by
    split_ifs with hv
    · rw [Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hx.ne')]
    · exact Nat.cast_div_charZero hdiv
  have hB' : ∀ u ∈ B.map e.toEmbedding, ZMod.unitsMap (P.q₀_dvd_q₁ s) u = -1 := by
    rintro u hu
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
    exact hB v hv
  have hA : (univ.filter (fun v : Φ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) (e v) = 1)).card =
      (univ.filter (fun u : (ZMod (P.q₁ s))ˣ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) u = 1)).card :=
    card_equiv e (by simp)
  simp_rw [hweight]
  rw [← P.totalRemainder_eq_sum_of_placeEquiv e B, hA, ← card_map (f := e.toEmbedding) (s := B)]
  exact P.totalRemainder_eq_primeRemainder hB' (Nat.cast_nonneg _) (Nat.cast_pos.mpr hx)
    (Nat.cast_pos.mpr hx₁) hfloor

/-- At order `x * D.b`, the total remainder of admissible data is the sum of the signed
`q₀`-progression difference at `x` and `D.x₁` over the `b`-places and the modulus-one
remainder at `D.x₁` over the class-one places, scaled by the order. -/
theorem totalRemainder_eq_oneSidedRemainders (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ =
      (x : ℝ) * D.b *
        ((D.bPlaces.card : ℝ) * (primeRemainder P.d P.q₀ x - primeRemainder P.d P.q₀ D.x₁) +
          ((univ.filter fun v ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) v = 1).card : ℝ) *
            primeRemainder P.d 1 D.x₁) := by
  have hx₁b : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have hcut : ⌊max (x : ℝ) D.x₁⌋₊ ≤ x * D.b := by
    rw [← Nat.cast_max, Nat.floor_natCast]
    exact max_le (Nat.le_mul_of_pos_right _ D.b_pos)
      (hx₁b.trans (Nat.le_mul_of_pos_left _ D.x_pos))
  exact P.totalRemainder_eq_primeRemainder D.bPlaces_class (by positivity)
    (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.x₁_pos) hcut

end TauCeti.OneSidedBound.Parameters
