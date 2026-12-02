/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.PartnerExponents
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import Mathlib.Algebra.Order.Floor.Ring
import TauCeti.Analysis.SpecificLimits.OddGeometric
import TauCeti.NumberTheory.LegendreSymbol.NegOne
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.Padics.Basic

/-!
# Prime-power returns to the long rows

The long rows of a theta lift belong to the places of base class `1`. For an allowed
prime-power exponent, the partner returns to this class exactly at base residue `-1`.
For an inert prime the returning exponents are the odd multiples of the order of the
signed base residue. Summing that geometric progression gives the collision cost and
hence the power of the rational prime that clears the cost through a chain of lifts.

The collision weights and the clearing scale come from `New.Data.collisionSum` and
`New.Data.collisionExponent` in `New/UpperBound/Size/ShortColumns.lean` of
[lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

namespace TauCeti.OneSidedBound.Parameters

open ComplexMultiplication

/-- The positive partner exponents whose signed prime power returns a long row to the
base class `1`. The exponent set is independent of the starting place and tower level. -/
def longRowReturnExponents (P : Parameters) (p : ℕ) : Set ℕ :=
  {e | e ∈ positivePartnerExponents P.d p ∧ (p : ZMod P.q₀) ^ e = -1}

/-- A return requires an allowed exponent and base residue `-1` for the prime power. -/
@[simp]
theorem mem_longRowReturnExponents_iff (P : Parameters) {p e : ℕ} :
    e ∈ P.longRowReturnExponents p ↔
      e ∈ positivePartnerExponents P.d p ∧ (p : ZMod P.q₀) ^ e = -1 := (Iff.rfl)

/-- At each long row, the tower partner at an allowed prime-power exponent is another
long row exactly at the return exponents. -/
theorem mem_longRowReturnExponents_iff_partner (P : Parameters) {p e s : ℕ}
    (hp : p.Prime) (he : e ∈ positivePartnerExponents P.d p)
    {τ : (ZMod (P.q₁ s))ˣ} (hτ : ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1) :
    e ∈ P.longRowReturnExponents p ↔
      ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ) ^ e) * τ) = 1 := by
  have hunit : IsUnit (p : ZMod P.q₀) := by
    rw [ZMod.isUnit_iff_coprime]
    rcases mem_partnerExponents_iff.mp (mem_positivePartnerExponents_iff.mp he).1 with rfl | ⟨h, _⟩
    · exact (P.coprime_q₁_d s).symm.coprime_dvd_right (P.q₀_dvd_q₁ s)
    · exact hp.coprime_iff_not_dvd.mpr fun hd ↦
        (by decide : (-1 : ℤ) ≠ 1) (h.symm.trans
          (P.legendreSym_eq_one_of_dvd_q₁ (hd.trans (P.q₀_dvd_q₁ s))))
  have hu : IsUnit ((-(p : ℤ) ^ e : ℤ) : ZMod P.q₀) := by
    push_cast
    exact (hunit.pow e).neg
  rw [map_mul, hτ, mul_one, mem_longRowReturnExponents_iff, and_iff_right he, ← Units.val_inj,
    P.val_unitsMap_placeOfInt_of_isUnit (P.q₀_dvd_q₁ s) hu, Units.val_one]
  push_cast
  exact neg_eq_iff_eq_neg.symm

/-- The ramified prime and split primes have no positive long-row returns. -/
theorem longRowReturnExponents_eq_empty_of_legendreSym_ne_neg_one (P : Parameters) {p : ℕ}
    (h : legendreSym P.d p ≠ -1) : P.longRowReturnExponents p = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨hpos, hpow⟩ := (P.mem_longRowReturnExponents_iff).mp he
  rcases eq_or_ne p P.d with rfl | hpd
  · exact P.d_pow_ne_neg_one e hpow
  · rwa [positivePartnerExponents_of_ne_of_legendreSym_ne_neg_one hpd h] at hpos

/-- For an inert prime, the long-row returns are the odd multiples of the order of its
signed residue at the base level. -/
theorem mem_longRowReturnExponents_iff_odd_and_dvd (P : Parameters) {p e : ℕ}
    (h : legendreSym P.d p = -1) :
    e ∈ P.longRowReturnExponents p ↔ Odd e ∧ orderOf (-(p : ZMod P.q₀)) ∣ e := by
  rw [mem_longRowReturnExponents_iff, mem_positivePartnerExponents_iff_odd h]
  refine and_congr_right fun he ↦ ?_
  rw [orderOf_dvd_iff_pow_eq_one, he.neg_pow, neg_eq_iff_eq_neg]

/-- For an inert prime with odd signed order `o`, the unmarked collision cost of one long
row of order `a` is `a · p^o / (p^(2o) - 1)`. It vanishes when the signed order is not odd. -/
theorem hasSum_div_pow_longRowReturnExponents (P : Parameters) {p : ℕ}
    (h : legendreSym P.d p = -1) (a : ℝ) :
    let o := orderOf (-(p : ZMod P.q₀))
    HasSum (fun e : P.longRowReturnExponents p ↦ a / (p : ℝ) ^ (e : ℕ))
      (if Odd o then a * (p : ℝ) ^ o / (((p : ℝ) ^ o) ^ 2 - 1) else 0) := by
  intro o
  by_cases ho : Odd o
  · rw [ite_eq_left ho]
    have ho₀ : 0 < o := ho.pos
    have hp : (1 : ℝ) < p := by
      exact_mod_cast one_lt_two.trans_le (two_le_of_legendreSym_eq_neg_one h)
    have hset : P.longRowReturnExponents p = Set.range (fun j : ℕ ↦ o * (2 * j + 1)) := by
      ext e
      rw [P.mem_longRowReturnExponents_iff_odd_and_dvd h]
      constructor
      · rintro ⟨he, k, rfl⟩
        obtain ⟨j, rfl⟩ := odd_iff_exists_bit1.mp (Nat.odd_mul.mp he).2
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨ho.mul (odd_iff_exists_bit1.mpr ⟨j, rfl⟩), dvd_mul_right _ _⟩
    have hinj : Function.Injective (fun j : ℕ ↦ o * (2 * j + 1)) :=
      (mul_right_injective₀ ho₀.ne').comp ((add_left_injective 1).comp
        (mul_right_injective₀ two_ne_zero))
    rw [hset, hinj.hasSum_range_iff (f := fun e ↦ a / (p : ℝ) ^ e)]
    exact (hasSum_div_pow_two_mul_add_one a (one_lt_pow₀ hp ho₀.ne')).congr fun j ↦
      by simp only [Function.comp_apply, pow_mul]
  · rw [ite_eq_right ho]
    have hset : P.longRowReturnExponents p = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      obtain ⟨he, k, hk⟩ := (P.mem_longRowReturnExponents_iff_odd_and_dvd h).mp he
      exact ho (Nat.odd_mul.mp (hk ▸ he)).1
    rw [hset]
    exact hasSum_empty

/-- The collision cost with no long rows removed: sum the reciprocal prime powers
that return to the long-row class, for each place of that class. -/
noncomputable def longRowCollisionCost (P : Parameters) (s p : ℕ) (a : ℝ) : ℝ :=
  ∑ _ : {τ : (ZMod (P.q₁ s))ˣ // ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1},
    ∑' e : P.longRowReturnExponents p, a / (p : ℝ) ^ (e : ℕ)

/-- The unmarked cost is the single-row cost times the number of long rows, which is the
relative degree of the cyclotomic tower. -/
theorem longRowCollisionCost_eq_mul_tsum (P : Parameters) (s p : ℕ) (a : ℝ) :
    P.longRowCollisionCost s p a = (towerDeg s : ℝ) *
      ∑' e : P.longRowReturnExponents p, a / (p : ℝ) ^ (e : ℕ) := by
  simp [longRowCollisionCost, nsmul_eq_mul]

/-- There is no unmarked collision cost at a ramified or split prime. -/
@[simp] theorem longRowCollisionCost_eq_zero_of_legendreSym_ne_neg_one (P : Parameters)
    {p : ℕ} (h : legendreSym P.d p ≠ -1) (s : ℕ) (a : ℝ) :
    P.longRowCollisionCost s p a = 0 := by
  rw [P.longRowCollisionCost_eq_mul_tsum,
    P.longRowReturnExponents_eq_empty_of_legendreSym_ne_neg_one h, tsum_empty, mul_zero]

/-- The collision cost at an inert prime is the odd geometric sum times the number of long
rows. An even signed order gives no collision. -/
theorem longRowCollisionCost_of_legendreSym_eq_neg_one (P : Parameters) {p : ℕ}
    (h : legendreSym P.d p = -1) (s : ℕ) (a : ℝ) :
    let o := orderOf (-(p : ZMod P.q₀))
    P.longRowCollisionCost s p a = (towerDeg s : ℝ) *
      (if Odd o then a * (p : ℝ) ^ o / (((p : ℝ) ^ o) ^ 2 - 1) else 0) := by
  intro o
  rw [P.longRowCollisionCost_eq_mul_tsum, (P.hasSum_div_pow_longRowReturnExponents h a).tsum_eq]

end TauCeti.OneSidedBound.Parameters

namespace TauCeti.OneSidedBound.AdmissibleData

open scoped NNReal

/-- The power of `p` used to clear all long-row collisions: the ceiling of
`2 * m * f * a / p` for the chain length `m`, place count `f`, and total order `a`. -/
noncomputable def collisionClearingExponent {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) (p : ℕ) : ℕ :=
  ⌈2 * (2 : ℝ) ^ D.e * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) / p⌉₊

/-- Compute the clearing exponent from the chain length, number of places and total order. -/
theorem collisionClearingExponent_def {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) (p : ℕ) :
    D.collisionClearingExponent p =
      ⌈2 * (2 : ℝ) ^ D.e * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) / p⌉₊ := (rfl)

/-- The collision clearing exponent `⌈2mfa/p⌉₊` pays for all long-row returns along the
chain, including at the exceptional primes. Here `m = 2 ^ D.e`, `a = x * D.b`, and `f`
is the number of places of the host. -/
theorem mul_longRowCollisionCost_le_collisionClearingExponent {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) (p : ℕ) :
    (2 : ℝ) ^ D.e * P.longRowCollisionCost (22 * D.e) p ((x : ℝ) * D.b) ≤
      (D.collisionClearingExponent p : ℝ) := by
  rw [D.collisionClearingExponent_def]
  refine le_trans ?_ (Nat.le_ceil _)
  by_cases h : legendreSym P.d p = -1
  · rw [P.longRowCollisionCost_of_legendreSym_eq_neg_one h]
    split_ifs with ho
    · let q : ℝ := (p : ℝ) ^ orderOf (-(p : ZMod P.q₀))
      have hp : (2 : ℝ) ≤ p := by exact_mod_cast two_le_of_legendreSym_eq_neg_one h
      have hpq : (p : ℝ) ≤ q := le_self_pow₀ (by linarith) ho.pos.ne'
      have hq : 2 ≤ q := hp.trans hpq
      have hq' : q / (q ^ 2 - 1) ≤ 2 / (p : ℝ) := by
        apply (div_le_div_iff₀ (by nlinarith only [hq, sq_nonneg (q - 2)]) (by linarith)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hpq (by positivity : 0 ≤ q), sq_nonneg (q - 2)]
      have hcard : towerDeg (22 * D.e) ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ := by
        rw [← P.card_unitsMap_q₁_fiber (22 * D.e) 1]
        exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      calc
        _ = (2 : ℝ) ^ D.e * towerDeg (22 * D.e) * ((x : ℝ) * D.b) * (q / (q ^ 2 - 1)) := by
          dsimp only [q]
          ring
        _ ≤ (2 : ℝ) ^ D.e * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) * (2 / p) := by
          gcongr
          exact div_nonneg (by linarith only [hq]) (by nlinarith only [hq, sq_nonneg (q - 2)])
        _ = _ := by ring
    · simp only [mul_zero]
      positivity
  · rw [P.longRowCollisionCost_eq_zero_of_legendreSym_ne_neg_one h, mul_zero]
    positivity

/-- Multiplying an input to a complex linear coefficient map by the prescribed rational
prime power removes the long-row collision loss from its prime-adic norm bound. -/
theorem norm_iso_apply_smul_le_of_longRowCollisionCost {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) (ι : PrimePadicIso)
    {V : Type*} [AddCommMonoid V] [Module ℂ V] (L : V →ₗ[ℂ] ℂ) {v : V} {B : ℝ}
    (hv : ‖ι.iso (L v)‖ ≤ (ι.prime : ℝ) ^
      (B + (2 : ℝ) ^ D.e * P.longRowCollisionCost (22 * D.e) ι.prime ((x : ℝ) * D.b))) :
    ‖ι.iso (L ((ι.prime : ℂ) ^ D.collisionClearingExponent ι.prime • v))‖ ≤ (ι.prime : ℝ) ^ B := by
  have hp : (1 : ℝ) < ι.prime := by exact_mod_cast ι.fact_prime.out.one_lt
  have hnorm : ‖ι.iso (ι.prime : ℂ)‖ = (ι.prime : ℝ)⁻¹ := by
    rw [map_natCast, TauCeti.norm_natCast_p (p := ι.prime)]
  rw [map_smul, smul_eq_mul, map_mul, norm_mul, map_pow, norm_pow, hnorm,
    ← Real.rpow_natCast, ← Real.rpow_neg_eq_inv_rpow]
  calc
    _ ≤ (ι.prime : ℝ) ^ (-(D.collisionClearingExponent ι.prime : ℝ)) * _ :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (zero_lt_one.trans hp)]
      exact Real.rpow_le_rpow_of_exponent_le hp.le (by
        linarith only [D.mul_longRowCollisionCost_le_collisionClearingExponent ι.prime])

end TauCeti.OneSidedBound.AdmissibleData
