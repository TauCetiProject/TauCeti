/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AllowedLoss
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Collisions of long rows at cyclotomic places

A collision occurs when a place and its prime-power partner are both in the identity
fibre over the base modulus and neither has been removed. The ramified prime cannot
produce a collision. At an inert prime the collision exponents are odd multiples of
the order of the negative residue modulo the base modulus. Away from the exceptional
primes this gives a geometric tail small enough to fit in the local loss budget.

The collision convention and estimates are those of `New.Data.IsCollision`,
`New.Data.collisionSum_le` and `New.Data.mul_collisionSum_le_loss` in
`New/UpperBound/Size/ShortColumns.lean` and `New/UpperBound/Divisibility/JetExponent.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src) at `72fead1`.
-/

public section

open Finset

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters)

/-- The order of the unit label of `-p` at the base modulus. For a nonunit residue the
label is the identity, as for `placeOfInt`. -/
noncomputable def negativeResidueOrder (p : ℕ) : ℕ :=
  orderOf (Units.unitOrOne (-(p : ZMod P.q₀)))

/-- The order is computed on the residue using the unit-or-identity convention. -/
theorem negativeResidueOrder_def (p : ℕ) :
    P.negativeResidueOrder p = orderOf (Units.unitOrOne (-(p : ZMod P.q₀))) := (rfl)

/-- At an exceptional prime, the order of the negative residue is odd and at most the
least exponent for which `p` to that power reaches the chain length `m`. The congruence
classes `±1` modulo `m` are excluded, since they have an enlarged loss budget. -/
def IsExceptional (m p : ℕ) : Prop :=
  legendreSym P.d p = -1 ∧ ¬(m ∣ p - 1 ∨ m ∣ p + 1) ∧
    Odd (P.negativeResidueOrder p) ∧ P.negativeResidueOrder p ≤ Nat.clog p m

/-- The three tests for exceptionality: inertness, congruence modulo the chain length,
and the parity and size of the order at the base modulus. -/
theorem isExceptional_iff {m p : ℕ} :
    P.IsExceptional m p ↔ legendreSym P.d p = -1 ∧ ¬(m ∣ p - 1 ∨ m ∣ p + 1) ∧
      Odd (P.negativeResidueOrder p) ∧ P.negativeResidueOrder p ≤ Nat.clog p m := (Iff.rfl)

/-- A collision at exponent `e` outside `S`: the exponent contributes to the local prime
sum, and `τ` and its partner are both in the identity fibre and outside `S`. -/
def IsCollision {s : ℕ} (p : ℕ) (S : Set (ZMod (P.q₁ s))ˣ)
    (τ : (ZMod (P.q₁ s))ˣ) (e : ℕ) : Prop :=
  0 < e ∧ (p = P.d ∨ legendreSym P.d p = -1 ∧ Odd e) ∧
    ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1 ∧ τ ∉ S ∧
    ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ) ^ e) * τ) = 1 ∧
    P.placeOfInt s (-(p : ℤ) ^ e) * τ ∉ S

/-- For a place in the identity fibre and an odd exponent, the partner is in the same
fibre precisely when the exponent is divisible by the order of the negative residue. -/
theorem unitsMap_placeOfInt_mul_eq_one_iff_dvd {s p e : ℕ} {τ : (ZMod (P.q₁ s))ˣ}
    (hτ : ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1) (he : Odd e) :
    ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ) ^ e) * τ) = 1 ↔
      P.negativeResidueOrder p ∣ e := by
  rw [map_mul, hτ, mul_one, ← he.neg_pow, P.placeOfInt_pow, map_pow,
    ← orderOf_dvd_iff_pow_eq_one, P.unitsMap_placeOfInt, P.negativeResidueOrder_def]
  simp

/-- Only inert primes collide: the ramified prime has no power congruent to `-1` at the
base modulus. For inert primes the order criterion replaces the partner's fibre test. -/
theorem isCollision_iff {s p e : ℕ} {S : Set (ZMod (P.q₁ s))ˣ} {τ : (ZMod (P.q₁ s))ˣ} :
    P.IsCollision p S τ e ↔ legendreSym P.d p = -1 ∧ Odd e ∧
      P.negativeResidueOrder p ∣ e ∧ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1 ∧ τ ∉ S ∧
      P.placeOfInt s (-(p : ℤ) ^ e) * τ ∉ S := by
  constructor
  · rintro ⟨_, rfl | ⟨hp, he⟩, hτ, hS, hpart, hpartS⟩
    · rw [map_mul, hτ, mul_one, P.unitsMap_placeOfInt] at hpart
      have hu : IsUnit (P.d : ZMod P.q₀) :=
        (ZMod.isUnit_iff_coprime _ _).2
          ((P.coprime_q₁_d 0).symm.of_dvd_right (P.q₀_dvd_q₁ 0))
      have hval := Units.val_unitOrOne_of_isUnit ((hu.pow e).neg)
      push_cast at hpart
      rw [hpart, Units.val_one] at hval
      exact (P.d_pow_ne_neg_one e (by simpa using congrArg Neg.neg hval.symm)).elim
    · exact ⟨hp, he, (P.unitsMap_placeOfInt_mul_eq_one_iff_dvd hτ he).1 hpart, hτ, hS, hpartS⟩
  · rintro ⟨hp, he, hd, hτ, hS, hpartS⟩
    exact ⟨he.pos, Or.inr ⟨hp, he⟩, hτ, hS,
      (P.unitsMap_placeOfInt_mul_eq_one_iff_dvd hτ he).2 hd, hpartS⟩

open Classical in
/-- The total charge `a / p^e` over collisions outside `S`, with long-row length `a`. -/
noncomputable def collisionSum {s : ℕ} (p a : ℕ) (S : Set (ZMod (P.q₁ s))ˣ) : ℝ :=
  ∑ τ : (ZMod (P.q₁ s))ˣ, ∑' e : ℕ, if P.IsCollision p S τ e then (a : ℝ) / (p : ℝ) ^ e else 0

open Classical in
/-- Expand the collision charge as the sum over places and exponents. -/
theorem collisionSum_def {s : ℕ} (p a : ℕ) (S : Set (ZMod (P.q₁ s))ˣ) :
    P.collisionSum p a S =
      ∑ τ : (ZMod (P.q₁ s))ˣ, ∑' e : ℕ,
        if P.IsCollision p S τ e then (a : ℝ) / (p : ℝ) ^ e else 0 := (rfl)

/-- The charge is nonnegative. -/
theorem collisionSum_nonneg {s p a : ℕ} {S : Set (ZMod (P.q₁ s))ˣ} :
    0 ≤ P.collisionSum p a S := by
  rw [P.collisionSum_def]
  exact sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by split <;> positivity

/-- When marking leaves no collisions, the charge vanishes. -/
theorem collisionSum_eq_zero_of_forall_not_isCollision {s p a : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}
    (h : ∀ τ e, ¬ P.IsCollision p S τ e) : P.collisionSum p a S = 0 := by
  simp [P.collisionSum_def, h]

/-- Only primes of Legendre symbol `-1` can contribute to the collision charge. -/
@[simp] theorem collisionSum_eq_zero_of_legendreSym_ne_neg_one {s p a : ℕ}
    {S : Set (ZMod (P.q₁ s))ˣ} (hp : legendreSym P.d p ≠ -1) : P.collisionSum p a S = 0 :=
  P.collisionSum_eq_zero_of_forall_not_isCollision fun _ _ h ↦ hp (P.isCollision_iff.mp h).1

/-- When every collision outside `S` has exponent at least `o`, the total charge is bounded
by `2 f a / p^o`, where `f` is the number of cyclotomic place labels. -/
theorem collisionSum_le {s p a o : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}
    (ho : ∀ {τ e}, P.IsCollision p S τ e → o ≤ e) :
    P.collisionSum p a S ≤ 2 * ((P.q₁ s).totient : ℝ) * a / (p : ℝ) ^ o := by
  classical
  by_cases hp : 2 ≤ p
  swap
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals rw [P.collisionSum_eq_zero_of_legendreSym_ne_neg_one (by simp)]; positivity
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [P.collisionSum_def]
  calc
    _ ≤ ∑ _τ : (ZMod (P.q₁ s))ˣ, 2 * (a : ℝ) / (p : ℝ) ^ o := by
      refine sum_le_sum fun τ _ ↦ ?_
      let t (e : ℕ) := if P.IsCollision p S τ e then (a : ℝ) / (p : ℝ) ^ e else 0
      -- Reindex the supported terms to start at `o`, then majorize each successive
      -- term by a geometric progression of ratio `1/2`.
      have hs : Function.support t ⊆ Set.range (o + ·) := by
        intro e he
        have h : P.IsCollision p S τ e := by
          by_contra hn
          exact he (ite_eq_right hn)
        exact ⟨e - o, Nat.add_sub_of_le (ho h)⟩
      calc
        ∑' e, t e = ∑' j, t (o + j) := ((add_right_injective o).tsum_eq hs).symm
        _ ≤ 2 * (a : ℝ) / (p : ℝ) ^ o := by
          refine (Real.le_norm_self _).trans
            (tsum_of_norm_bounded (hasSum_geometric_two' _) fun j ↦ ?_)
          calc
            ‖t (o + j)‖ ≤ (a : ℝ) / (p : ℝ) ^ (o + j) := by
              by_cases h : P.IsCollision p S τ (o + j)
              · simp only [t, ite_eq_left h, Real.norm_of_nonneg (by positivity :
                  0 ≤ (a : ℝ) / (p : ℝ) ^ (o + j)), le_refl]
              · simp only [t, ite_eq_right h, norm_zero]
                positivity
            _ = (a : ℝ) / (p : ℝ) ^ o / (p : ℝ) ^ j := by rw [pow_add, div_div]
            _ ≤ (a : ℝ) / (p : ℝ) ^ o / 2 ^ j := by gcongr
            _ = 2 * (a : ℝ) / (p : ℝ) ^ o / 2 / 2 ^ j := by ring
    _ = _ := by rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]; ring

/-- With no exceptional prime, the collision charge for the entire chain fits in the
local loss budget. The bound works for arbitrary marking, including the empty set.
The small-prime cutoff is not needed: either the budget is enlarged by `m`, or all
collision exponents exceed `Nat.clog p m`. -/
theorem mul_collisionSum_le_loss {s m p a b : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}
    (hb : 2 ≤ Real.log b ^ 2) (h : ¬ P.IsExceptional m p) :
    (m : ℝ) * P.collisionSum p a S ≤ primeLoss m (P.q₁ s).totient a b p := by
  by_cases hp : legendreSym P.d p = -1
  swap
  · rw [P.collisionSum_eq_zero_of_legendreSym_ne_neg_one hp, mul_zero]
    exact primeLoss_nonneg ..
  have hp₂ : 2 ≤ p := by
    by_contra! hlt
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals simp at hp
  by_cases hmp : m ∣ p - 1 ∨ m ∣ p + 1
  · rw [primeLoss_of_dvd _ _ _ hmp]
    calc
      _ ≤ (m : ℝ) * (2 * ((P.q₁ s).totient : ℝ) * a / (p : ℝ) ^ 1) := by
        gcongr
        exact P.collisionSum_le fun hc ↦ (P.isCollision_iff.mp hc).2.1.pos
      _ = (P.q₁ s).totient * a * 2 * ((m : ℝ) / p) := by rw [pow_one]; ring
      _ ≤ _ := by gcongr
  · have ho {τ e} (hc : P.IsCollision p S τ e) : Nat.clog p m + 1 ≤ e := by
      obtain ⟨_, he, hd, _⟩ := P.isCollision_iff.mp hc
      have hl : Nat.clog p m < P.negativeResidueOrder p :=
        lt_of_not_ge fun hle ↦ h (P.isExceptional_iff.mpr ⟨hp, hmp, he.of_dvd_nat hd, hle⟩)
      exact hl.trans_le (Nat.le_of_dvd he.pos hd)
    have hm : (m : ℝ) ≤ (p : ℝ) ^ Nat.clog p m := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < p) m
    rw [primeLoss_of_not_dvd _ _ _ hmp]
    calc
      _ ≤ (p : ℝ) ^ Nat.clog p m * (2 * ((P.q₁ s).totient : ℝ) * a /
          (p : ℝ) ^ (Nat.clog p m + 1)) :=
        mul_le_mul hm (P.collisionSum_le ho) (P.collisionSum_nonneg) (by positivity)
      _ = 2 * ((P.q₁ s).totient : ℝ) * a / p := by
        rw [pow_succ]
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        field_simp
      _ = (P.q₁ s).totient * a * 2 / p := by ring
      _ ≤ _ := by gcongr

end TauCeti.OneSidedBound.Parameters
