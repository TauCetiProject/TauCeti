/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LongRowReturns

/-!
# Long-row collisions outside a set of places

Let `D` be admissible data with long order `a = x * b`. For a set `S` of cyclotomic places, a
*collision outside `S`* at `p` is a pair `(τ, e)` with `e ∈ I_p` and both `τ` and its partner
`u(-p ^ e) τ` long-row places outside `S`. The *collision sum* `coll_p(S)` adds `a / p ^ e` over
the collisions. At a prime `p`, with no places removed, it is the unmarked long-row collision
cost `Parameters.longRowCollisionCost` of `LongRowReturns`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.IsCollision`
* `TauCeti.OneSidedBound.AdmissibleData.collisionSum`

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.collisionSum_empty`: at a prime, `coll_p(∅)` is the
  long-row collision cost.
* `TauCeti.OneSidedBound.AdmissibleData.collisionSum_eq_zero_of_legendreSym_ne_neg_one` and
  `TauCeti.OneSidedBound.AdmissibleData.collisionSum_eq_zero_of_aPlaces_subset`: ramified and
  split primes, and sets containing all long-row places, have no collisions.
* `TauCeti.OneSidedBound.AdmissibleData.IsCollision.legendreSym_eq_neg_one`: a prime with a
  collision is inert in the quadratic base.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Size/ShortColumns.lean`, declarations `New.Data.IsCollision` and
`New.Data.collisionSum`.
-/

public noncomputable section

open Finset TauCeti.ComplexMultiplication

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-! ### Collisions -/

/-- A *collision outside `S`* at `p`: an exponent `e ∈ I_p` such that `τ` and its partner
`u(-p ^ e) τ` are both long-row places outside `S`. -/
def IsCollision (p : ℕ) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ S ∧
    P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ ∈ D.aPlaces \ S

variable {D} {p e : ℕ} {S T : Finset (ZMod (P.q₁ (22 * D.e)))ˣ} {τ : (ZMod (P.q₁ (22 * D.e)))ˣ}

/-- Unfold the collision condition. -/
theorem isCollision_iff :
    D.IsCollision p S τ e ↔ e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ S ∧
      P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ ∈ D.aPlaces \ S := Iff.rfl

/-- A collision outside a set is a collision outside every subset. -/
theorem IsCollision.mono (hST : S ⊆ T) (h : D.IsCollision p T τ e) : D.IsCollision p S τ e :=
  ⟨h.1, sdiff_subset_sdiff subset_rfl hST h.2.1, sdiff_subset_sdiff subset_rfl hST h.2.2⟩

/-- There are no collisions outside a set containing all long-row places. -/
theorem not_isCollision_of_aPlaces_subset (hS : D.aPlaces ⊆ S) : ¬ D.IsCollision p S τ e :=
  fun h ↦ (mem_sdiff.mp h.2.1).2 (hS (mem_sdiff.mp h.2.1).1)

/-- At a long-row place and a prime, the collisions outside `∅` are the long-row returns. -/
theorem isCollision_empty_iff (hp : p.Prime) (hτ : τ ∈ D.aPlaces) :
    D.IsCollision p ∅ τ e ↔ e ∈ P.longRowReturnExponents p := by
  rw [isCollision_iff, sdiff_empty, mem_aPlaces, mem_aPlaces]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (P.mem_longRowReturnExponents_iff_partner hp h.1 (D.mem_aPlaces.mp hτ)).mpr h.2.2
  · have he := ((P.mem_longRowReturnExponents_iff).mp h).1
    exact ⟨he, D.mem_aPlaces.mp hτ,
      (P.mem_longRowReturnExponents_iff_partner hp he (D.mem_aPlaces.mp hτ)).mp h⟩

/-- A ramified or split prime has no collisions. -/
theorem not_isCollision_of_legendreSym_ne_neg_one (hp : legendreSym P.d p ≠ -1) :
    ¬ D.IsCollision p S τ e := by
  intro h
  rcases eq_or_ne p P.d with rfl | hd
  · have hτ := (mem_sdiff.mp h.2.1).1
    have he := (isCollision_empty_iff P.prime_d hτ).mp (h.mono (empty_subset _))
    rwa [P.longRowReturnExponents_eq_empty_of_legendreSym_ne_neg_one hp] at he
  · have he := h.1
    rwa [positivePartnerExponents_of_ne_of_legendreSym_ne_neg_one hd hp] at he

/-- A prime with a collision is inert in the quadratic base. -/
theorem IsCollision.legendreSym_eq_neg_one (h : D.IsCollision p S τ e) :
    legendreSym P.d p = -1 := by
  by_contra hp
  exact not_isCollision_of_legendreSym_ne_neg_one hp h

/-- The exponent of a collision is odd. -/
theorem IsCollision.odd (h : D.IsCollision p S τ e) : Odd e := by
  by_cases hp : legendreSym P.d p = -1
  · exact (mem_positivePartnerExponents_iff_odd hp).mp h.1
  · exact absurd h (not_isCollision_of_legendreSym_ne_neg_one hp)

/-! ### The collision sum -/

variable (D) in
open scoped Classical in
/-- The collision sum: `a / p ^ e` added over the collisions `(τ, e)` outside `S`. -/
def collisionSum (p : ℕ) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  ∑ τ, ∑' e : ℕ, if D.IsCollision p S τ e then ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ e else 0

variable (D) in
open scoped Classical in
/-- Unfold the collision sum. -/
theorem collisionSum_def (p : ℕ) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) : D.collisionSum p S =
    ∑ τ, ∑' e : ℕ, if D.IsCollision p S τ e then ((x * D.b : ℕ) : ℝ) / (p : ℝ) ^ e else 0 :=
  (rfl)

/-- The collision sum is nonnegative. -/
theorem collisionSum_nonneg : 0 ≤ D.collisionSum p S :=
  sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- Without collisions the collision sum vanishes. -/
theorem collisionSum_eq_zero_of_forall_not_isCollision
    (h : ∀ τ e, ¬ D.IsCollision p S τ e) : D.collisionSum p S = 0 := by
  classical
  simp [collisionSum, h]

/-- A ramified or split prime has collision sum zero. -/
@[simp] theorem collisionSum_eq_zero_of_legendreSym_ne_neg_one (hp : legendreSym P.d p ≠ -1) :
    D.collisionSum p S = 0 :=
  collisionSum_eq_zero_of_forall_not_isCollision fun _ _ ↦
    not_isCollision_of_legendreSym_ne_neg_one hp

/-- The collision sum vanishes outside a set containing all long-row places. -/
@[simp] theorem collisionSum_eq_zero_of_aPlaces_subset (hS : D.aPlaces ⊆ S) :
    D.collisionSum p S = 0 :=
  collisionSum_eq_zero_of_forall_not_isCollision fun _ _ ↦ not_isCollision_of_aPlaces_subset hS

/-- At a prime, the collision sum outside `∅` is the long-row collision cost of `LongRowReturns`
at level `22 e` and long order `x * b`. -/
@[simp] theorem collisionSum_empty (hp : p.Prime) :
    D.collisionSum p ∅ = P.longRowCollisionCost (22 * D.e) p ((x : ℝ) * D.b) := by
  classical
  rw [collisionSum_def, ← sum_subset (subset_univ D.aPlaces) fun τ _ hτ ↦ ?_]
  · rw [P.longRowCollisionCost_eq_mul_tsum, ← D.card_aPlaces]
    simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, one_mul]
    refine sum_congr rfl fun τ hτ ↦ ?_
    rw [_root_.tsum_subtype _ fun e : ℕ ↦ (x : ℝ) * D.b / (p : ℝ) ^ e]
    refine tsum_congr fun e ↦ ?_
    simp [Set.indicator_apply, isCollision_empty_iff hp hτ]
  · refine (tsum_congr fun e ↦ ite_eq_right fun h ↦ absurd (mem_sdiff.mp h.2.1).1 hτ).trans ?_
    exact tsum_zero

end TauCeti.OneSidedBound.AdmissibleData
