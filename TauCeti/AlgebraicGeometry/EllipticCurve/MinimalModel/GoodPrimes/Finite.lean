/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel

/-!
# Good reduction at all but finitely many rational primes

In the prime indexing of `WeierstrassCurve.goodReductionPrimes`, the bad primes of an elliptic
curve over `ℚ` form a finite set. Any integral equation in the isomorphism class bounds the
exceptional set by the prime divisors of its nonzero discriminant. So all but a bounded number
of the `π(x)` primes up to `x` are good.

See J. H. Silverman, *The Arithmetic of Elliptic Curves*, VII.1.
-/

public section

open Filter Finset

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- Only finitely many rational primes have bad reduction. -/
theorem finite_not_hasGoodReductionAt : {p : Nat.Primes | ¬ E.HasGoodReductionAt p}.Finite := by
  obtain ⟨C, hC⟩ := exists_smul_isIntegral ℤ E
  let W := integralModel ℤ (C • E)
  have hW : W.baseChange ℚ = C • E := baseChange_integralModel_eq ℤ _
  have hΔ : W.Δ ≠ 0 := by
    intro h0
    have h := (C • E).isUnit_Δ.ne_zero
    rw [← hW, baseChange, map_Δ, h0, map_zero] at h
    exact h rfl
  refine ((Set.finite_Iic W.Δ.natAbs).preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  have hd : (p : ℤ) ∣ W.Δ := by
    by_contra h
    have hgood := W.hasGoodReductionAt_baseChange_of_not_dvd p h
    rw [hW] at hgood
    exact hp ((E.hasGoodReductionAt_smul C).mp hgood)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

/-- The sample of good primes below a growing cutoff is eventually nonempty. -/
theorem eventually_goodReductionPrimes_nonempty :
    ∀ᶠ x in atTop, (E.goodReductionPrimes x).Nonempty := by
  classical
  let S := E.finite_not_hasGoodReductionAt.toFinset
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (S.sup Subtype.val + 1)
  have hgood : E.HasGoodReductionAt ⟨p, hp⟩ := by
    by_contra hbad
    have hmem : (⟨p, hp⟩ : Nat.Primes) ∈ S :=
      (Set.Finite.mem_toFinset _).mpr hbad
    exact Nat.not_succ_le_self _ (hle.trans (Finset.le_sup (f := Subtype.val) hmem))
  exact (eventually_ge_atTop p).mono fun _ hx ↦
    ⟨⟨p, hp⟩, (E.mem_goodReductionPrimes).2 ⟨hx, hgood⟩⟩

/-- All but a bounded number of the `π(x)` primes up to `x` are good. -/
theorem exists_primeCounting_le_card_goodReductionPrimes_add :
    ∃ B : ℕ, ∀ x, Nat.primeCounting x ≤ #(E.goodReductionPrimes x) + B := by
  classical
  refine ⟨#E.finite_not_hasGoodReductionAt.toFinset, fun x ↦ ?_⟩
  let Q : Finset Nat.Primes := (range (x + 1)).subtype Nat.Prime
  have hbad : Q \ E.goodReductionPrimes x ⊆ E.finite_not_hasGoodReductionAt.toFinset :=
    fun p hp ↦ by
      obtain ⟨hpQ, hpg⟩ := Finset.mem_sdiff.mp hp
      have hpx : (p : ℕ) ≤ x := Nat.lt_succ_iff.mp (mem_range.mp (mem_subtype.mp hpQ))
      exact (Set.Finite.mem_toFinset _).mpr fun hgood ↦
        hpg ((E.mem_goodReductionPrimes).mpr ⟨hpx, hgood⟩)
  calc Nat.primeCounting x = #Q := by
        rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
        exact (card_subtype _ _).symm
    _ ≤ #(Q \ E.goodReductionPrimes x) + #(E.goodReductionPrimes x) := card_le_card_sdiff_add_card
    _ ≤ #E.finite_not_hasGoodReductionAt.toFinset + #(E.goodReductionPrimes x) :=
      Nat.add_le_add_right (card_le_card hbad) _
    _ = _ := add_comm _ _

end WeierstrassCurve
