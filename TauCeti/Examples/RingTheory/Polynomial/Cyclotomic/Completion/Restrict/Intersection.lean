/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Intersection
import TauCeti.NumberTheory.Divisors
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Localization.Int
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Image
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

/-!
# Checks for the intersection of the divisor completions

The image of the full cyclotomic completion in the completion at a finite set `T` of positive orders
is the intersection of the images of the divisor completions over `ℤ`, over the localizations
`ℤ[1/Δ]`, where the restrictions from the divisor completions need not be injective, and over `ℚ`.

Over `ℤ`, the intersection is not reached at a finite stage: the image of the completion at the
divisors of a single `N > 0` in `ℤ[q]^{1}` is larger than that of the full completion. The set `T`
has to be finite: no divisor set contains all odd orders `n > 1`, but the restriction of the full
integral completion to these orders is not surjective, as `Φ₂` becomes a unit.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- An element of the completion of `ℤ[q]` at a finite set `T` of positive orders comes from the
full completion exactly when it comes from the completion at the divisors of every `N` whose
divisors contain `T`. -/
example {T : Set ℕ} (hT : T.Finite) (hpos : T ⊆ {n | 0 < n}) (x : CycloCompletion ℤ T) :
    (∃ y, restrict ℤ hpos y = x) ↔
      ∀ (N : ℕ) (hN : T ⊆ (N.divisors : Set ℕ)), ∃ y, restrict ℤ hN y = x := by
  have h := congrArg (x ∈ ·)
    (range_restrict_pos_eq_iInf (fun p hp ↦ .inr hp.isHausdorff_int_span_singleton) hT hpos)
  simpa [Algebra.mem_iInf] using h

/-- The theorem applies over `ℤ[1/Δ]`: the primes dividing `Δ` are invertible, and the ring is
separated for the others. -/
example {Δ : ℕ} (hΔ : Δ ≠ 0) {T : Set ℕ} (hT : T.Finite) (hpos : T ⊆ {n | 0 < n}) :
    (restrict (Localization.Away (Δ : ℤ)) hpos).range =
      ⨅ N : {N : ℕ // T ⊆ (N.divisors : Set ℕ)},
        (restrict (Localization.Away (Δ : ℤ)) N.property).range := by
  refine range_restrict_pos_eq_iInf (fun p hp ↦ ?_) hT hpos
  by_cases h : p ∣ Δ
  · exact .inl ((isUnit_natCast_localizationAway_iff hΔ hp).2 (Nat.mem_primeFactors.2 ⟨hp, h, hΔ⟩))
  · exact .inr ((isHausdorff_span_natCast_localizationAway_iff hΔ hp).2 h)

/-- The theorem applies over `ℚ`, where every prime is invertible. -/
example {T : Set ℕ} (hT : T.Finite) (hpos : T ⊆ {n | 0 < n}) :
    (restrict ℚ hpos).range =
      ⨅ N : {N : ℕ // T ⊆ (N.divisors : Set ℕ)}, (restrict ℚ N.property).range :=
  range_restrict_pos_eq_iInf (fun p hp ↦ .inl (by simpa using hp.ne_zero)) hT hpos

/-- The intersection is not reached at a finite stage: for every `N > 0`, the completion of `ℤ[q]`
at the divisors of `N` has a larger image in `ℤ[q]^{1}` than the full completion. -/
example {N : ℕ} (hN : N ≠ 0) (h1 : {1} ⊆ (N.divisors : Set ℕ)) :
    (restrict ℤ (S := {n | 0 < n}) (T := {1}) (by simp)).range < (restrict ℤ h1).range := by
  have hNpos := Nat.coe_divisors_subset_setOf_pos N
  have hcomp := restrict_comp (R := ℤ) h1 hNpos
  refine lt_of_le_of_ne (hcomp ▸ AlgHom.range_comp_le_range _ _) fun h ↦ ?_
  -- Otherwise restriction from all positive orders to the divisors of `N` is surjective.
  refine restrict_pos_not_surjective Nat.prime_two Nat.prime_two.isHausdorff_int_span_singleton
    (N := 3) (by norm_num [Int.isUnit_iff]) (by decide) (Finset.finite_toSet _)
    ⟨1, h1 rfl⟩ hNpos fun y ↦ ?_
  obtain ⟨x, hx⟩ : restrict ℤ h1 y ∈ (restrict ℤ (S := {n | 0 < n}) (T := {1}) (by simp)).range :=
    h.ge (AlgHom.mem_range_self _ y)
  refine ⟨x, restrict_injective_of_isCycloAdjConnected ((isCycloAdjConnected_divisors_iff hN).2
    fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).isHausdorff_int_span_singleton)
    (Set.singleton_nonempty 1) h1 ?_⟩
  rw [restrict_restrict]
  exact hx

/-- The odd orders `n > 1` are positive. -/
theorem setOf_one_lt_odd_subset_pos : {n : ℕ | 1 < n ∧ Odd n} ⊆ {n | 0 < n} :=
  fun _ hn ↦ Nat.zero_lt_of_lt hn.1

/-- The finiteness of `T` cannot be dropped. No divisor set contains all odd `n > 1`, so the
intersection is everything, but `Φ₂` is a unit in the completion at these orders and its inverse
does not come from the full completion. -/
example : (restrict ℤ setOf_one_lt_odd_subset_pos).range ≠
    ⨅ N : {N : ℕ // {n | 1 < n ∧ Odd n} ⊆ (N.divisors : Set ℕ)}, (restrict ℤ N.property).range := by
  have hempty : IsEmpty {N : ℕ // {n | 1 < n ∧ Odd n} ⊆ (N.divisors : Set ℕ)} := ⟨fun N ↦ by
    have h := Nat.divisor_le (N.property (show 2 * N.val + 3 ∈ _ from ⟨by omega, ⟨N + 1, by ring⟩⟩))
    omega⟩
  rw [iInf_of_empty]
  intro h
  have hu : IsUnit (fromPoly ℤ {n | 1 < n ∧ Odd n} (cyclotomic 2 ℤ)) := by
    refine isUnit_fromPoly_iff_forall_isCoprime.2 fun n ⟨hn, hodd⟩ ↦ ?_
    rw [isCoprime_cyclotomic_iff_isUnit_cycloAdjIndex (.inr two_ne_zero),
      cycloAdjIndex_eq_one_of_coprime (Nat.coprime_two_right.2 hodd) hn.ne' (by decide)]
    simp
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨x, rfl⟩ := (AlgHom.range_eq_top _).1 h y
  have hx : fromPoly ℤ {n | 0 < n} (cyclotomic 2 ℤ) * x = 1 :=
    restrict_int_injective ⟨3, by decide⟩ setOf_one_lt_odd_subset_pos
      (by rw [map_mul, map_one, restrict_fromPoly, hy])
  -- But `Φ₂` vanishes at its root `-1`.
  have h2 := congrArg (evalRoot (S := {n | 0 < n}) (n := 2) Nat.two_pos (-1 : ℤ) (by simp)) hx
  simp [evalRoot_fromPoly] at h2

end TauCeti.Examples
