/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import Mathlib.GroupTheory.OrderOfElement

/-!
# Weight balance at conjugate marked places

The reduction of a signed Frobenius step has odd order at an exceptional prime. Its orbit
through a class-one label therefore avoids the class of `-1`, where the large cutoff weights
live. Raising the step to that odd order gives a translation between the two conjugate fibers
that also preserves the reduced class. Both fibers have the small cutoff weight plus the same
lift shift. This balance cancels the determinant factors in the translated theta kernels.

The balance corresponds to `New.Data.IsMarked.sum_placesInducing_eq_sum_placesInducingConj`
in `New/UpperBound/Divisibility/MarkedPrimes.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "Φ" => (ZMod (P.q₁ (22 * D.e)))ˣ
local notation "red" => ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e))

/-- The orbit of a class-one label under a step of odd reduced order has no `b`-place. -/
theorem pow_mul_notMem_bPlaces {g τ : Φ} (hg : Odd (orderOf (red g))) (hτ : red τ = 1)
    (i : ℕ) : g ^ i * τ ∉ D.bPlaces := by
  intro h
  have hpow : (red g) ^ i = -1 := by
    simpa only [map_mul, map_pow, hτ, mul_one] using D.bPlaces_class _ h
  have : Fact (2 < P.q₀) := ⟨by
    have := Nat.le_of_dvd P.q₀_pos P.dvd_q₀
    omega⟩
  have hneg : (-1 : ZMod P.q₀) ≠ 1 := ZMod.neg_one_ne_one
  have h : (1 : ZMod P.q₀) = -1 := by
    simpa only [Units.val_neg, Units.val_one, hg.neg_one_pow, pow_right_comm _ i,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, one_pow] using
        congrArg (fun u : (ZMod P.q₀)ˣ ↦ (u : ZMod P.q₀) ^ orderOf (red g)) hpow
  exact hneg h.symm

/-- If every marked prime is induced by a class-one label, neither its direct nor its
conjugate fiber meets the `b`-places. The orbit hypothesis is only needed for a label in
one of those two fibers, not for labels inducing unrelated primes. -/
theorem notMem_bPlaces_of_mem_marked_fibers {α : Type*} (w : Φ → α) (bar : α → α)
    (mark : Set α) {g σ : Φ} (hg : Odd (orderOf (red g)))
    (hmark : ∀ l ∈ mark, ∃ τ, red τ = 1 ∧ w τ = l)
    (horbit : ∀ τ, red τ = 1 → w τ ∈ mark → w σ = w τ ∨ bar (w σ) = w τ →
      ∃ i : ℕ, σ = g ^ i * τ)
    (hσ : w σ ∈ mark ∨ bar (w σ) ∈ mark) : σ ∉ D.bPlaces := by
  obtain ⟨l, hl, hpair⟩ : ∃ l ∈ mark, w σ = l ∨ bar (w σ) = l := by
    rcases hσ with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨τ, hτ, rfl⟩ := hmark l hl
  obtain ⟨i, rfl⟩ := horbit τ hτ hl hpair
  exact D.pow_mul_notMem_bPlaces hg hτ i

/-- Reindex the sum over labels inducing a conjugate of a marked prime by an odd power
of the signed Frobenius step. The power is its order after level reduction. Here `horbit`
identifies the paired fibers through class-one labels with signed Frobenius orbits, and `hstep`
is conjugation of the induced prime by the chosen odd step. The formula allows any common
lift shift and any summand depending on the weight and the marked prime. -/
theorem sum_marked_weight_eq_sum_conj {α A : Type*} [AddCommMonoid A] (w : Φ → α)
    (bar : α → α) (mark : Set α) [DecidablePred (· ∈ mark)] {g : Φ}
    (hg : Odd (orderOf (red g)))
    (hmark : ∀ l ∈ mark, ∃ τ, red τ = 1 ∧ w τ = l)
    (horbit : ∀ σ τ, red τ = 1 → w τ ∈ mark → w σ = w τ ∨ bar (w σ) = w τ →
      ∃ i : ℕ, σ = g ^ i * τ)
    (hstep : ∀ σ, w (g ^ orderOf (red g) * σ) = bar (w σ))
    (shift : ℕ) (F : ℕ → α → A) :
    (∑ σ ∈ Finset.univ.filter (fun σ ↦ w σ ∈ mark),
      F ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁) + shift) (w σ)) =
    ∑ σ ∈ Finset.univ.filter (fun σ ↦ bar (w σ) ∈ mark),
      F ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁) + shift) (bar (w σ)) := by
  let t := g ^ orderOf (red g)
  have ht (σ : Φ) : w (t * σ) = bar (w σ) := hstep σ
  have hsmall {σ : Φ} (h : w σ ∈ mark ∨ bar (w σ) ∈ mark) : σ ∉ D.bPlaces :=
    D.notMem_bPlaces_of_mem_marked_fibers w bar mark hg hmark (horbit σ) h
  symm
  refine Finset.sum_nbij' (t * ·) (t⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simpa [ht] using hσ
  · intro σ hσ
    simpa [← ht] using hσ
  · intro σ _
    simp
  · intro σ _
    simp
  · intro σ hσ
    have hσ' : bar (w σ) ∈ mark := (Finset.mem_filter.mp hσ).2
    have h₁ := hsmall (Or.inr hσ')
    have h₂ := hsmall (Or.inl ((ht σ).symm ▸ hσ'))
    simp [h₁, h₂, ht]

end TauCeti.OneSidedBound.AdmissibleData
