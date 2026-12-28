/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Data.Finsupp.BigOperators

/-!
# Global weights and the product formula

Global weights form an additive subgroup of the finitely supported rational functions
on places. Over the rationals, the opposite half-integral slopes at a finite place and
at infinity give examples, including the weight of the Hamilton quaternions.
-/

public section

open NumberField IsDedekindDomain
open scoped NumberField
namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K]
/-- Global weights are the finitely supported rational slopes of total degree zero
that are half-integral at real places and integral at complex places. -/
def globalWeight : AddSubgroup (Place K →₀ ℚ) where
  carrier := {x | x.sum (fun _ q ↦ q) = 0 ∧
    ∀ w : InfinitePlace K, ∃ n : ℤ, x (.inr w) = n / 2 ∧ (w.IsComplex → Even n)}
  zero_mem' := ⟨by simp, fun _ ↦ ⟨0, by simp, fun _ ↦ Even.zero⟩⟩
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx, hy, zero_add]
    · obtain ⟨n, hn, en⟩ := h w
      obtain ⟨m, hm, em⟩ := k w
      exact ⟨n + m, by rw [add_apply, hn, hm, Int.cast_add, add_div],
        fun hw ↦ (en hw).add (em hw)⟩
  neg_mem' := by
    rintro x ⟨hx, h⟩
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [Finsupp.sum_neg_index (fun _ ↦ rfl)]
      simpa only [Finsupp.sum, Finset.sum_neg_distrib, neg_eq_zero] using hx
    · obtain ⟨n, hn, en⟩ := h w
      exact ⟨-n, by rw [neg_apply, hn, Int.cast_neg, neg_div], fun hw ↦ (en hw).neg⟩

/-- Membership expresses the product formula and the archimedean slope restrictions. -/
theorem mem_globalWeight (x : Place K →₀ ℚ) :
    x ∈ globalWeight K ↔ x.sum (fun _ q ↦ q) = 0 ∧
      ∀ w : InfinitePlace K, ∃ n : ℤ, x (.inr w) = n / 2 ∧ (w.IsComplex → Even n) :=
  Iff.rfl

/-- Over the rationals, opposite half-integral slopes at any finite place and at
infinity satisfy the product formula. -/
theorem single_add_single_mem_globalWeight (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    Finsupp.single (Sum.inl v) ((n : ℚ) / 2) +
      Finsupp.single (Sum.inr Rat.infinitePlace) (-(n : ℚ) / 2) ∈ globalWeight ℚ := by
  refine (mem_globalWeight ℚ _).mpr ⟨?_, fun w ↦ ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, neg_div, add_neg_cancel]
  · rw [Subsingleton.elim w Rat.infinitePlace]
    refine ⟨-n, ?_, fun hc ↦ (InfinitePlace.not_isComplex_iff_isReal.mpr
      Rat.isReal_infinitePlace hc).elim⟩
    simp

/-- The Hamilton weight has slopes one half at two and minus one half at infinity. -/
theorem exists_hamiltonWeight : ∃ v : HeightOneSpectrum (𝓞 ℚ),
    v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} ∧
      Finsupp.single (Sum.inl v) (1 / 2) + Finsupp.single (Sum.inr Rat.infinitePlace) (-1 / 2) ∈
        globalWeight ℚ := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p, ?_, ?_⟩
  · simpa [p] using Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := 𝓞 ℚ) p
  · simpa only [Int.cast_one] using single_add_single_mem_globalWeight
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p) 1

end TauCeti.GlobalNumberFields
