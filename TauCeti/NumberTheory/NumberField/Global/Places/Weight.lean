/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Data.Finsupp.Weight

/-!
# Global weights and the product formula

Global weights form an additive subgroup of the finitely supported rational functions
on places. Over the rationals, the opposite half-integral slopes at a finite place and
at infinity give examples, including the weight of the Hamilton quaternions.

## References

* R. E. Kottwitz, *B(G) for all local and global fields* (2014), §§10.5–10.6, p. 47.
-/

public section

open NumberField IsDedekindDomain
open scoped NumberField
namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K]
/-- Global weights are the finitely supported rational slopes of total degree zero
that are half-integral at real places and integral at complex places. -/
def globalWeight : AddSubgroup (Place K →₀ ℚ) where
  carrier := {x | x.degree = 0 ∧
    ∀ w : InfinitePlace K, ∃ n : ℤ, x (.inr w) = n / 2 ∧ (w.IsComplex → Even n)}
  zero_mem' := ⟨by simp, fun _ ↦ ⟨0, by simp, fun _ ↦ Even.zero⟩⟩
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [map_add, hx, hy, zero_add]
    · obtain ⟨n, hn, en⟩ := h w
      obtain ⟨m, hm, em⟩ := k w
      exact ⟨n + m, by rw [add_apply, hn, hm, Int.cast_add, add_div],
        fun hw ↦ (en hw).add (em hw)⟩
  neg_mem' := by
    rintro x ⟨hx, h⟩
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [map_neg, hx, neg_zero]
    · obtain ⟨n, hn, en⟩ := h w
      exact ⟨-n, by rw [neg_apply, hn, Int.cast_neg, neg_div], fun hw ↦ (en hw).neg⟩

/-- Membership expresses the product formula and the archimedean slope restrictions. -/
theorem mem_globalWeight (x : Place K →₀ ℚ) :
    x ∈ globalWeight K ↔ x.degree = 0 ∧
      ∀ w : InfinitePlace K, ∃ n : ℤ, x (.inr w) = n / 2 ∧ (w.IsComplex → Even n) :=
  Iff.rfl

end TauCeti.GlobalNumberFields

open TauCeti.GlobalNumberFields

/-- Opposite half-integral slopes at a finite and a real place give a global weight. -/
theorem IsDedekindDomain.HeightOneSpectrum.single_add_single_mem_globalWeight
    {K : Type*} [Field K] (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K)
    (hw : w.IsReal) (n : ℤ) :
    Finsupp.single (Sum.inl v) ((n : ℚ) / 2) +
      Finsupp.single (Sum.inr w) (-(n : ℚ) / 2) ∈ globalWeight K := by
  refine (mem_globalWeight K _).mpr ⟨?_, fun u ↦ ?_⟩
  · rw [map_add, Finsupp.degree_single, Finsupp.degree_single, neg_div, add_neg_cancel]
  · by_cases h : u = w
    · subst u
      refine ⟨-n, ?_, fun hc ↦ (InfinitePlace.not_isComplex_iff_isReal.mpr hw hc).elim⟩
      simp
    · exact ⟨0, by simp [h], fun _ ↦ Even.zero⟩

namespace TauCeti.GlobalNumberFields

/-- The Hamilton weight has slopes one half at two and minus one half at infinity. -/
theorem exists_hamiltonWeight : ∃ v : HeightOneSpectrum (𝓞 ℚ),
    v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} ∧
      Finsupp.single (Sum.inl v) (1 / 2) + Finsupp.single (Sum.inr Rat.infinitePlace) (-1 / 2) ∈
        globalWeight ℚ := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p, ?_, ?_⟩
  · simpa [p] using Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := 𝓞 ℚ) p
  · simpa only [Int.cast_one] using
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).single_add_single_mem_globalWeight
        Rat.infinitePlace Rat.isReal_infinitePlace 1

end TauCeti.GlobalNumberFields
