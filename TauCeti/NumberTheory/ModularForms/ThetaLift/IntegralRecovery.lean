/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Recovering local integrality from dual periods

An integral dual pairing with a left inverse up to a nonzero integer (the hook
number in the Weyl module application) detects locally integral coordinates.
A common denominator for the periods yields one scalar that normalizes the
evaluations at the selected form–embedding–point combinations across all
twists, provided the embedding prime is coprime to the twist modulus. This
includes eligible primes dividing the hook number.

This is the local recovery and normalization argument of
`New.Data.exists_lowerChain_integral_and_weylNormSq_le` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/SpanningForms.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/

public section

open TauCeti

namespace Matrix

/-- Suppose that the pairings of the twisted lift values with the coordinate probes of the
integral dual module are a common scalar `β` times the corresponding periods on the tested
form–embedding–point combinations away from the twist modulus. If `N` clears these periods
when `β ≠ 0`, then one nonzero scalar `s` clears the lift values on those same combinations.
The integer `hook` need not be invertible at the tested embeddings. The formula for `s * β`
also permits bounding the conjugates at the trivial twist. -/
theorem exists_smul_mem_integers_of_dualPeriod {T F m n : Type*} {X : T → Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℤ) {B : Matrix n m ℤ}
    {hook : ℤ} (hBA : B * A = hook • 1) (hhook : hook ≠ 0)
    (modulusNorm : T → ℕ) (tested : (t : T) → F → PrimePadicIso → X t → Prop)
    (forms : Set F) (value : (t : T) → F → X t → n → ℂ)
    (period : (t : T) → F → X t → m → ℂ) (β : ℂ) (N : ℂˣ)
    (hperiod : ∀ t f, f ∈ forms → ∀ ι (x : X t), ι.prime.Coprime (modulusNorm t) → tested t f ι x →
      A.map (Int.castRingHom ℂ) *ᵥ value t f x = β • period t f x)
    (hint : β ≠ 0 → ∀ t f, f ∈ forms → ∀ ι (x : X t), ι.prime.Coprime (modulusNorm t) →
      tested t f ι x → ∀ j, (N : ℂ) * period t f x j ∈ ι.integers) :
    ∃ s : ℂˣ, (s : ℂ) * β = (if β = 0 then 0 else (hook : ℂ) * N) ∧
      ∀ t f, f ∈ forms → ∀ ι (x : X t), ι.prime.Coprime (modulusNorm t) → tested t f ι x →
        ∀ i, ((s : ℂ) • value t f x) i ∈ ι.integers := by
  classical
  have hh : (hook : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hhook
  have hBA' : B.map (Int.castRingHom ℂ) * A.map (Int.castRingHom ℂ) = (hook : ℂ) • 1 := by
    simpa only [Int.coe_castRingHom] using map_mul_eq_smul_one (Int.castRingHom ℂ) hBA
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, (s : ℂ) * β = if β = 0 then 0 else (hook : ℂ) * N := by
    by_cases hβ : β = 0
    · exact ⟨1, by simp [hβ]⟩
    refine ⟨Units.mk0 ((hook : ℂ) * N / β) (div_ne_zero (mul_ne_zero hh N.ne_zero) hβ), ?_⟩
    simp [hβ]
  refine ⟨s, hs, fun t f hf ι x hc ht ↦ ?_⟩
  let y : m → ℂ := if β = 0 then 0 else (N : ℂ) • period t f x
  have hxy : A.map (Int.castRingHom ℂ) *ᵥ ((s : ℂ) • value t f x) = (hook : ℂ) • y := by
    by_cases hβ : β = 0
    · simp only [mulVec_smul, hperiod t f hf ι x hc ht, y, ite_eq_left hβ, hβ, zero_smul, smul_zero]
    · simp only [mulVec_smul, hperiod t f hf ι x hc ht, smul_smul, hs, y, ite_eq_right hβ]
  have hy (j : m) : y j ∈ ι.integers := by
    by_cases hβ : β = 0
    · simp [y, hβ]
    · simpa [y, hβ] using hint hβ t f hf ι x hc ht j
  exact (B.map (Int.castRingHom ℂ)).forall_mem_of_mulVec_eq_smul hBA'
    (fun _ _ ↦ mul_left_cancel₀ hh) (fun _ _ ↦ Commute.all ..) (S := ι.integers.toSubsemiring)
    (fun i j ↦ intCast_mem ι.integers (B i j)) hxy hy

end Matrix
