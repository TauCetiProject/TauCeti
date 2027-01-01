/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Redei.ConicField.Basic

/-!
# Conjugates of two points of conics at a prime

Let `L = ℚ(√a)` be a quadratic field, and let `(x, y, z)` and `(x', y', z')` be points of the conics
of `(a, b)` and `(a, c)`. The local comparison of Rédei values with Hilbert symbols at a prime `p`
starts in the same way for `p = 2` and for odd `p`: it takes a place `v` of `L` above `p`, the
conjugation `τ` of `L`, and the conjugates of `β = x + y √a` and `γ = x' + y' √a`, with their norms
`b z²` and `c z'²`. This file provides these data.

## Main results

* `TauCeti.exists_place_and_conj`: the place, the conjugation and the conjugates.
-/

public section

open IntermediateField IsDedekindDomain NumberField

namespace TauCeti

/-- **A place and the conjugates at a prime `p`.** Let `L = ℚ(√a)` be a quadratic field, and let
`(x, y, z)` and `(x', y', z')` be points of the conics of `(a, b)` and `(a, c)` such that
`β = x + y √a` and `γ = x' + y' √a` are units. Then there are a place `v` of `L` above `p` and a
nontrivial automorphism `τ` of `L`, which exchanges `β` with `β' = x - y √a` and `γ` with
`γ' = x' - y' √a`, and `β β' = b z²` and `γ γ' = c z'²`. -/
theorem exists_place_and_conj {L : Type*} [Field L] [NumberField L] (p : ℕ) [hp : Fact p.Prime]
    {a b c x y z x' y' z' : ℚ} {α : L} (hL : Module.finrank ℚ L = 2) (ha : ¬IsSquare a)
    (hα : α ^ 2 = algebraMap ℚ L a) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (hpt' : x' ^ 2 - a * y' ^ 2 - c * z' ^ 2 = 0) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) :
    ∃ (v : HeightOneSpectrum (𝓞 L)) (τ : L ≃ₐ[ℚ] L) (β' γ' : Lˣ),
      v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ τ ≠ 1 ∧
      (β' : L) = algebraMap ℚ L x + algebraMap ℚ L y * -α ∧
      (γ' : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * -α ∧
      (τ β' = β ∧ τ β = β') ∧ (τ γ' = γ ∧ τ γ = γ') ∧
      (β * β' : L) = algebraMap ℚ L (b * z ^ 2) ∧ (γ * γ' : L) = algebraMap ℚ L (c * z' ^ 2) := by
  have htop := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare
    hL hα ha
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := L) p hp.out
  obtain ⟨τ, hτα⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα
  have hτ : τ ≠ 1 := by
    rintro rfl
    rw [AlgEquiv.one_apply] at hτα
    have hα0 : α = 0 := self_eq_neg.mp hτα
    exact ha ⟨0, by simpa [hα0] using hα.symm⟩
  obtain ⟨β', hβ', hβτ, hβτ', hβN⟩ := exists_conj_mul_eq_of_sq_eq hpt hα hτα hβ
  obtain ⟨γ', hγ', hγτ, hγτ', hγN⟩ := exists_conj_mul_eq_of_sq_eq hpt' hα hτα hγ
  exact ⟨⟨P, hP, hP0⟩, τ, β', γ', hPp, hτ, hβ', hγ', ⟨hβτ, hβτ'⟩, ⟨hγτ, hγτ'⟩, hβN, hγN⟩

end TauCeti
