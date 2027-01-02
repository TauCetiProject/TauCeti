/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Embedding
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.Data.ZMod.Two
import TauCeti.NumberTheory.NumberField.Cyclotomic.InfinitePlace.PrimitiveRoot

/-!
# Cyclotomic power sums of CM types

On a complex coordinate indexed by an embedding `τ`, a primitive root `ζ` acts by
`τ ζ = ξ ^ a`. The sum of the `i`-th powers of these exponents over a CM type is the
coefficient in the Hodge character formula of Feng, Galatius and Venkatesh,
*The Galois action on symplectic K-theory*, Proposition 5.2 and §5.1.

We compute the effect of transporting a type and of changing the choice at one infinite
place. For odd level and odd exponent, the latter changes the sum by a unit. Thus the sums
span the whole coefficient ring, independently of any splitting in K-theory.
-/

public noncomputable section

open NumberField

namespace TauCeti.CMType

variable {q : ℕ} [NeZero q] {K : Type*} [Field K] {ζ : K} {ξ : ℂ}
  (Φ : CMType K) (hζ : IsPrimitiveRoot ζ q) (hξ : IsPrimitiveRoot ξ q)

/-- In a cyclotomic field the exponent labels of a CM type contain exactly one of
each pair of opposite units. -/
@[simp high] -- Apply before Set.mem_image expands membership into an existential.
theorem neg_mem_image_embeddingExponent_iff [CharZero K] [IsCyclotomicExtension {q} ℚ K]
    (a : (ZMod q)ˣ) :
    -a ∈ hζ.embeddingExponent hξ '' (Φ : Set (K →+* ℂ)) ↔
      a ∉ hζ.embeddingExponent hξ '' (Φ : Set (K →+* ℂ)) := by
  have hb := hζ.embeddingExponent_bijective hξ
  obtain ⟨τ, rfl⟩ := hb.surjective a
  rw [← IsPrimitiveRoot.embeddingExponent_star]
  simp [-IsPrimitiveRoot.embeddingExponent_star, Set.mem_image, hb.injective.eq_iff]

variable [Fintype (InfinitePlace K)]

/-- Sum of the `i`-th powers of the cyclotomic exponents selected by `Φ`, with source
root `ζ` and reference complex root `ξ`. -/
def cyclotomicPowerSum (i : ℕ) : ZMod q :=
  ∑ w, (hζ.embeddingExponent hξ (Φ.embedding w) : ZMod q) ^ i

/-- The sum indexed directly by the embeddings in the CM type. -/
theorem cyclotomicPowerSum_eq_finsum (i : ℕ) :
    Φ.cyclotomicPowerSum hζ hξ i =
      ∑ᶠ τ ∈ (Φ : Set (K →+* ℂ)), (hζ.embeddingExponent hξ τ : ZMod q) ^ i := by
  rw [cyclotomicPowerSum, Φ.finsum_mem_eq_sum_embedding]

/-- The zeroth power sum counts the complex coordinates of the type. -/
@[simp]
theorem cyclotomicPowerSum_zero : Φ.cyclotomicPowerSum hζ hξ 0 = Nat.card Φ := by
  simp [cyclotomicPowerSum, ← Φ.card_infinitePlace, Nat.card_eq_fintype_card]

private theorem cyclotomicPowerSum_eq_mul_of_image {Ψ : CMType K}
    {f : (K →+* ℂ) → (K →+* ℂ)} (hΨ : (Ψ : Set (K →+* ℂ)) = f '' (Φ : Set (K →+* ℂ))) {a : ZMod q}
    (ha : ∀ τ, (hζ.embeddingExponent hξ (f τ) : ZMod q) = a * hζ.embeddingExponent hξ τ)
    (i : ℕ) :
    Ψ.cyclotomicPowerSum hζ hξ i = a ^ i * Φ.cyclotomicPowerSum hζ hξ i := by
  rw [cyclotomicPowerSum, cyclotomicPowerSum, Φ.sum_embedding_eq_of_coe_eq_image hΨ
    fun τ ↦ (hζ.embeddingExponent hξ τ : ZMod q) ^ i]
  simp only [ha, mul_pow, Finset.mul_sum]

/-- Conjugating the whole type multiplies the coefficient by the parity sign. -/
@[simp]
theorem cyclotomicPowerSum_star (i : ℕ) :
    (star Φ).cyclotomicPowerSum hζ hξ i = (-1) ^ i * Φ.cyclotomicPowerSum hζ hξ i :=
  Φ.cyclotomicPowerSum_eq_mul_of_image hζ hξ Φ.coe_star_eq_image
    (by simp) i

/-- In a cyclotomic field the coefficient is the power sum over the subset of units
corresponding to the type, with each exponent counted once. -/
theorem cyclotomicPowerSum_eq_finsum_image [CharZero K] [IsCyclotomicExtension {q} ℚ K]
    (i : ℕ) :
    Φ.cyclotomicPowerSum hζ hξ i =
      ∑ᶠ a ∈ hζ.embeddingExponent hξ '' (Φ : Set (K →+* ℂ)), (a : ZMod q) ^ i := by
  rw [finsum_mem_image (hζ.embeddingExponent_bijective hξ).injective.injOn,
    cyclotomicPowerSum_eq_finsum]

/-- Transport of CM types gives the `i`-th power of the cyclotomic character. -/
@[simp]
theorem cyclotomicPowerSum_smul [StarCompCommute K] (σ : RingAut ℂ) (i : ℕ) :
    (σ • Φ).cyclotomicPowerSum hζ hξ i =
      (modularCyclotomicCharacter ℂ hξ.card_rootsOfUnity σ : ZMod q) ^ i *
        Φ.cyclotomicPowerSum hζ hξ i := by
  exact Φ.cyclotomicPowerSum_eq_mul_of_image hζ hξ (coe_smul σ Φ) (by simp) i

/-- Switching the choice at one place replaces exactly one power by its signed power. -/
theorem cyclotomicPowerSum_sub_flipPair {τ : K →+* ℂ} (hτ : τ ∈ Φ) (i : ℕ) :
    Φ.cyclotomicPowerSum hζ hξ i - (Φ.flipPair τ).cyclotomicPowerSum hζ hξ i =
      (hζ.embeddingExponent hξ τ : ZMod q) ^ i - (-(hζ.embeddingExponent hξ τ : ZMod q)) ^ i := by
  have h := Φ.sum_embedding_add_apply_star hτ fun φ ↦ (hζ.embeddingExponent hξ φ : ZMod q) ^ i
  rw [IsPrimitiveRoot.embeddingExponent_star, Units.val_neg] at h
  rw [cyclotomicPowerSum, cyclotomicPowerSum, sub_eq_sub_iff_add_eq_add, h, add_comm]

/-- In even degree the power sum is independent of the CM type. -/
theorem cyclotomicPowerSum_eq_of_even (Ψ : CMType K) {i : ℕ} (hi : Even i) :
    Φ.cyclotomicPowerSum hζ hξ i = Ψ.cyclotomicPowerSum hζ hξ i := by
  exact Φ.sum_embedding_eq_of_forall_star Ψ
    (F := fun φ ↦ (hζ.embeddingExponent hξ φ : ZMod q) ^ i) fun φ ↦ by
      rw [IsPrimitiveRoot.embeddingExponent_star, Units.val_neg, hi.neg_pow]

/-- At odd level, changing one choice changes every odd power sum by a unit. -/
theorem isUnit_cyclotomicPowerSum_sub_flipPair (τ : K →+* ℂ) (hq : Odd q) {i : ℕ} (hi : Odd i) :
    IsUnit (Φ.cyclotomicPowerSum hζ hξ i - (Φ.flipPair τ).cyclotomicPowerSum hζ hξ i) := by
  -- Exchanging the two types changes the sign, and one of them contains `τ`.
  wlog hτ : τ ∈ Φ generalizing Φ
  · simpa using (this (Φ.flipPair τ) (mem_flipPair_self.2 hτ)).neg
  rw [Φ.cyclotomicPowerSum_sub_flipPair hζ hξ hτ, hi.neg_pow, sub_neg_eq_add, ← two_mul]
  exact (ZMod.isUnit_two_iff.mpr hq).mul ((Units.isUnit _).pow _)

/-- For odd level and odd degree the CM type coefficients span the entire coefficient
ring. One conjugate pair suffices, even if the level is composite. -/
theorem _root_.IsPrimitiveRoot.span_range_cyclotomicPowerSum [Nonempty (InfinitePlace K)]
    (hq : Odd q) {i : ℕ} (hi : Odd i) :
    Ideal.span (Set.range fun Φ : CMType K ↦ Φ.cyclotomicPowerSum hζ hξ i) = ⊤ := by
  by_cases h : q = 1
  · subst q
    exact Subsingleton.elim _ _
  have ht := hζ.isTotallyComplex (by obtain ⟨k, hk⟩ := hq; omega)
  obtain ⟨Φ⟩ := nonempty_iff_isTotallyComplex.mpr ht
  obtain ⟨w⟩ := ‹Nonempty (InfinitePlace K)›
  refine Ideal.eq_top_of_isUnit_mem _ ?_
    (Φ.isUnit_cyclotomicPowerSum_sub_flipPair hζ hξ (Φ.embedding w) hq hi)
  exact sub_mem (Ideal.subset_span (Set.mem_range_self Φ))
    (Ideal.subset_span (Set.mem_range_self (Φ.flipPair (Φ.embedding w))))

end TauCeti.CMType
