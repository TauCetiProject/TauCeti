/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Embedding
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.Algebra.Ring.Aut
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
theorem neg_mem_image_embeddingExponent_iff [CharZero K] [IsCyclotomicExtension {q} ℚ K]
    (a : (ZMod q)ˣ) :
    -a ∈ hζ.embeddingExponent hξ '' (Φ : Set (K →+* ℂ)) ↔
      a ∉ hζ.embeddingExponent hξ '' (Φ : Set (K →+* ℂ)) := by
  have hb := hζ.bijective_embeddingExponent hξ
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
    {f : (K →+* ℂ) → (K →+* ℂ)} (hf : Function.Injective f)
    (hΨ : (Ψ : Set (K →+* ℂ)) = f '' (Φ : Set (K →+* ℂ))) {a : ZMod q}
    (ha : ∀ τ, (hζ.embeddingExponent hξ (f τ) : ZMod q) = a * hζ.embeddingExponent hξ τ)
    (i : ℕ) :
    Ψ.cyclotomicPowerSum hζ hξ i = a ^ i * Φ.cyclotomicPowerSum hζ hξ i := by
  have hfin : (Φ : Set (K →+* ℂ)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ Φ.equivInfinitePlace.symm)
  rw [cyclotomicPowerSum_eq_finsum, hΨ, finsum_mem_image hf.injOn,
    cyclotomicPowerSum_eq_finsum, mul_finsum_mem' _ _ hfin]
  simp only [ha, mul_pow]

/-- Conjugating the whole type multiplies the coefficient by the parity sign. -/
@[simp]
theorem cyclotomicPowerSum_star (i : ℕ) :
    (star Φ).cyclotomicPowerSum hζ hξ i = (-1) ^ i * Φ.cyclotomicPowerSum hζ hξ i :=
  Φ.cyclotomicPowerSum_eq_mul_of_image hζ hξ star_injective Φ.coe_star_eq_image
    (by simp) i

/-- In a cyclotomic field the coefficient is the power sum over the subset of units
corresponding to the type, with each exponent counted once. -/
theorem cyclotomicPowerSum_eq_finsum_image [CharZero K] [IsCyclotomicExtension {q} ℚ K]
    (i : ℕ) :
    Φ.cyclotomicPowerSum hζ hξ i =
      ∑ᶠ a ∈ hζ.embeddingExponent hξ '' (Φ : Set (K →+* ℂ)), (a : ZMod q) ^ i := by
  rw [finsum_mem_image (hζ.bijective_embeddingExponent hξ).injective.injOn,
    cyclotomicPowerSum_eq_finsum]

/-- Transport of CM types gives the `i`-th power of the cyclotomic character. -/
@[simp]
theorem cyclotomicPowerSum_smul [StarCompCommute K] (σ : RingAut ℂ) (i : ℕ) :
    (σ • Φ).cyclotomicPowerSum hζ hξ i =
      (modularCyclotomicCharacter ℂ hξ.card_rootsOfUnity σ : ZMod q) ^ i *
        Φ.cyclotomicPowerSum hζ hξ i := by
  have hinj : Function.Injective (fun τ : K →+* ℂ ↦ (σ : ℂ →+* ℂ).comp τ) := by
    simpa only [Function.Injective, RingAut.toPermRingHom_apply, RingEquiv.toRingHom_eq_coe]
      using (RingAut.toPermRingHom K ℂ σ).injective
  exact Φ.cyclotomicPowerSum_eq_mul_of_image hζ hξ hinj (coe_smul σ Φ) (by simp) i

/-- Switching the choice at one place replaces exactly one power by its signed power.
The set parameter in `equivSet` records which representatives of `Φ` to retain. -/
theorem cyclotomicPowerSum_sub_compl_singleton (τ : Φ) (i : ℕ) :
    Φ.cyclotomicPowerSum hζ hξ i -
        (Φ.equivSet.symm {τ}ᶜ).cyclotomicPowerSum hζ hξ i =
      (hζ.embeddingExponent hξ τ.val : ZMod q) ^ i -
        (-(hζ.embeddingExponent hξ τ.val : ZMod q)) ^ i := by
  classical
  let Ψ := Φ.equivSet.symm {τ}ᶜ
  have hstar : Ψ.embedding (InfinitePlace.mk τ.val) = star τ.val := by
    refine Ψ.embedding_eq_iff.mpr ⟨?_, ?_⟩
    · simp [Ψ]
    · rw [← ComplexEmbedding.conjugate, InfinitePlace.mk_conjugate_eq]
  have hsame (w : InfinitePlace K) (hw : w ≠ InfinitePlace.mk τ.val) :
      Ψ.embedding w = Φ.embedding w := by
    refine Ψ.embedding_eq_iff.mpr ⟨?_, Φ.mk_embedding w⟩
    let υ : Φ := ⟨Φ.embedding w, Φ.embedding_mem w⟩
    exact (mem_equivSet_symm (x := υ)).mpr fun he ↦ hw <|
      (Φ.mk_embedding w).symm.trans (congrArg (fun φ : Φ ↦ InfinitePlace.mk φ.val) he)
  rw [cyclotomicPowerSum, cyclotomicPowerSum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single (InfinitePlace.mk τ.val)]
  · rw [hstar, Φ.embedding_mk τ.property, IsPrimitiveRoot.embeddingExponent_star, Units.val_neg]
  · intro w hw
    rw [hsame w hw, sub_self]

/-- In even degree the power sum is independent of the CM type. -/
theorem cyclotomicPowerSum_eq_of_even (Ψ : CMType K) {i : ℕ} (hi : Even i) :
    Φ.cyclotomicPowerSum hζ hξ i = Ψ.cyclotomicPowerSum hζ hξ i := by
  rw [cyclotomicPowerSum, cyclotomicPowerSum]
  apply Finset.sum_congr rfl
  intro w _
  rcases InfinitePlace.mk_eq_iff.mp ((Φ.mk_embedding w).trans (Ψ.mk_embedding w).symm) with h | h
  · rw [h]
  · rw [← h, ComplexEmbedding.conjugate, IsPrimitiveRoot.embeddingExponent_star, Units.val_neg,
      hi.neg_pow]

/-- At odd level, changing one choice changes every odd power sum by a unit. -/
theorem isUnit_cyclotomicPowerSum_sub_compl_singleton (τ : Φ)
    (hq : Odd q) {i : ℕ} (hi : Odd i) :
    IsUnit (Φ.cyclotomicPowerSum hζ hξ i -
      (Φ.equivSet.symm {τ}ᶜ).cyclotomicPowerSum hζ hξ i) := by
  rw [cyclotomicPowerSum_sub_compl_singleton, hi.neg_pow, sub_neg_eq_add, ← two_mul]
  exact (ZMod.isUnit_two_iff.mpr hq).mul ((Units.isUnit _).pow _)

/-- For odd level and odd degree the CM type coefficients span the entire coefficient
ring. One conjugate pair suffices, even if the level is composite. -/
theorem span_range_cyclotomicPowerSum [Nonempty (InfinitePlace K)]
    (hq : Odd q) {i : ℕ} (hi : Odd i) :
    Ideal.span (Set.range fun Φ : CMType K ↦ Φ.cyclotomicPowerSum hζ hξ i) = ⊤ := by
  by_cases h : q = 1
  · subst q
    exact Subsingleton.elim _ _
  have ht := hζ.isTotallyComplex (by obtain ⟨k, hk⟩ := hq; omega)
  obtain ⟨Φ⟩ := nonempty_iff_isTotallyComplex.mpr ht
  obtain ⟨w⟩ := ‹Nonempty (InfinitePlace K)›
  let τ := Φ.equivInfinitePlace.symm w
  refine Ideal.eq_top_of_isUnit_mem _ ?_
    (Φ.isUnit_cyclotomicPowerSum_sub_compl_singleton hζ hξ τ hq hi)
  exact sub_mem (Ideal.subset_span (Set.mem_range_self Φ))
    (Ideal.subset_span (Set.mem_range_self (Φ.equivSet.symm {τ}ᶜ)))

end TauCeti.CMType
