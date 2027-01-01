/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
import TauCeti.NumberTheory.Padics.Cardinality

/-!
# The index of the decomposition group of a local datum

Let `K` be a field, `Ω` an algebraically closed normal extension of `K`, `A` a place of `Ω` and
`L` a local datum at `A` (`TauCeti.GaloisRep.PadicPlaceEmbedding ℓ A`): an embedding
`e : Ω →+* ℚ_ℓᵃˡᵍ` inducing `A`. Its map `j : D_A →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` has image the automorphisms
fixing `e(K)` pointwise. For a fixed `ι : ℂ ≃+* ℚ_ℓᵃˡᵍ`, the cosets of this image correspond to
the complex embeddings `ι⁻¹ ∘ g⁻¹ ∘ e|_K` of the local datum, so its index is their number and
is at most `[K : ℚ]` for a number field `K`; such an `ι` exists
(`TauCeti.Padic.nonempty_ringEquiv_complex`), so the bound does not depend on it. Local data at
places above distinct primes of `K` have disjoint sets of complex embeddings, since each such
embedding `σ` induces, through `ι ∘ σ`, the prime below its place; so their indices add up to at
most `[K : ℚ]`.

## Main results

* `TauCeti.GaloisRep.PadicPlaceEmbedding.mem_range_toGal_iff`: the image of `j` consists of the
  automorphisms fixing `e(K)` pointwise.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.complexEmbedding_eq_iff_mul_inv_mem`: `g` and `g'` give
  the same complex embedding exactly when `g * g'⁻¹` lies in the image of `j`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.padicPrime_complexEmbedding`: every complex embedding of
  a local datum at a place above `v` induces `v`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.quotientRangeToGalEquiv`: the cosets of the image of `j`
  correspond to the complex embeddings of the local datum
  (`TauCeti.GaloisRep.PadicPlaceEmbedding.coe_quotientRangeToGalEquiv_mk`).
* `TauCeti.GaloisRep.PadicPlaceEmbedding.index_range_toGal`: the index of the image of `j` is the
  number of these complex embeddings.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.index_range_toGal_le_finrank`: it is at most `[K : ℚ]`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.sum_index_range_toGal_le_finrank`: for local data at
  places above distinct primes, the indices add up to at most `[K : ℚ]`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/LocalLoss/Basic.lean`:
`New.Selmer.IsCompletionGroup.complexEmbeddingOf_eq_iff`, `IsCompletionGroup.cosetEquivEmbeddings`,
`IsCompletionGroup.index_eq_card_range`, `IsCompletionGroup.index_le_finrank`,
`New.Selmer.eq_of_complexEmbeddingOf_localChart_eq`, `New.Selmer.sum_complexEmbeddingOf_le` and
`New.Selmer.sum_localChart_index_le_finrank`. There the group is any open embedding with image the
fixer of `e(K)` and the places carry chosen charts; here it is the map `j` of main's local datum,
the places are any family of local data above distinct primes, and the prime of a complex
embedding is main's `RingHom.padicPrime`.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl TauCeti.PadicAlgCl

namespace TauCeti.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type*} [Field Ω] (K : Type*) [Field K] [Algebra K Ω]
  {A : ValuationSubring Ω}

/-- Two elements `g`, `g'` of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` give the same complex embedding
`ι⁻¹ ∘ g⁻¹ ∘ e|_K` exactly when `g * g'⁻¹` fixes `e(K)` pointwise. -/
theorem complexEmbedding_eq_iff (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ)
    {g g' : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ} :
    L.complexEmbedding K ι g = L.complexEmbedding K ι g' ↔
      ∀ x : K, (g * g'⁻¹) (L.e (algebraMap K Ω x)) = L.e (algebraMap K Ω x) := by
  simp [RingHom.ext_iff, g.symm_apply_eq, eq_comm, AlgEquiv.mul_apply, AlgEquiv.aut_inv]

/-- Let `K` be a number field, `A` a place of `Ω` above the prime `v` of `K`, and `L` a local datum
at `A`. Every complex embedding `σ = ι⁻¹ ∘ g⁻¹ ∘ e|_K` of `L` induces `v`: the prime of
`ι ∘ σ` is `v`. -/
theorem padicPrime_complexEmbedding [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (L : PadicPlaceEmbedding ℓ A) (hA : A.LiesOver v) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
    ((ι : ℂ →+* PadicAlgCl ℓ).comp (L.complexEmbedding K ι g)).padicPrime ℓ = v := by
  -- `g⁻¹` preserves norms, so `ι ∘ σ` and `e|_K` induce the same prime, which is `v`.
  have h : ((ι : ℂ →+* PadicAlgCl ℓ).comp (L.complexEmbedding K ι g)).padicPrime ℓ =
      (L.e.comp (algebraMap K Ω)).padicPrime ℓ :=
    HeightOneSpectrum.ext <| Ideal.ext fun x ↦ by simp
  rw [h]
  have hL := ValuationSubring.liesOver_comap_integerValuationSubring (K := K) ℓ L.e rfl
  rw [L.comap_eq] at hL
  exact ValuationSubring.LiesOver.unique _ hL hA

variable [Normal K Ω] [IsAlgClosed Ω]

/-- The image of `j : D_A →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` consists of the automorphisms fixing `e(K)`
pointwise. -/
theorem mem_range_toGal_iff (L : PadicPlaceEmbedding ℓ A)
    {g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ} :
    g ∈ (L.toGal K).range ↔ ∀ x : K, g (L.e (algebraMap K Ω x)) = L.e (algebraMap K Ω x) := by
  rw [← mem_fixingSubgroup_adjoin_range_iff K L.e]
  constructor
  · rintro ⟨h, rfl⟩
    rw [toGal_apply]
    exact (decompositionSubgroupEquiv K L.e _).property
  · intro hg
    obtain ⟨h, hh⟩ := (decompositionSubgroupEquiv K L.e).surjective ⟨g, hg⟩
    exact ⟨⟨h, by simpa only [L.comap_eq] using h.property⟩, by
      rw [toGal_apply]
      exact congrArg Subtype.val hh⟩

/-- Two elements `g`, `g'` of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` give the same complex embedding
`ι⁻¹ ∘ g⁻¹ ∘ e|_K` exactly when `g * g'⁻¹` lies in the image of `j`. -/
theorem complexEmbedding_eq_iff_mul_inv_mem (L : PadicPlaceEmbedding ℓ A)
    (ι : ℂ ≃+* PadicAlgCl ℓ) {g g' : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ} :
    L.complexEmbedding K ι g = L.complexEmbedding K ι g' ↔ g * g'⁻¹ ∈ (L.toGal K).range := by
  rw [complexEmbedding_eq_iff, mem_range_toGal_iff]

/-- The left cosets of the image of `j` correspond to the complex embeddings of the local datum:
the coset of `g` goes to `ι⁻¹ ∘ g ∘ e|_K`, the complex embedding at `g⁻¹`. -/
noncomputable def quotientRangeToGalEquiv (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ) :
    (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) ⧸ (L.toGal K).range ≃
      Set.range (L.complexEmbedding K ι) := by
  -- two elements are in one coset iff their inverses give the same complex embedding
  have h (g g' : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
      QuotientGroup.leftRel (L.toGal K).range g g' ↔
        Setoid.ker (L.complexEmbedding K ι) g⁻¹ g'⁻¹ := by
    rw [Setoid.ker_def, complexEmbedding_eq_iff_mul_inv_mem, QuotientGroup.leftRel_apply, inv_inv]
  exact (Quotient.congr (Equiv.inv _) h).trans (Setoid.quotientKerEquivRange _)

/-- The coset of `g` goes to the complex embedding at `g⁻¹`. -/
@[simp]
theorem coe_quotientRangeToGalEquiv_mk (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
    (L.quotientRangeToGalEquiv K ι (QuotientGroup.mk g) : K →+* ℂ) =
      L.complexEmbedding K ι g⁻¹ := by
  unfold quotientRangeToGalEquiv
  rfl

/-- The index of the image of `j` is the number of distinct complex embeddings
`ι⁻¹ ∘ g⁻¹ ∘ e|_K` of the local datum. -/
theorem index_range_toGal (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ) :
    (L.toGal K).range.index = Nat.card (Set.range (L.complexEmbedding K ι)) :=
  Nat.card_congr (L.quotientRangeToGalEquiv K ι)

/-- For a number field `K`, the index of the image of `j` is at most `[K : ℚ]`. -/
theorem index_range_toGal_le_finrank [NumberField K] (L : PadicPlaceEmbedding ℓ A) :
    (L.toGal K).range.index ≤ Module.finrank ℚ K := by
  obtain ⟨ι⟩ := TauCeti.Padic.nonempty_ringEquiv_complex ℓ (PadicAlgCl ℓ)
  rw [L.index_range_toGal K ι.symm, ← Embeddings.card K ℂ, ← Nat.card_eq_fintype_card]
  exact Finite.card_subtype_le _

/-- Let `K` be a number field and `L i` local data at places `A i` of `Ω` above distinct primes
`v i` of `K`. Then the indices of the images of their maps `j` add up to at most `[K : ℚ]`: the
complex embeddings of distinct local data induce distinct primes, so they are distinct. -/
theorem sum_index_range_toGal_le_finrank [NumberField K] {P : Type*} [Fintype P]
    {A : P → ValuationSubring Ω} (L : ∀ i, PadicPlaceEmbedding ℓ (A i))
    {v : P → HeightOneSpectrum (𝓞 K)} (hv : Function.Injective v)
    (hA : ∀ i, (A i).LiesOver (v i)) :
    ∑ i, ((L i).toGal K).range.index ≤ Module.finrank ℚ K := by
  classical
  obtain ⟨ι'⟩ := TauCeti.Padic.nonempty_ringEquiv_complex ℓ (PadicAlgCl ℓ)
  set ι := ι'.symm
  let R (i : P) : Finset (K →+* ℂ) :=
    Finset.univ.filter (· ∈ Set.range ((L i).complexEmbedding K ι))
  have hR (i : P) : ((L i).toGal K).range.index = (R i).card := by
    rw [index_range_toGal K (L i) ι, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset P) R := by
    intro i _ j _ hij
    refine Finset.disjoint_filter.2 fun σ _ ⟨g, hg⟩ ⟨g', hg'⟩ ↦ hij (hv ?_)
    rw [← padicPrime_complexEmbedding K (L i) (hA i) ι g,
      ← padicPrime_complexEmbedding K (L j) (hA j) ι g', hg, hg']
  simp_rw [hR]
  rw [← Finset.card_biUnion hdisj, ← Embeddings.card K ℂ]
  exact Finset.card_le_univ _

end TauCeti.GaloisRep.PadicPlaceEmbedding
