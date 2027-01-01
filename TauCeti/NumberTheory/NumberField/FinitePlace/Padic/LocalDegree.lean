/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree

/-!
# The local degree of a place counts the `p`-adic embeddings

Let `K` be a number field, `p` a prime and `Ω` a normed extension of `ℚ_[p]`. An embedding
`σ : K →+* Ω` induces the finite place `σ.padicPrime p` of `K` over `p`. This file counts the
embeddings which induce a given place `v` over `p`. They correspond to the embeddings of the
completion `K_v` over `ℚ_[p]`. If `Ω` is algebraically closed, their number is therefore the local
degree `[K_v : ℚ_[p]] = e(v ∣ p) f(v ∣ p)`.

The complex embeddings of `K` can be counted in the same way after the choice of an embedding
`ι` of `ℂ` into `Ω`. This is used to distribute the embeddings of a CM type over the places at `p`.

## Main results

* `TauCeti.NumberField.ncard_setOf_padicPrime_eq_natCard_algHom`: the embeddings `K →+* Ω` which
  induce `v` are as many as the embeddings of `K_v` into `Ω` over `ℚ_[p]`.
* `TauCeti.NumberField.ncard_setOf_padicPrime_eq`: for algebraically closed `Ω`, their number is
  `e(v ∣ p) f(v ∣ p)`.
* `RingHom.ncard_setOf_padicPrime_comp_eq`: the same number for the embeddings
  `φ : K →+* C` into an algebraically closed field `C` such that `ι ∘ φ` induces `v`, where `ι` is
  an embedding of `C` into `Ω`. If `v` does not lie over `p`, there are no such embeddings
  (`RingHom.setOf_padicPrime_comp_eq_eq_empty`).
* `RingHom.existsUnique_padicPrime_comp_eq_of_localDegree_eq_one`: uniqueness at local degree one
  for any normed target extension.
* `RingHom.existsUnique_padicPrime_comp_eq_of_splitsCompletely`: over a completely split prime,
  each place comes from exactly one embedding.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped AdicCompletionExtension

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] (v : HeightOneSpectrum (𝓞 K))

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- Let `v` be a place of `K` over `p`. The embeddings of `K` into a normed extension `Ω` of
`ℚ_[p]` which induce `v` are as many as the embeddings of `K_v` into `Ω` over `ℚ_[p]`. -/
theorem ncard_setOf_padicPrime_eq_natCard_algHom [hv : v.asIdeal.LiesOver
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal] :
    {σ : K →+* Ω | σ.padicPrime p = v}.ncard = Nat.card (v.adicCompletion K →ₐ[ℚ_[p]] Ω) := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (adicCompletionEmbeddingEquiv (p := p) Ω v).symm

variable {v}

private theorem ncard_setOf_padicPrime_eq_of_isAlgClosed_or_degree_one
    (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (h : IsAlgClosed Ω ∨ v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 1) :
    {σ : K →+* Ω | σ.padicPrime p = v}.ncard =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
  have : v.asIdeal.LiesOver
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal := by
    rw [Rat.HeightOneSpectrum.liesOver_asIdeal_iff v.isPrime.ne_top,
      Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, Fact.out⟩]
    exact hv
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  -- The instance search for the nontriviality of `ℚ_[p]` runs out of time here.
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] (v.adicCompletion K) := .of_finite ℚ_[p] _
  have hd : Module.finrank ℚ_[p] (v.adicCompletion K) =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
    rw [finrank_padic_eq_finrank_adicCompletion, finrank_adicCompletion,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int, Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
  rw [ncard_setOf_padicPrime_eq_natCard_algHom, ← hd]
  apply AlgHom.natCard_of_splits
  intro x
  rcases h with h | h
  · exact IsAlgClosed.splits _
  apply Polynomial.Splits.of_natDegree_le_one
  rw [Polynomial.natDegree_map]
  exact (minpoly.natDegree_le x).trans (hd.trans h).le

/-- **The number of `p`-adic embeddings at a place.** Let `v` be a place of a number field `K` over
`p`, and let `Ω` be an algebraically closed normed extension of `ℚ_[p]`. The number of embeddings
of `K` into `Ω` which induce `v` is the local degree `e(v ∣ p) f(v ∣ p)`. -/
theorem ncard_setOf_padicPrime_eq [IsAlgClosed Ω] (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    {σ : K →+* Ω | σ.padicPrime p = v}.ncard =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ :=
  ncard_setOf_padicPrime_eq_of_isAlgClosed_or_degree_one Ω hv (.inl inferInstance)

variable {Ω}

private theorem ncard_padicPrime_preimage {C : Type*} [Field C] [IsAlgClosed C]
    (ι : C →+* Ω) (v : HeightOneSpectrum (𝓞 K)) :
    {φ : K →+* C | (ι.comp φ).padicPrime p = v}.ncard =
      {σ : K →+* Ω | σ.padicPrime p = v}.ncard := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have : CharZero C := ι.charZero
  have hι := ι.comp_left_bijective (K := K)
  exact Set.ncard_preimage_of_injective_subset_range (s := {σ : K →+* Ω | σ.padicPrime p = v})
    hι.1 fun σ _ ↦ hι.2 σ

/-- Let `v` be a place of a number field `K` over `p`, and let `ι` be an embedding of an
algebraically closed field `C`, for example `ℂ`, into an algebraically closed normed extension of
`ℚ_[p]`. The number of embeddings `φ` of `K` into `C` such that `ι ∘ φ` induces `v` is the local
degree `e(v ∣ p) f(v ∣ p)`. -/
theorem _root_.RingHom.ncard_setOf_padicPrime_comp_eq [IsAlgClosed Ω]
    {C : Type*} [Field C] [IsAlgClosed C]
    (ι : C →+* Ω)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    {φ : K →+* C | (ι.comp φ).padicPrime p = v}.ncard =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
  rw [ncard_padicPrime_preimage, ncard_setOf_padicPrime_eq Ω hv]

/-- At a place of local degree one, a comparison embedding into any normed extension of
`ℚ_[p]` selects exactly one embedding of `K` inducing that place. -/
theorem _root_.RingHom.existsUnique_padicPrime_comp_eq_of_localDegree_eq_one
    {C : Type*} [Field C] [IsAlgClosed C] (ι : C →+* Ω)
    (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (hd : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 1) :
    ∃! τ : K →+* C, (ι.comp τ).padicPrime p = v := by
  have hc : {τ : K →+* C | (ι.comp τ).padicPrime p = v}.ncard = 1 := by
    rw [ncard_padicPrime_preimage,
      ncard_setOf_padicPrime_eq_of_isAlgClosed_or_degree_one Ω hv (.inr hd), hd]
  rw [Set.ncard_eq_one] at hc
  exact Set.singleton_iff_unique_mem.mp hc

/-- If `p` splits completely in `K`, each place above it is induced by a unique embedding into
`C` via `ι`. This does not require `K` to be Galois. -/
theorem _root_.RingHom.existsUnique_padicPrime_comp_eq_of_splitsCompletely
    {C : Type*} [Field C] [IsAlgClosed C] (ι : C →+* Ω)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃! τ : K →+* C, (ι.comp τ).padicPrime p = v := by
  have := (liesOver_span_natCast_iff v.isPrime.ne_top).mpr hv
  obtain ⟨he, hf⟩ :=
    Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (Ideal.span {(p : ℤ)}) v.asIdeal (by rwa [NumberField.RingOfIntegers.rank])
  exact ι.existsUnique_padicPrime_comp_eq_of_localDegree_eq_one hv (by rw [he, hf, one_mul])

/-- Let `v` be a finite place of `K` that does not lie over `p`, and let `ι` be a ring homomorphism
from `C` to a normed field over `ℚ_[p]`. Then no ring homomorphism `φ : K →+* C` is such that
`ι ∘ φ` induces `v`. -/
theorem _root_.RingHom.setOf_padicPrime_comp_eq_eq_empty {C : Type*} [Semiring C] (ι : C →+* Ω)
    (hv : (p : 𝓞 K) ∉ v.asIdeal) : {φ : K →+* C | (ι.comp φ).padicPrime p = v} = ∅ :=
  Set.eq_empty_of_forall_notMem fun φ (hφ : (ι.comp φ).padicPrime p = v) ↦
    hv (hφ ▸ (ι.comp φ).natCast_p_mem_padicPrime p)

end TauCeti.NumberField
