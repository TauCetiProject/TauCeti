/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree

/-!
# The number of `p`-adic embeddings of a number field at a place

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
* `TauCeti.NumberField.ncard_setOf_padicPrime_comp_eq`: the same number for the embeddings
  `φ : K →+* C` into an algebraically closed field `C` such that `ι ∘ φ` induces `v`, where `ι` is
  an embedding of `C` into `Ω`.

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
  obtain ⟨e, he⟩ := exists_equiv_sigma_adicCompletion K p Ω
  let w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal} := ⟨v, hv⟩
  have key (σ : K →+* Ω) : σ.padicPrime p = v ↔ (e σ).1 = w := by
    rw [← (he σ).1]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr ((e.subtypeEquiv (q := fun z ↦ z.1 = w) key).trans (Equiv.sigmaSubtype w))

variable [IsAlgClosed Ω] {v}

/-- **The number of `p`-adic embeddings at a place.** Let `v` be a place of a number field `K` over
`p`, and let `Ω` be an algebraically closed normed extension of `ℚ_[p]`. The number of embeddings
of `K` into `Ω` which induce `v` is the local degree `e(v ∣ p) f(v ∣ p)`. -/
theorem ncard_setOf_padicPrime_eq (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    {σ : K →+* Ω | σ.padicPrime p = v}.ncard =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
  have : v.asIdeal.LiesOver
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal :=
    (Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff v.isPrime.ne_top _).2 hv
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  -- The instance search for the nontriviality of `ℚ_[p]` runs out of time here.
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] (v.adicCompletion K) := .of_finite ℚ_[p] _
  rw [ncard_setOf_padicPrime_eq_natCard_algHom,
    AlgHom.natCard_of_splits _ _ _ fun _ ↦ IsAlgClosed.splits _,
    finrank_padic_eq_finrank_adicCompletion, finrank_adicCompletion,
    Ideal.ramificationIdx_ringOfIntegers_rat_eq_int, Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]

variable {Ω}

/-- Let `v` be a place of a number field `K` over `p`, and let `ι` be an embedding of an
algebraically closed field `C`, for example `ℂ`, into an algebraically closed normed extension of
`ℚ_[p]`. The number of embeddings `φ` of `K` into `C` such that `ι ∘ φ` induces `v` is the local
degree `e(v ∣ p) f(v ∣ p)`. -/
theorem ncard_setOf_padicPrime_comp_eq {C : Type*} [Field C] [IsAlgClosed C] (ι : C →+* Ω)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    {φ : K →+* C | (ι.comp φ).padicPrime p = v}.ncard =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have : CharZero C := ι.charZero
  -- Both fields contain `[K : ℚ]` embeddings of `K`, so composition with `ι` is bijective.
  have hι : Function.Bijective fun φ : K →+* C ↦ ι.comp φ :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h ↦ RingHom.ext fun x ↦ ι.injective (DFunLike.congr_fun h x),
        by rw [Embeddings.card, Embeddings.card]⟩
  rw [← ncard_setOf_padicPrime_eq Ω hv]
  exact Set.ncard_preimage_of_injective_subset_range (s := {σ : K →+* Ω | σ.padicPrime p = v})
    hι.1 fun σ _ ↦ hι.2 σ

end TauCeti.NumberField
