/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.NumberFieldEmbedding
import TauCeti.RingTheory.TotallySplit

/-!
# Embeddings into `ℚ_[p]` and primes of degree one

Let `K` be a number field and `p` a prime number. The embeddings `K → ℚ_[p]` correspond to the
primes of `𝓞 K` above `p` of ramification index and residue degree one
(`NumberField.ringHomPadicEquivPrimesOver`). If `p` splits completely, that is if there are
`[K : ℚ]` primes above `p`, then there are `[K : ℚ]` embeddings, so `ℚ_[p] ⊗[ℚ] K` is the product of
copies of `ℚ_[p]` indexed by the embeddings (`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi`).

## Main definitions

* `NumberField.ringHomPadicEquivPrimesOver`: the bijection between the embeddings `K → ℚ_[p]` and
  the primes of `𝓞 K` above `p` with ramification index and residue degree one.

## Main results

* `NumberField.card_algHom_padic_eq_finrank`: if `p` splits completely in `K`, there are `[K : ℚ]`
  embeddings of `K` into `ℚ_[p]`.
* `NumberField.isFiniteSplit_padic_tensorProduct`: then `ℚ_[p] ⊗[ℚ] K` is a finite split algebra
  over `ℚ_[p]`.
-/

public section

open IsDedekindDomain Module
open scoped NumberField TensorProduct

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The prime of an embedding into `ℚ_[p]` determines the embedding, and the primes obtained are
those above `p` with ramification index and residue degree one. -/
private theorem padicPrime_bijective : Function.Bijective
    (fun φ ↦ ⟨(φ.padicPrime p).asIdeal, ⟨(φ.padicPrime p).isPrime, φ.liesOver_span_padicPrime p⟩,
      (Ideal.ramificationIdx_ringOfIntegers_rat_eq_int _).symm.trans φ.ramificationIdx_padicPrime,
      (Ideal.inertiaDeg_ringOfIntegers_rat_eq_int _).symm.trans φ.inertiaDeg_padicPrime⟩ :
      (K →+* ℚ_[p]) → {P : Ideal (𝓞 K) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ∧
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1}) := by
  refine ⟨fun φ ψ hφψ ↦ ?_, fun P ↦ ?_⟩
  · exact RingHom.padicPrime_injective (HeightOneSpectrum.ext (congrArg Subtype.val hφψ))
  · obtain ⟨P, ⟨hP, hPp⟩, he, hf⟩ := P
    have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simpa using (Fact.out : p.Prime).ne_zero
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P⟩
    have hv : v.asIdeal.LiesOver
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal := by
      have hgen := Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, Fact.out⟩
      rw [Rat.HeightOneSpectrum.liesOver_asIdeal_iff Ideal.IsPrime.ne_top', hgen]
      exact (TauCeti.NumberField.liesOver_span_natCast_iff Ideal.IsPrime.ne_top').mp hPp
    obtain ⟨φ, hφ⟩ := (HeightOneSpectrum.exists_padicPrime_eq_iff (p := p) v).mpr
      ⟨(Ideal.ramificationIdx_ringOfIntegers_rat_eq_int P).trans he,
        (Ideal.inertiaDeg_ringOfIntegers_rat_eq_int P).trans hf⟩
    exact ⟨φ, Subtype.ext (congrArg HeightOneSpectrum.asIdeal hφ)⟩

variable (K p) in
/-- **The embeddings of a number field into `ℚ_[p]` are its primes of degree one**: sending an
embedding to its prime `RingHom.padicPrime` is a bijection from the embeddings `K → ℚ_[p]` to the
primes of `𝓞 K` above `p` with ramification index and residue degree one. -/
noncomputable def ringHomPadicEquivPrimesOver :
    (K →+* ℚ_[p]) ≃ {P : Ideal (𝓞 K) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ∧
      P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1} :=
  .ofBijective _ padicPrime_bijective

/-- The prime corresponding to an embedding into `ℚ_[p]` is `RingHom.padicPrime`. -/
@[simp]
theorem coe_ringHomPadicEquivPrimesOver_apply (φ : K →+* ℚ_[p]) :
    (ringHomPadicEquivPrimesOver K p φ : Ideal (𝓞 K)) = (φ.padicPrime p).asIdeal :=
  (rfl)

/-- **A completely split prime has the maximal number of embeddings into `ℚ_[p]`.** If there are
`[K : ℚ]` primes of `𝓞 K` above `p`, then there are `[K : ℚ]` embeddings of `K` into `ℚ_[p]`. -/
theorem card_algHom_padic_eq_finrank
    (h : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    Nat.card (K →ₐ[ℚ] ℚ_[p]) = finrank ℚ K := by
  rw [← h, ← Nat.card_coe_set_eq, ← Nat.card_congr (RingHom.equivRatAlgHom K ℚ_[p]),
    Nat.card_congr (ringHomPadicEquivPrimesOver K p)]
  -- every prime above `p` has ramification index and residue degree one
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ and_iff_left_of_imp fun hP ↦ ?_)
  obtain ⟨_, _⟩ := hP
  exact Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (Ideal.span {(p : ℤ)}) P (by rwa [RingOfIntegers.rank])

/-- **A number field is split over `ℚ_[p]` at a completely split prime**: `ℚ_[p] ⊗[ℚ] K` is a finite
product of copies of `ℚ_[p]`. -/
theorem isFiniteSplit_padic_tensorProduct
    (h : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    Algebra.IsFiniteSplit ℚ_[p] (ℚ_[p] ⊗[ℚ] K) :=
  .of_finrank_le_card_algHom <| by
    rw [finrank_baseChange, ← card_algHom_padic_eq_finrank h]
    exact (Nat.card_congr (Algebra.TensorProduct.liftEquivRight ℚ ℚ_[p] K ℚ_[p])).le

end NumberField
