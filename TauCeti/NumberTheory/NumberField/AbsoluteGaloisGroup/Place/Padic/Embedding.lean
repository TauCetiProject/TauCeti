/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding
import TauCeti.Algebra.CharP.Quotient
import TauCeti.RingTheory.Valuation.InfiniteGalois

/-!
# Places of an algebraic extension induced by embeddings into `PadicAlgCl p`

The places of an algebraic extension `Ω` of a number field `K` that arise from the ring of
integers `PadicAlgCl.integerValuationSubring p` of `PadicAlgCl p`: every place of `Ω` above a
finite place `v` of `K` is the pullback of `integerValuationSubring p` along an embedding
`Ω →+* PadicAlgCl p`, where `p` is the rational prime below `v`
(`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`). The pullback along an
embedding `e` of a field `Ω` lies over the prime of `K` induced by the restriction of `e` to `K`
(`ValuationSubring.liesOver_comap_integerValuationSubring`). The embedding is produced from an
embedding of `K` inducing `v` (`TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq`), extended to an
algebraic closure of `Ω` by algebraic closedness; the pullback place is then moved onto an extension
of the prescribed place above `v` by the transitivity of the Galois action on places
(`ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_isGalois`), and restricted to `Ω`.

## Main results

* `ValuationSubring.valuation_comap_integerValuationSubring_natCast_lt_one`: `p` has valuation
  less than `1` at a pullback of `integerValuationSubring p`.
* `ValuationSubring.liesOver_comap_integerValuationSubring`: the pullback along `e` lies over the
  prime induced by `e` on `K`.
* `ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`: every place of
  an algebraic extension `Ω` of `K` above `v` is such a pullback.
* `ValuationSubring.LiesOver.exists_padicEmbedding`: moreover, for `p` the residue characteristic
  of `v`, the embedding can be taken to induce `v` on `K`.
* `ValuationSubring.exists_padicEmbedding_of_liesOver`: for a prime `Q` of
  `integralClosure (𝓞 K) (AlgebraicClosure K)` over `v`, produces an embedding into
  `PadicAlgCl (ringChar (𝓞 K ⧸ v.asIdeal))` inducing both `Q.valuationSubringAtPrime` and `v`.

## Provenance

The statements are the counterparts, for a general number field `K` and the library's
`RingHom.padicPrime` in place of a custom type of finite places, of the place clauses of
`New.IsPlaceOver.exists_isCompletionEmb` in grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207
(`grh/src/Lib/ClassField/Places/DecompositionCompletion.lean`), Apache 2.0,
Copyright 2026 Anthropic, PBC. The proofs here are new.

The action of the decomposition group of such a place on `PadicAlgCl p`, identifying it with the
Galois group of `PadicAlgCl p` over the closure of the image of `K`, is
`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` in
`TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/Place/Padic/Decomposition.lean`. Not in
this file or there: the local field datum (uniformisers, normalised valuations, Frobenius
elements) attached to a place of `AlgebraicClosure K`.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

section Place

namespace ValuationSubring

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  {v : HeightOneSpectrum (𝓞 K)}

/-- The valuation of the rational prime `p` at a place of `Ω` pulled back from
`integerValuationSubring p` along an embedding `e` is less than `1`: the image of `p` is a
nonunit of `integerValuationSubring p`. In particular such a place can only lie over a
prime above `p`. -/
theorem valuation_comap_integerValuationSubring_natCast_lt_one {Ω : Type*} [Field Ω]
    (e : Ω →+* PadicAlgCl p) :
    ((PadicAlgCl.integerValuationSubring p).comap e).valuation (p : Ω) < 1 := by
  rw [← mem_nonunits_iff, mem_nonunits_comap,
    PadicAlgCl.mem_nonunits_integerValuationSubring, map_natCast]
  exact PadicAlgCl.norm_p_lt_one p

/-- **The pullback of `integerValuationSubring p` along an embedding is a place above the
induced prime.** If the restriction of `e : Ω →+* PadicAlgCl p` to `K` induces the prime
`v`, then the pullback of `integerValuationSubring p` along `e` lies over `v`. -/
theorem liesOver_comap_integerValuationSubring {Ω : Type*} [Field Ω] [Algebra K Ω]
    (e : Ω →+* PadicAlgCl p)
    (h : (e.comp (algebraMap K Ω)).padicPrime p = v) :
    ((PadicAlgCl.integerValuationSubring p).comap e).LiesOver v := by
  refine (ValuationSubring.liesOver_iff _).mpr fun x ↦ ?_
  rw [mem_nonunits_comap, PadicAlgCl.mem_nonunits_integerValuationSubring,
    IsScalarTower.algebraMap_apply (𝓞 K) K Ω x,
    ← RingOfIntegers.coe_eq_algebraMap, ← RingHom.comp_apply,
    ← RingHom.mem_padicPrime_iff (p := p), h]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Every place above `v` is a pullback of `integerValuationSubring p`.** Let `Ω` be an
algebraic extension of `K`. For every place `A` of `Ω` above a finite place `v` above `p`, there is
an embedding `e : Ω →+* PadicAlgCl p` with `A` equal to the pullback of
`integerValuationSubring p` along `e`. -/
theorem LiesOver.exists_comap_integerValuationSubring_eq {A : ValuationSubring Ω}
    (hv : (p : 𝓞 K) ∈ v.asIdeal) (h : A.LiesOver v) :
    ∃ e : Ω →+* PadicAlgCl p, (PadicAlgCl.integerValuationSubring p).comap e = A := by
  -- extend `A` to a place `B` of an algebraic closure `L` of `Ω`, which is Galois over `K`
  let L := AlgebraicClosure Ω
  obtain ⟨B, hBA⟩ := A.exists_comap_eq (algebraMap Ω L)
  have : IsAlgClosure K L := ⟨inferInstance, Algebra.IsAlgebraic.trans K Ω L⟩
  have : IsGalois K L := IsAlgClosure.isGalois K L
  -- take an embedding of `K` inducing `v`, and extend it to `L`
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq p hv
  let : Algebra K (PadicAlgCl p) := σ.toAlgebra
  let e₀ : L →ₐ[K] PadicAlgCl p := IsAlgClosed.lift
  have hcomp : (e₀ : L →+* PadicAlgCl p).comp (algebraMap K L) = σ := e₀.comp_algebraMap
  have hB₀ : ((PadicAlgCl.integerValuationSubring p).comap (e₀ : L →+* PadicAlgCl p)).LiesOver v :=
    liesOver_comap_integerValuationSubring p _ (hcomp ▸ hσ)
  -- the pullback place and `B` have the same restriction to `K`, so they are conjugate
  obtain ⟨τ, hτ⟩ := exists_algEquiv_smul_eq_of_comap_eq_of_isGalois (A' := B)
    (hB₀.comap_eq.trans (by rw [← comap_comap_algebraMap (M := Ω), hBA, h.comap_eq]))
  refine ⟨((e₀ : L →+* PadicAlgCl p).comp (MulSemiringAction.toRingHom Gal(L/K) L τ⁻¹)).comp
    (algebraMap Ω L), ?_⟩
  rw [← comap_comap, ← comap_comap, ← pointwise_smul_eq_comap, hτ, hBA]

/-- **Every place above `v` comes from a `p`-adic embedding inducing `v`.** A place `A` of an
algebraic extension `Ω` of `K` above a finite place `v` is the pullback of
`integerValuationSubring p` along an embedding `e : Ω →+* PadicAlgCl p` inducing `v` on `K`, for
`p` the residue characteristic of `v`. -/
theorem LiesOver.exists_padicEmbedding {A : ValuationSubring Ω} (h : A.LiesOver v) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (e : Ω →+* PadicAlgCl p),
      p = ringChar (𝓞 K ⧸ v.asIdeal) ∧ (PadicAlgCl.integerValuationSubring p).comap e = A ∧
        (e.comp (algebraMap K Ω)).padicPrime p = v := by
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  have hpv := (Ideal.ringChar_quotient_dvd_iff (I := v.asIdeal) _).1 dvd_rfl
  obtain ⟨e, he⟩ := h.exists_comap_integerValuationSubring_eq _ hpv
  exact ⟨_, this, e, rfl, he,
    LiesOver.unique _ (he ▸ liesOver_comap_integerValuationSubring _ e rfl) h⟩

/-- **Every prime `Q` over `v` comes from a `p`-adic embedding of `AlgebraicClosure K`.**
For a prime `Q` of `integralClosure (𝓞 K) (AlgebraicClosure K)` lying over `v`, where
`p = ringChar (𝓞 K ⧸ v.asIdeal)`, there is an embedding `e : AlgebraicClosure K →+* PadicAlgCl p`
pulling `integerValuationSubring p` back to `Q.valuationSubringAtPrime (AlgebraicClosure K)` and
inducing `v` on `K`. -/
theorem exists_padicEmbedding_of_liesOver {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K)))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    letI : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
    ∃ e : AlgebraicClosure K →+* PadicAlgCl (ringChar (𝓞 K ⧸ v.asIdeal)),
      (PadicAlgCl.integerValuationSubring (ringChar (𝓞 K ⧸ v.asIdeal))).comap e =
        Q.valuationSubringAtPrime (AlgebraicClosure K) ∧
      (e.comp (algebraMap K (AlgebraicClosure K))).padicPrime (ringChar (𝓞 K ⧸ v.asIdeal)) = v := by
  have hL : (Q.valuationSubringAtPrime (AlgebraicClosure K)).LiesOver v := by
    rw [ValuationSubring.LiesOver, Ideal.over_def Q v.asIdeal]
    exact Ideal.isCenteredAt_valuationSubringAtPrime.under
  obtain ⟨_, _, e, rfl, he⟩ := hL.exists_padicEmbedding
  exact ⟨e, he⟩

end ValuationSubring

end Place
