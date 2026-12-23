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

/-!
# Places of the algebraic closure induced by embeddings into `PadicAlgCl p`

The places of `AlgebraicClosure K`, for a number field `K`, that arise from the ring of
integers `PadicAlgCl.integerValuationSubring p` of `PadicAlgCl p`: every place of
`AlgebraicClosure K` above a finite place `v` of `K` is the pullback of
`integerValuationSubring p` along an embedding `AlgebraicClosure K →+* PadicAlgCl p`, where `p`
is the rational prime below `v`
(`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`). The pullback along an
embedding `e` of a field `Ω` lies over the prime of `K` induced by the restriction of `e` to `K`
(`ValuationSubring.liesOver_comap_integerValuationSubring`). The embedding is produced from an
embedding of `K` inducing `v` (`TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq`), extended to
`AlgebraicClosure K` by algebraic closedness; the pullback place is then moved onto any
prescribed place above `v` by the transitivity of the Galois action on places.

## Main results

* `ValuationSubring.valuation_comap_integerValuationSubring_natCast_lt_one`: `p` has valuation
  less than `1` at a pullback of `integerValuationSubring p`.
* `ValuationSubring.liesOver_comap_integerValuationSubring`: the pullback along `e` lies over the
  prime induced by `e` on `K`.
* `ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`: every place of
  `AlgebraicClosure K` above `v` is such a pullback.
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

/-- **Every place above `v` is a pullback of `integerValuationSubring p`.** For every place
`A` of the algebraic closure of `K` above a finite place `v` above `p`, there is an
embedding `e : AlgebraicClosure K →+* PadicAlgCl p` with `A` equal to the pullback of
`integerValuationSubring p` along `e`. -/
theorem LiesOver.exists_comap_integerValuationSubring_eq
    {A : ValuationSubring (AlgebraicClosure K)} (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (h : A.LiesOver v) :
    ∃ e : AlgebraicClosure K →+* PadicAlgCl p,
      (PadicAlgCl.integerValuationSubring p).comap e = A := by
  -- Take an embedding inducing `v`, extend it to `AlgebraicClosure K`, and move the pullback place
  -- onto `A` by the transitivity of the Galois action on the places above `v`.
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq p hv
  -- extend `σ` to the algebraic closure, using `σ` as the `K`-algebra structure
  let : Algebra K (PadicAlgCl p) := σ.toAlgebra
  obtain ⟨e₀⟩ : Nonempty (AlgebraicClosure K →ₐ[K] PadicAlgCl p) := ⟨IsAlgClosed.lift⟩
  have hcomp : e₀.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = σ := by
    rw [AlgHom.toRingHom_eq_coe]
    exact e₀.comp_algebraMap.trans (RingHom.algebraMap_toAlgebra σ)
  have hB : ((PadicAlgCl.integerValuationSubring p).comap e₀.toRingHom).LiesOver v :=
    liesOver_comap_integerValuationSubring p e₀.toRingHom (by rw [hcomp]; exact hσ)
  -- both places are centred at primes of the integral closure over `v`
  have hQQ' : (((PadicAlgCl.integerValuationSubring p).comap e₀.toRingHom).valuation.centerIdeal
        (integralClosure (𝓞 K) (AlgebraicClosure K))
        (valuation_algebraMap_integralClosure_le_one _)).under (𝓞 K)
      = (A.valuation.centerIdeal (integralClosure (𝓞 K) (AlgebraicClosure K))
        A.valuation_algebraMap_integralClosure_le_one).under (𝓞 K) :=
    hB.under_centerIdeal_integralClosure.trans h.under_centerIdeal_integralClosure.symm
  obtain ⟨τ, hτ⟩ := TauCeti.GaloisRep.exists_smul_eq_of_isCenteredAt
    (isCenteredAt_centerIdeal _ (valuation_algebraMap_integralClosure_le_one _))
    (isCenteredAt_centerIdeal _ A.valuation_algebraMap_integralClosure_le_one) hQQ'
  -- the embedding is `e₀` precomposed with the inverse action of `τ`, as a ring
  -- homomorphism; the translate of a valuation subring is its pullback along that
  -- action (`ValuationSubring.pointwise_smul_eq_comap`), and pullbacks compose
  -- (`ValuationSubring.comap_comap`)
  refine ⟨e₀.toRingHom.comp
    (MulSemiringAction.toRingHom (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) τ⁻¹), ?_⟩
  rw [hτ, ValuationSubring.pointwise_smul_eq_comap, ValuationSubring.comap_comap]

/-- **Every place above `v` comes from a `p`-adic embedding inducing `v`.** A place `A` of the
algebraic closure of `K` above a finite place `v` is the pullback of `integerValuationSubring p`
along an embedding `e : AlgebraicClosure K →+* PadicAlgCl p` inducing `v` on `K`, for `p` the
residue characteristic of `v`. -/
theorem LiesOver.exists_padicEmbedding {A : ValuationSubring (AlgebraicClosure K)}
    (h : A.LiesOver v) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure K →+* PadicAlgCl p),
      p = ringChar (𝓞 K ⧸ v.asIdeal) ∧ (PadicAlgCl.integerValuationSubring p).comap e = A ∧
        (e.comp (algebraMap K (AlgebraicClosure K))).padicPrime p = v := by
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  have hpv : ((ringChar (𝓞 K ⧸ v.asIdeal) : ℕ) : 𝓞 K) ∈ v.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, ringChar.Nat.cast_ringChar])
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
