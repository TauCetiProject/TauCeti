/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Embeddings of number fields into `ℚ_[p]`

A ring embedding `φ : K →+* ℚ_[p]` of a number field carries the ring of integers `𝓞 K` into
`ℤ_[p]`, because `ℤ_[p]` is integrally closed in `ℚ_[p]`. Reducing modulo `p` then gives a
surjection `𝓞 K → 𝔽_p`, whose kernel is the prime `φ.padicPrime p` of `φ`, the integers `x` with
`‖φ x‖ < 1` (`RingHom.mem_padicPrime_iff`). So this prime of `𝓞 K` above `p` has residue field
`𝔽_p`, that is residue degree one. This is how an embedding into `ℚ_[p]` is seen by the Frobenius
at `p`: at a prime unramified in a Galois closure, a residue-degree-one prime is the same as a
Frobenius element fixing the corresponding coset.

The converse, for a prime of ramification index and residue degree one, whose completion is
`ℚ_[p]`, is not proved here. Residue degree one alone does not suffice: `2` is totally ramified in
`ℚ(∛2)`, so the prime above it has residue degree one, but `ℚ(∛2)` does not embed in `ℚ_[2]`.

## Main results

* `RingHom.inertiaDeg_padicPrime`: the prime of an embedding of a number field into `ℚ_[p]` has
  residue degree one over the prime of `𝓞 ℚ` above `p`.
-/

public section

open NumberField IsDedekindDomain

/-- **An embedding into `ℚ_[p]` gives a prime of residue degree one.** If a number field `K` embeds
into `ℚ_[p]` by `φ`, then the prime `φ.padicPrime p` of `𝓞 K`, which lies over the prime of `𝓞 ℚ`
above `p` (`RingHom.liesOver_padicPrime`), has residue degree one over it. -/
theorem RingHom.inertiaDeg_padicPrime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    [hp : Fact p.Prime] (φ : K →+* ℚ_[p]) : (φ.padicPrime p).asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  -- `φ` maps `𝓞 K` into `ℤ_[p]`; reducing modulo `p` gives a surjection `ψ : 𝓞 K → 𝔽_p`.
  let ι : 𝓞 K →+* ℤ_[p] :=
    (φ.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring p) fun x ↦
      IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        (x.isIntegral_coe.map φ.toIntAlgHom)
  let ψ : 𝓞 K →+* ZMod p := PadicInt.toZMod.comp ι
  have hψ : Function.Surjective ψ := ZMod.ringHom_surjective ψ
  -- The kernel of `ψ` is the prime of `φ`: `ι x` lies in the maximal ideal of `ℤ_[p]` exactly
  -- when `‖φ x‖ < 1`.
  have hker : RingHom.ker ψ = (φ.padicPrime p).asIdeal := Ideal.ext fun x ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
      RingHom.mem_padicPrime_iff, RingOfIntegers.coe_eq_algebraMap]
    -- `ι x`, read in `ℚ_[p]`, is `φ x` by definition: `ι` is `φ` with its codomain restricted
    -- to `PadicInt.subring p`, whose elements are those of `ℤ_[p]`
    rfl
  -- Both residue fields have `p` elements, so `p ^ f = p`.
  have hcard : Ideal.absNorm (φ.padicPrime p).asIdeal = p := by
    rw [← hker, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective hψ).toEquiv, Nat.card_zmod]
  have h := Ideal.absNorm_pow_inertiaDeg
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩).asIdeal
    (φ.padicPrime p).asIdeal
  rwa [hcard, Rat.HeightOneSpectrum.absNorm_asIdeal,
    Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, hp.out⟩,
    Nat.pow_eq_self_iff hp.out.one_lt] at h
