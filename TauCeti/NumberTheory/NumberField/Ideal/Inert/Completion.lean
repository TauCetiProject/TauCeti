/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.NumberField.Ideal.Norm
import TauCeti.NumberTheory.RamificationInertia.NumberField

/-!
# Completions above an inert prime

Let `F / K` be an extension of number fields and let `v` be a finite place of `K` that stays
prime in `F`, so that the place `w` of `F` above `v` is `v 𝓞 F`. This file computes the local
invariants at `w`: the completed extension `F_w / K_v` has degree `[F : K]`, and the residue field
of `F_w` has `N(v) ^ [F : K]` elements.

The facts that hold for any Dedekind extension, that `w` is `v 𝓞 F`, unramified over `v`, and
that `F_w / K_v` is unramified, are in
`TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_of_isPrime_map`: if `v`
  stays prime in `F`, the residue field of `F_w` has `N(v) ^ [F : K]` elements.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_of_isPrime_map`: if `v` stays prime
  in `F`, then `[F_w : K_v] = [F : K]`.
-/

public section

open IsDedekindDomain NumberField Module
open scoped AdicCompletionExtension ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  (v : HeightOneSpectrum (𝓞 K)) [(v.asIdeal.map (algebraMap (𝓞 K) (𝓞 F))).IsPrime]
  (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]

/-- **The residue field above an inert prime.** For an extension `F / K` of number fields and a
finite place `v` of `K` that stays prime in `F`, the residue field of `F_w` at the place `w`
above `v` has `N(v) ^ [F : K]` elements. -/
theorem natCard_residueField_adicCompletion_of_isPrime_map :
    Nat.card 𝓀[w.adicCompletion F] = Ideal.absNorm v.asIdeal ^ finrank K F := by
  rw [w.natCard_residueField_adicCompletion_eq_absNorm (K := F),
    v.asIdeal_eq_map_of_isPrime_map w, Ideal.absNorm_algebraMap_ringOfIntegers]

/-- **The local degree above an inert prime.** For an extension `F / K` of number fields and a
finite place `v` of `K` that stays prime in `F`, with `w` the place above it,
`[F_w : K_v] = [F : K]`. -/
theorem finrank_adicCompletion_of_isPrime_map :
    finrank (v.adicCompletion K) (w.adicCompletion F) = finrank K F := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [finrank_adicCompletion v w, v.ramificationIdx_eq_one_of_isPrime_map w, one_mul,
    v.asIdeal_eq_map_of_isPrime_map w]
  exact Ideal.inertiaDeg_map_of_isPrime_map v.asIdeal

end IsDedekindDomain.HeightOneSpectrum
