/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Frobenius.Localization

/-!
# Frobenius congruence for conjugation-corrected letter maps

Let `S` be a ring essentially of finite type over `ℤ` with an arithmetic Frobenius `φ` at a prime
`Q` that lies over a rational prime `p` and is unramified over `ℤ`, and let `c` be an involution
of `S` commuting with `φ ^ e`. A *letter map* is a ring map `u : S →+* R`. In a signed Frobenius
orbit, the step from one letter map to the next applies `φ ^ e` and then `c`: the next letter map
is `u ∘ φ ^ e ∘ c`.

Two consecutive letter maps need not extend to the same localization `S_Q`. Correct them by
opposite choices of conjugation, that is, precompose one of them with `c`. If the corrected maps
`f` and `g` extend to `S_Q`, then `g = f ∘ (local lift of φ) ^ e`, so `g(y) ≡ f(y) ^ (p ^ e)`
modulo `p`, by `AlgHom.IsArithFrobAt.natCast_dvd_localize_pow_sub_pow`. The congruence holds
modulo the rational prime `p` in the target, not only modulo its maximal ideal. This is the
congruence required between consecutive letters of a `TauCeti.FrobeniusCycle`.

## Main results

* `TauCeti.FrobeniusCycle.natCast_dvd_sub_pow_of_isArithFrobAt`: the corrected letter maps `f`,
  `g` satisfy `p ∣ g y - f y ^ p ^ e` for every `y : S_Q`.

## References

* The signed step and the conjugation correction follow `New.Data.dvd_letterEmbedding_sub_pow`
  in `grh/src/New/UpperBound/Divisibility/MarkOperator.lean` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.FrobeniusCycle

/-- Let `Q` be a prime of `S`, essentially of finite type over `ℤ`, lying over `p` and unramified
over `ℤ`, let `φ` be an arithmetic Frobenius at `Q`, and let `c` be an involution of `S` commuting
with `φ ^ e`. Suppose consecutive letter maps are `u` and `u ∘ φ ^ e ∘ c`, and that `f` and `g`
on `S_Q` extend them corrected by opposite conjugation choices (`b` records which one is
corrected). Then `g y` is congruent to `f y ^ p ^ e` modulo `p` for every `y : S_Q`. The letter
maps themselves need not extend to `S_Q`. -/
theorem natCast_dvd_sub_pow_of_isArithFrobAt {S R : Type*} [CommRing S] [CommRing R]
    [Algebra.EssFiniteType ℤ S] {Q : Ideal S} [Q.IsPrime] [Algebra.IsUnramifiedAt ℤ Q]
    {p e : ℕ} [Q.LiesOver (Ideal.span {(p : ℤ)})] {φ : S →ₐ[ℤ] S} (hφ : φ.IsArithFrobAt Q)
    {c : S →ₐ[ℤ] S} (hc : c * c = 1) (hcomm : Commute c (φ ^ e))
    (u : S →+* R) (f g : Localization.AtPrime Q →+* R) (b : Bool)
    (hf : ∀ x, f (algebraMap S (Localization.AtPrime Q) x) = u (if b then c x else x))
    (hg : ∀ x, g (algebraMap S (Localization.AtPrime Q) x) =
      u ((φ ^ e) (c (if b then x else c x)))) (y : Localization.AtPrime Q) :
    (p : R) ∣ g y - f y ^ p ^ e := by
  have hinvol (x : S) : c (c x) = x := congrArg (fun k : S →ₐ[ℤ] S ↦ k x) hc
  have hmove (x : S) : c ((φ ^ e) x) = (φ ^ e) (c x) :=
    congrArg (fun k : S →ₐ[ℤ] S ↦ k x) hcomm.eq
  have hlocal : g = f.comp ↑(hφ.localize ^ e) := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hφ.localize_pow_algebraMap, hf, hg]
    cases b
    · simp only [Bool.false_eq_true, ite_false, hinvol]
    · simp only [ite_true, hmove]
  rw [hlocal, RingHom.comp_apply, AlgHom.coe_toRingHom]
  exact hφ.natCast_dvd_localize_pow_sub_pow f e y

end TauCeti.FrobeniusCycle
