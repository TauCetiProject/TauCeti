/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition

/-!
# Tame generators of inertia

Let `F` be a number field, `G_F = Gal(F^alg/F)`, `P` a finite place of `F`, and `Q` a place of
`F^alg` above `P`: a maximal ideal of the integral closure of `𝓞 F` in `F^alg` lying over `P`. An
element `γ` of the inertia group `I_Q` is a *tame generator* at `Q` if, for every `n` prime to the
residue characteristic of `P`, there are a uniformiser `π` of `F` at `P` and an `n`-th root `y` of
`π` in `F^alg` such that `γ(y)/y` is a primitive `n`-th root of unity. Its image then generates
the tame inertia quotient `I_Q / P_Q`, and a homomorphism with open kernel from `I_Q` to a group of
order prime to `P` is determined by its value at `γ`.

## Main definitions

* `TauCeti.GaloisRep.IsTameGeneratorAt P Q γ`: `γ` is a tame generator of inertia at `Q`;
  `TauCeti.GaloisRep.isTameGeneratorAt_iff` unfolds it.

## Implementation notes

Texts on Galois representations fix *the* tame generator at a chosen place. Its existence is local
Kummer theory (inertia permutes the `n`-th roots of a uniformiser transitively). The predicate
records the property of a tame generator, so that definitions using one make no choice. It is meant
for a maximal ideal `Q` lying over `P`; for other `Q` it is still defined but has no meaning.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2.

## Provenance

The notion is the tame generator of the conventions of the roadmap
`ShortGRH/SelmerBoundsForAnticyclotomicTwists` ("a chosen *tame generator*, an element `γ` of the
inertia group such that …"), formalized in grh-lean as `New.IsPlaceOver.exists_tameGenerator` and
`New.IsPlaceOver.tameGenerator` (`grh/src/Lib/ClassField/Local/ArtinMap.lean`;
https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC). **Adapted, not copied**: it is stated for Tau Ceti's places of
`F^alg` and `inertiaGroup`, and as a predicate rather than a chosen element.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F]

/-- **Tame generators of inertia.** For a finite place `P` of a number field `F` and an ideal `Q`
of the integral closure of `𝓞 F` in `F^alg` (meant to be a maximal ideal over `P`), `γ ∈ G_F` is a
*tame generator* at `Q` if it lies in the inertia group of `Q` and, for every `n` prime to `P`,
there are a uniformiser `π` of `F` at `P` and an `n`-th root `y` of `π` such that `γ y / y` is a
primitive `n`-th root of unity. -/
def IsTameGeneratorAt (P : HeightOneSpectrum (𝓞 F))
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (γ : Field.absoluteGaloisGroup F) :
    Prop :=
  γ ∈ inertiaGroup F Q ∧ ∀ n : ℕ, (n : 𝓞 F) ∉ P.asIdeal → ∃ π : 𝓞 F,
    P.intValuation π = WithZero.exp (-1) ∧ ∃ y : AlgebraicClosure F,
      y ^ n = algebraMap (𝓞 F) (AlgebraicClosure F) π ∧ IsPrimitiveRoot
        (DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) γ y / y) n

variable {P : HeightOneSpectrum (𝓞 F)} {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
  {γ : Field.absoluteGaloisGroup F}

/-- The defining property of a tame generator, as a rewrite rule. -/
theorem isTameGeneratorAt_iff : IsTameGeneratorAt P Q γ ↔ γ ∈ inertiaGroup F Q ∧
    ∀ n : ℕ, (n : 𝓞 F) ∉ P.asIdeal → ∃ π : 𝓞 F, P.intValuation π = WithZero.exp (-1) ∧
      ∃ y : AlgebraicClosure F, y ^ n = algebraMap (𝓞 F) (AlgebraicClosure F) π ∧ IsPrimitiveRoot
        (DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) γ y / y) n :=
  Iff.rfl

/-- A tame generator lies in the inertia group. -/
theorem IsTameGeneratorAt.mem_inertiaGroup (h : IsTameGeneratorAt P Q γ) :
    γ ∈ inertiaGroup F Q :=
  h.1

end TauCeti.GaloisRep
