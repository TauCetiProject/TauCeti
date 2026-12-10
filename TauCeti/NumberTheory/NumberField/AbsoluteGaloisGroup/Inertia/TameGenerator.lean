/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over

/-!
# Tame generators of inertia at a place of `Ω`

Let `K` be a number field inside a field `Ω`, `v` a finite place of `K` and `A` a valuation
subring of `Ω` (a place of `Ω`), with inertia group `I_A ≤ Gal(Ω/K)`. An element `γ` of `I_A` is
a *tame generator* at `A` above `v` (`ValuationSubring.IsTameGeneratorAt A v γ`) if for every
`n` prime to the residue characteristic of `v`, that is `(n : 𝓞 K) ∉ v`, there are a uniformiser
`π ∈ K` at `v` and `y ∈ Ω` with `y ^ n = π` such that `γ y / y` is a primitive `n`-th root of
unity. The uniformiser and the root may depend on `n`, and the primitive root is not prescribed.

## Main definitions

* `ValuationSubring.IsTameGeneratorAt A v γ`: `γ` is a tame generator of inertia at `A` above `v`.

## Main results

* `ValuationSubring.LiesOver.natCast_notMem_iff`: for `A` over `v`, `n` is prime to `v` exactly
  when `A.valuation n = 1`.
* `ValuationSubring.IsTameGeneratorAt.exists_root_of_valuation_eq_one`: the defining property
  with the condition on `n` read at `A`.
* `ValuationSubring.IsTameGeneratorAt.exists_apply_ne`: for `n ≥ 2` prime to `v`, a tame generator
  moves an `n`-th root of a uniformiser of `K` at `v`.
* `ValuationSubring.IsTameGeneratorAt.ne_one`: a tame generator is not the identity.
* `ValuationSubring.IsTameGeneratorAt.mem_inertiaAbove`: a tame generator at a place above
  `v ∈ T` lies in `I_T` (`TauCeti.GaloisRep.inertiaAbove`).

## Implementation notes

The place `v` is a parameter, not read off `A`: the predicate makes sense for any `A`, and the
consumers assume `A.LiesOver v`. Being prime to the residue characteristic is `(n : 𝓞 K) ∉ v`,
which for `A` over `v` is `A.valuation n = 1` (`ValuationSubring.LiesOver.natCast_notMem_iff`,
from `ValuationSubring.IsCenteredAt.valuation_algebraMap_eq_one_iff`); it excludes
`n = 0`. A uniformiser at `v` is `v.valuation K π = exp (-1)`, which for `A` over `v` is
irreducibility in `A ∩ K` (`ValuationSubring.LiesOver.irreducible_iff`). Inertia membership is
stated in `Gal(Ω/K)`, as in `TauCeti.GaloisRep.inertiaAbove`. The existence of a tame generator
(the roadmap's §1.4(d), via the transitivity of inertia on the roots of `X ^ n - π`) is not here.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (*Local Fields*), Chapter IV, §2, for tame inertia.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II, §9, for tamely ramified
  extensions.

## Provenance

The predicate follows `New.IsTameGenerator` (`src/Lib/ClassField/Local/ArtinMap.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted, not copied**: it is stated with Mathlib's
`ValuationSubring.inertiaSubgroup`, the `v`-adic valuation of a `HeightOneSpectrum` and an element
of `Gal(Ω/K)`, for any field extension `Ω` of `K`.
-/

public section

open IsDedekindDomain NumberField

namespace ValuationSubring

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K))

/-- **A tame generator of inertia at a place of `Ω`.** The element `γ` of `Gal(Ω/K)` lies in the
inertia group of `A`, and for every `n` prime to the residue characteristic of `v` there are a
uniformiser `π ∈ K` at `v` and `y ∈ Ω` with `y ^ n = π` such that `γ y / y` is a primitive
`n`-th root of unity. It is meant for `A` lying over `v` (`ValuationSubring.LiesOver`), which the
results below assume where they need it. -/
structure IsTameGeneratorAt (γ : Ω ≃ₐ[K] Ω) : Prop where
  /-- `γ` lies in the inertia group of `A`, read in `Gal(Ω/K)`. -/
  mem_inertia : γ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype
  /-- For `n` prime to `v`, `γ` multiplies an `n`-th root of a uniformiser at `v` by a primitive
  `n`-th root of unity. -/
  exists_root (n : ℕ) : (n : 𝓞 K) ∉ v.asIdeal → ∃ π : K,
    v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ y / y) n

omit [NumberField K] in
/-- For `A` over `v`, a natural number is prime to `v` exactly when it is a unit at `A`. -/
theorem LiesOver.natCast_notMem_iff {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 K)}
    (hA : A.LiesOver v) (n : ℕ) : (n : 𝓞 K) ∉ v.asIdeal ↔ A.valuation (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 K) Ω) n, IsCenteredAt.valuation_algebraMap_eq_one_iff hA]

namespace IsTameGeneratorAt

variable {A v} {γ : Ω ≃ₐ[K] Ω}

/-- **A tame generator moves roots of uniformisers.** For `n ≥ 2` prime to `v`, a tame generator
moves some `n`-th root of a uniformiser of `K` at `v`: otherwise `γ y / y = 1` would be a
primitive `n`-th root of unity. -/
theorem exists_apply_ne (h : A.IsTameGeneratorAt v γ) {n : ℕ} (hn : (n : 𝓞 K) ∉ v.asIdeal)
    (hn1 : 1 < n) : ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ γ y ≠ y := by
  obtain ⟨π, hπ, y, hy, hprim⟩ := h.exists_root n hn
  refine ⟨π, hπ, y, hy, fun hγ ↦ ?_⟩
  -- A uniformiser is nonzero, hence so is its root `y`.
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  have hn0 : n ≠ 0 := by omega
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0, eq_comm, map_eq_zero_iff _ (algebraMap K Ω).injective] at hy
    exact hπ0 hy
  have h1 : γ y / y = 1 := by rw [hγ, div_self hy0]
  exact hprim.ne_one hn1 h1

/-- For `A` over `v`, the defining property of a tame generator in terms of `A`: for every `n`
that is a unit at `A`, `γ` multiplies an `n`-th root of a uniformiser at `v` by a primitive
`n`-th root of unity. -/
theorem exists_root_of_valuation_eq_one (h : A.IsTameGeneratorAt v γ) (hA : A.LiesOver v)
    {n : ℕ} (hn : A.valuation (n : Ω) = 1) : ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ y / y) n :=
  h.exists_root n ((hA.natCast_notMem_iff n).mpr hn)

/-- **A tame generator is not the identity.** One of `2` and `3` is prime to `v`, and a tame
generator moves a root of a uniformiser of that degree. -/
theorem ne_one (h : A.IsTameGeneratorAt v γ) : γ ≠ 1 := by
  have h23 : ((2 : ℕ) : 𝓞 K) ∉ v.asIdeal ∨ ((3 : ℕ) : 𝓞 K) ∉ v.asIdeal := by
    by_contra! hc
    have h1 : ((3 : ℕ) : 𝓞 K) - ((2 : ℕ) : 𝓞 K) = 1 := by norm_num
    have hmem : ((3 : ℕ) : 𝓞 K) - ((2 : ℕ) : 𝓞 K) ∈ v.asIdeal := v.asIdeal.sub_mem hc.2 hc.1
    rw [h1] at hmem
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
  rintro rfl
  rcases h23 with h2 | h3
  · obtain ⟨_, _, y, _, hy⟩ := h.exists_apply_ne h2 one_lt_two
    exact hy (AlgEquiv.one_apply y)
  · obtain ⟨_, _, y, _, hy⟩ := h.exists_apply_ne h3 (by norm_num)
    exact hy (AlgEquiv.one_apply y)

/-- A tame generator at a place of `Ω` above a place of `T` lies in the inertia `I_T` above
`T`. -/
theorem mem_inertiaAbove (h : A.IsTameGeneratorAt v γ) (hA : A.LiesOver v)
    {T : Set (HeightOneSpectrum (𝓞 K))} (hv : v ∈ T) :
    γ ∈ TauCeti.GaloisRep.inertiaAbove K Ω T :=
  TauCeti.GaloisRep.map_inertiaSubgroup_subset_inertiaAbove hv hA h.mem_inertia

end IsTameGeneratorAt

end ValuationSubring
