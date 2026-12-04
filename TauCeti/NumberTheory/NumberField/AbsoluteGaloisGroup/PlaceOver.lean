/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Places of a fixed closure above a prime

Let `K` be a number field, `Ω` a field over `K` (for instance a fixed algebraic closure
`Ω` of `ℚ`, with every number field read as a subfield of `Ω`), and `A` a valuation
subring of `Ω`. This file sets up the vocabulary of places of `Ω` *above* a finite place
`v` of `K` (a nonzero prime of `𝓞 K`, bundled as a `HeightOneSpectrum`):

* `A.IsPlaceOver v`: `A` lies over `v`, that is `𝓞 K ∩ 𝔪_A = v`. This is the centred
  valuation subring predicate `ValuationSubring.IsCenteredAt` for `𝓞 K` and `v.asIdeal`,
  so its calculus (uniqueness of the centre, the valuation criteria, equivariance) is the
  `IsCenteredAt` API.

The number-field statements proved here are: membership in `IsPlaceOver` only needs the
nonunit condition on the integers of `K` (`ValuationSubring.isPlaceOver_iff`); a place of
`Ω` lies over at most one `v` (`ValuationSubring.IsPlaceOver.unique`); every `v` has a
place of the algebraic closure above it
(`ValuationSubring.exists_isPlaceOver_algebraicClosure`, through the centred valuation
subrings of `TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/ValuationSubring.lean`);
a valuation subring whose valuation is nontrivial on `K` lies over some `v`
(`ValuationSubring.exists_isPlaceOver`); translating a place by an automorphism fixing `K`
keeps it over the same `v` (`ValuationSubring.IsPlaceOver.smul_algEquiv`); and a place
over a prime of an extension field `L` is centred at the prime of `K` below it
(`ValuationSubring.IsPlaceOver.isCenteredAt_under`).

What is *not* in this file: the transitivity of the Galois action on the places above
`v` is already in the library for the algebraic closure
(`TauCeti.GaloisRep.exists_smul_eq_of_isCenteredAt`), and the `efg` formula for finite
Galois extensions is `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`; the
prime induced by an embedding into a `p`-adic field, with its extension to completions and
finite adeles, is in `TauCeti/NumberTheory/NumberField/` (the `placeOfEmb` theory); the
finiteness of the ramification set (an open subgroup contains almost all inertia
groups) needs the profinite topology and open subgroups of the Galois group.

## Provenance

The definition and statements follow `New.IsPlaceOver`, `New.IsPlaceOver.unique`,
`New.IsPlaceOver.smul`, `New.FinPlace.isPlaceOver_placeOver` and
`New.exists_isPlaceOver_of_val_ne_one` in `src/Lib/ClassField/Places/ValuationSubrings.lean`
and `src/Lib/ClassField/Places/GaloisDefs.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
restated with Tau Ceti's centred valuation subrings (`ValuationSubring.IsCenteredAt`)
in place of the file's own `FinPlace` type.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ValuationSubring

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω)
  {v w : HeightOneSpectrum (𝓞 K)}

/-- An integer of `K` maps into every valuation subring of `Ω`. -/
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω (x : K) ∈ A := by
  -- The image of an integer is integral over `ℤ`, and a valuation subring is integrally closed.
  have hb : IsIntegral ℤ (algebraMap K Ω (x : K)) :=
    x.prop.algebraMap
  exact Subring.isIntegrallyClosed_iff.mp inferInstance hb.tower_top

/-- **A place of `Ω` above a prime of `K`.** The valuation subring `A` of `Ω` *lies over*
the finite place `v` of `K` if it is centred at `v`: an integer of `K` is a nonunit of `A`
exactly when it lies in `v`, that is `𝓞 K ∩ 𝔪_A = v`. -/
abbrev IsPlaceOver (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  A.IsCenteredAt v.asIdeal

/-- `A` lies over `v` exactly when an integer of `K` is a nonunit of `A` precisely when it
lies in `v`; the other condition of `IsCenteredAt`, that `A` contains the integers of `K`,
always holds (`ValuationSubring.algebraMap_ringOfIntegers_mem`). -/
theorem isPlaceOver_iff :
    A.IsPlaceOver v ↔
      ∀ x : 𝓞 K, algebraMap K Ω (x : K) ∈ A.nonunits ↔ x ∈ v.asIdeal := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    exact h.algebraMap_mem_nonunits_iff x
  · rw [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, ← RingOfIntegers.coe_eq_algebraMap]
    exact A.algebraMap_ringOfIntegers_mem x
  · rw [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, ← RingOfIntegers.coe_eq_algebraMap]
    exact h x

/-- **A place of `Ω` lies over at most one prime of `K`.** -/
theorem IsPlaceOver.unique (h : A.IsPlaceOver v) (h' : A.IsPlaceOver w) : v = w :=
  HeightOneSpectrum.ext (IsCenteredAt.unique h h')

/-- **A valuation subring nontrivial on `K` lies over some prime of `K`**: the centre of its
valuation on `𝓞 K` is a nonzero prime, bundled as a `HeightOneSpectrum`. -/
theorem exists_isPlaceOver [NumberField K]
    (hnt : ∃ x : K, x ≠ 0 ∧ A.valuation (algebraMap K Ω x) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), A.IsPlaceOver v := by
  have hR : ∀ b : 𝓞 K, (A.valuation.comap (algebraMap K Ω)) (algebraMap (𝓞 K) K b) ≤ 1 :=
    fun b ↦ (A.valuation_le_one_iff _).mpr (A.algebraMap_ringOfIntegers_mem b)
  have : (A.valuation.comap (algebraMap K Ω)).IsNontrivial :=
    (Valuation.isNontrivial_iff_exists_lt_one _).mpr (by simpa [Valuation.comap_apply] using hnt)
  refine ⟨Valuation.heightOneSpectrum (𝓞 K) _ hR, (A.isPlaceOver_iff).mpr fun b ↦ ?_⟩
  rw [Valuation.asIdeal_heightOneSpectrum, ValuationSubring.mem_nonunits_iff,
    Valuation.mem_centerIdeal, Valuation.comap_apply, ← RingOfIntegers.coe_eq_algebraMap]

/-- **Every prime of `K` has a place of the algebraic closure above it.** -/
theorem exists_isPlaceOver_algebraicClosure [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ A : ValuationSubring (AlgebraicClosure K), A.IsPlaceOver v := by
  obtain ⟨A, Q, _hQ, hA, hAQ⟩ := TauCeti.GaloisRep.exists_isCenteredAt_under_eq K v.asIdeal
  refine ⟨A, (A.isPlaceOver_iff).mpr fun x ↦ ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 K) (integralClosure (𝓞 K) (AlgebraicClosure K)),
    hA.algebraMap_mem_nonunits_iff, ← hAQ]
  exact (Ideal.mem_under (𝓞 K) Q).symm

section Action

/-- **Translates of a place over `v` by `K`-automorphisms of `Ω` lie over `v`.** An
automorphism of `Ω` over `K` fixes the image of `K`, so `g • A` lies over the same prime
as `A`. (`ValuationSubring.IsCenteredAt.smul` would need the trivial action of
`Ω ≃ₐ[K] Ω` on `𝓞 K`, which is not an instance.) -/
theorem IsPlaceOver.smul_algEquiv (h : A.IsPlaceOver v) (g : Ω ≃ₐ[K] Ω) :
    (g • A).IsPlaceOver v := by
  refine ((g • A).isPlaceOver_iff).mpr fun x ↦ ?_
  have key : g⁻¹ • algebraMap K Ω (x : K) = algebraMap K Ω (x : K) := by
    rw [AlgEquiv.smul_def]
    exact (g⁻¹).commutes (x : K)
  have hmem : algebraMap K Ω (x : K) ∈ (g • A).nonunits ↔
      g⁻¹ • algebraMap K Ω (x : K) ∈ A.nonunits := by
    conv_lhs => rw [← smul_inv_smul g (algebraMap K Ω (x : K))]
    exact smul_mem_nonunits_pointwise_smul_iff
  rw [hmem, key]
  exact (A.isPlaceOver_iff).mp h x

end Action

section Tower

variable {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
  {u : HeightOneSpectrum (𝓞 L)}

/-- **A place over a prime of an extension lies over the prime below it.** If `A` lies
over the prime `u` of `L`, then `A` is centred at the prime of `𝓞 K` below `u`. -/
theorem IsPlaceOver.isCenteredAt_under (h : A.IsPlaceOver u) :
    A.IsCenteredAt (u.asIdeal.under (𝓞 K)) := by
  -- The integers of `K` reach `Ω` through those of `L`.
  have : IsScalarTower (𝓞 K) (𝓞 L) Ω := .of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L Ω, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, ← IsScalarTower.algebraMap_apply K L Ω,
      ← IsScalarTower.algebraMap_apply (𝓞 K) K Ω]
  exact
    { algebraMap_mem b := by
        rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) Ω]
        exact h.algebraMap_mem _
      algebraMap_mem_nonunits_iff b := by
        rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) Ω, h.algebraMap_mem_nonunits_iff,
          Ideal.mem_under] }

end Tower

end ValuationSubring
