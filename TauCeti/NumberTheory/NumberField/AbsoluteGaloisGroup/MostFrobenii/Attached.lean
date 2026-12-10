/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Representations attached to a system of polynomials along most Frobenii

Let `F` be a field, `G_F = Field.absoluteGaloisGroup F`, `K` a normed field and
`P : HeightOneSpectrum (𝓞 F) → K[X]` a system of polynomials indexed by the finite places of `F`.
A finite-dimensional continuous representation `ρ` of a topological monoid `H`, read in `G_F`
through a map `j : H → G_F`, is *attached* to `P` if it is semisimple, `j` is open, and for every
`η > 0`, for most Frobenius data `(w, Q, s)` (the filter `TauCeti.GaloisRep.mostFrobenii F`) and
every `x : H` with `j x = s`, every coefficient of `det (X - ρ x) - P w` has norm at most `η`.

This replaces "the characteristic polynomial of a geometric Frobenius at `w` is `P w` for almost
all `w`": attachment along most Frobenii determines the characteristic polynomials, hence the
traces, of `ρ` at every point where most Frobenii is a proper filter.

## Main definitions

* `TauCeti.ContinuousRep.IsAttached ρ P j`: `ρ`, read through `j`, is attached to `P`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.tendsto_charpoly_coeff`: the `i`-th coefficient of `P w`
  tends to that of `det (X - ρ x)` along most Frobenii at `j x`.
* `TauCeti.ContinuousRep.IsAttached.charpoly_eq`: two representations attached to `P` have the
  same characteristic polynomial at `x`, `x'` with `j x = j' x'`, if most Frobenii at `j x` is
  proper.
* `TauCeti.ContinuousRep.IsAttached.trace_eq`: under the same hypotheses, the traces agree.

## Implementation notes

The source fixes an isomorphism `ι : ℂ ≃ ℚ̄_ℓ` and complex polynomials `P w`; here the system is
already valued in `K[X]` (apply `Polynomial.map ι` to recover it), and `K` is any normed field.
Semisimplicity is `Representation.IsSemisimpleRepresentation`; the source uses non-degeneracy of
the trace form, which is equivalent in characteristic zero. For `[NumberField F]`, most Frobenii
at every point is proper (`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`, in
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density`), so once that module
is imported the `NeBot` hypotheses of the consumers are discharged by instance search. For a
representation of `G_F` itself, take `H = G_F` and `j = id`.

## References

* R. Taylor, *Galois representations*, Ann. Fac. Sci. Toulouse Math. (6) **13** (2004), §1.
* L. Clozel, M. Harris, R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l Galois
  representations*, Publ. Math. IHÉS **108** (2008), §3.

## Provenance

The predicate and its two consequences follow `New.GaloisRep.Attached`,
`New.GaloisRep.Attached.tendsto_charpoly_coeff` and `New.GaloisRep.Attached.trace_eq`
(`src/Lib/GaloisRep/Main/AttachedRepresentations.lean`) in grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted, not copied**: it is stated for Tau Ceti's
basis-free `TauCeti.ContinuousRep` over any normed field, with Mathlib's semisimplicity, and the
consequences are derived from `TauCeti.ContinuousRep.charpoly_eq_of_mostFrobeniiAt_approx`.
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep

open GaloisRep

variable {F H H' K M N : Type*} [Field F] [Monoid H] [TopologicalSpace H] [Monoid H']
  [TopologicalSpace H'] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M] [IsModuleTopology K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N] [IsModuleTopology K N]

/-- The continuous representation `ρ` of `H`, read in `G_F` through `j`, is **attached** to the
system `P` of polynomials indexed by the finite places of `F`: `ρ` is semisimple, `j` is open, and
for every `η > 0`, for most Frobenius data `y` and every `x : H` with `j x = y.frob`, every
coefficient of `det (X - ρ x) - P y.place` has norm at most `η`. -/
structure IsAttached (ρ : ContinuousRep H K M) (P : HeightOneSpectrum (𝓞 F) → K[X])
    (j : H → Field.absoluteGaloisGroup F) : Prop where
  /-- The representation is semisimple. -/
  isSemisimple : ρ.toRepresentation.IsSemisimpleRepresentation
  /-- The map to the Galois group is open. -/
  isOpenMap : IsOpenMap j
  /-- Along most Frobenii, the characteristic polynomials approach `P` uniformly in the
  coefficient index. -/
  eventually_norm_coeff_le ⦃η : ℝ⦄ (hη : 0 < η) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      ∀ i : ℕ, ‖((ρ x).charpoly - P y.place).coeff i‖ ≤ η

namespace IsAttached

variable {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N} {P : HeightOneSpectrum (𝓞 F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}

omit [IsModuleTopology K M] in
/-- Fiberwise approximation along most Frobenii at any `g`: for each neighborhood `U` of `0`,
eventually every `i`-th coefficient of `det (X - ρ z) - P w` with `j z = s` lies in `U`. -/
private theorem eventually_coeff_mem (h : ρ.IsAttached P j) (g : Field.absoluteGaloisGroup F)
    (i : ℕ) {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F g, ∀ z : H, j z = y.frob →
      ((ρ z).charpoly - P y.place).coeff i ∈ U := by
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [mostFrobeniiAt_le_mostFrobenii g (h.eventually_norm_coeff_le (half_pos hη))]
    with y hy z hz
  exact hηU (mem_ball_zero_iff.mpr ((hy z hz i).trans_lt (half_lt_self hη)))

/-- If `ρ`, read through `j`, is attached to `P`, then for every `x : H` and every `i`, the `i`-th
coefficient of `P w` tends to the `i`-th coefficient of `det (X - ρ x)` along most Frobenii at
`j x`. This is `TauCeti.ContinuousRep.tendsto_charpoly_coeff_mostFrobeniiAt` for an attached
representation. -/
theorem tendsto_charpoly_coeff (h : ρ.IsAttached P j) (x : H) (i : ℕ) :
    Tendsto (fun y : FrobeniusDatum F ↦ (P y.place).coeff i) (mostFrobeniiAt F (j x))
      (𝓝 ((ρ x).charpoly.coeff i)) :=
  ρ.tendsto_charpoly_coeff_mostFrobeniiAt (j := j) (x := x)
    (fun _ hs ↦ h.isOpenMap.image_mem_nhds hs) (P := fun y ↦ P y.place) i
    fun _ hU ↦ h.eventually_coeff_mem (j x) i hU

/-- Two representations attached to the same system `P`, through `j` and `j'`, have the same
characteristic polynomial at `x` and `x'` whenever `j x = j' x'` and most Frobenii at `j x` is a
proper filter. -/
theorem charpoly_eq (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P j') {x : H} {x' : H'}
    [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x') :
    (ρ x).charpoly = (σ x').charpoly :=
  ρ.charpoly_eq_of_mostFrobeniiAt_approx σ (j := j) (j' := j') (x := x) (x' := x')
    (fun _ hs ↦ hρ.isOpenMap.image_mem_nhds hs) (fun _ hs ↦ hσ.isOpenMap.image_mem_nhds hs)
    (P := fun y ↦ P y.place)
    (fun i _ hU ↦ hρ.eventually_coeff_mem (j x) i hU)
    (fun i _ hU ↦ hσ.eventually_coeff_mem (j' x') i hU) hxx'

/-- Two representations attached to the same system `P`, through `j` and `j'`, have the same trace
at `x` and `x'` whenever `j x = j' x'` and most Frobenii at `j x` is a proper filter. -/
theorem trace_eq (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P j') {x : H} {x' : H'}
    [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x') :
    LinearMap.trace K M (ρ x) = LinearMap.trace K N (σ x') := by
  rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, LinearMap.trace_eq_neg_charpoly_nextCoeff,
    hρ.charpoly_eq hσ hxx']

end IsAttached

end TauCeti.ContinuousRep
