/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Norm
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.RepresentationTheory.Continuous.BrauerNesbitt
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Representations attached to a system of polynomials along most Frobenii

Let `F` be a field, `G_F = Field.absoluteGaloisGroup F`, `K` a topological field and
`P : HeightOneSpectrum (𝓞 F) → K[X]` a system of polynomials indexed by the finite places of `F`.
A finite-dimensional continuous representation `ρ` of a topological monoid `H`, read in `G_F`
through a map `j : H → G_F`, is *attached* to `P` if it is semisimple, `j` is open, and for every
neighborhood `U` of `0` in `K`, for most Frobenius data `(w, Q, s)` (the filter
`TauCeti.GaloisRep.mostFrobenii F`), every `x : H` with `j x = s` and every `i`, the `i`-th
coefficient of `det (X - ρ x) - P w` lies in `U`. Over a normed field this is the source's
condition: for every `η > 0`, along most Frobenii the coefficient sup norm
`(det (X - ρ x) - P w).supNorm` is at most `η` (`TauCeti.ContinuousRep.isAttached_iff_supNorm_le`).

This replaces *the characteristic polynomial of a geometric Frobenius at `w` is `P w` for almost
all `w`*: attachment along most Frobenii determines the characteristic polynomials, hence the
traces, of `ρ` at every point where most Frobenii is a proper filter, when `K` is a Hausdorff
topological ring and `M` carries the module topology.

## Main definitions

* `TauCeti.ContinuousRep.IsAttached ρ P j`: `ρ`, read through `j`, is attached to `P`.

## Main results

* `TauCeti.ContinuousRep.isAttached_iff_supNorm_le`: over a normed field, attachment is the
  uniform `η`-bound on the coefficient sup norm.
* `TauCeti.ContinuousRep.IsAttached.congr`: attachment only depends on `P` along most Frobenii.
* `TauCeti.ContinuousRep.isAttached_congr_of_eqOn_compl`: changing `P` at a set of places avoided
  by most Frobenius data does not change the attached representations.
* `TauCeti.ContinuousRep.IsAttached.of_eventually_charpoly_eq`: exact agreement of characteristic
  polynomials along most Frobenii gives attachment.
* `TauCeti.ContinuousRep.IsAttached.isOpen_subgroup`: the domain subgroup of a representation
  attached along `S.subtype` is open in `G_F`.
* `TauCeti.ContinuousRep.IsAttached.finrank_eq`: if `K` is `T1`, `mostFrobeniiAt F (j x)` is
  proper, and along it `P` is eventually monic of degree `n`, then `Module.finrank K M = n`.
* `TauCeti.ContinuousRep.IsAttached.eventually_coeff_mem_mostFrobeniiAt`: the fiberwise
  approximation along most Frobenii at any `g`, in the form taken by the lemmas of
  `TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly`.
* `TauCeti.ContinuousRep.IsAttached.tendsto_charpoly_coeff`: the `i`-th coefficient of `P w`
  tends to that of `det (X - ρ x)` along most Frobenii at `j x`.
* `TauCeti.ContinuousRep.IsAttached.charpoly_eq_of_tendsto`: if the coefficients of `P y.place`
  converge along `mostFrobeniiAt F (j x)` to those of `Q : K[X]`, then `(ρ x).charpoly = Q`.
* `TauCeti.ContinuousRep.IsAttached.charpoly_eq`: two representations attached to `P` have the
  same characteristic polynomial at `x`, `x'` with `j x = j' x'`, if most Frobenii at `j x` is
  proper, `K` is a Hausdorff topological ring and `M`, `N` carry the module topology.
* `TauCeti.ContinuousRep.IsAttached.trace_eq`, `TauCeti.ContinuousRep.IsAttached.det_eq`:
  under the same hypotheses, the traces and determinants agree.
* `TauCeti.ContinuousRep.Iso.isAttached_iff`: attachment is invariant under continuous
  equivariant isomorphisms.
* `TauCeti.ContinuousRep.IsAttached.isAttached_iff_nonempty_iso`: if one representation is
  attached, the other is attached exactly if it is isomorphic to the first, under the
  hypotheses of `TauCeti.ContinuousRep.IsAttached.nonempty_iso`.
* `TauCeti.ContinuousRep.IsAttached.nonempty_iso`: two representations attached to the same system
  through the same map are continuously isomorphic over a Hausdorff topological field, if the
  representation spaces have their module topologies and most Frobenii is proper at every point
  in the image of the map.

## Implementation notes

The source fixes an algebraic closure `L` of `ℚ_ℓ`, a field isomorphism `ι : ℂ ≃ L` and a complex
polynomial system `Q`; here the system is already valued in `K[X]`: to recover the source, take
`K = L` and `P w = (Q w).map ι.toRingHom`. Semisimplicity is
`Representation.IsSemisimpleRepresentation`; the source instead asks that the trace pairing
`(a, b) ↦ tr (a b)` be non-degenerate on the `K`-linear span of the image of `ρ`, which is
equivalent in characteristic zero. For `[NumberField F]`, most Frobenii at every point is proper
(`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`, in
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
basis-free `TauCeti.ContinuousRep` over any topological field, with Mathlib's semisimplicity.
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep

open GaloisRep

section Topological

variable {F H H' K M N : Type*} [Field F] [Monoid H] [TopologicalSpace H] [Monoid H']
  [TopologicalSpace H'] [Field K] [TopologicalSpace K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]

/-- The continuous representation `ρ` of `H`, read in `G_F` through `j`, is **attached** to the
system `P` of polynomials indexed by the finite places of `F`: `ρ` is semisimple, `j` is open, and
for every neighborhood `U` of `0`, for most Frobenius data `y`, every `x : H` with `j x = y.frob`
and every `i`, the `i`-th coefficient of `det (X - ρ x) - P y.place` lies in `U`. -/
structure IsAttached (ρ : ContinuousRep H K M) (P : HeightOneSpectrum (𝓞 F) → K[X])
    (j : H → Field.absoluteGaloisGroup F) : Prop where
  /-- The representation is semisimple. -/
  isSemisimple : ρ.toRepresentation.IsSemisimpleRepresentation
  /-- The map to the Galois group is open. -/
  isOpenMap : IsOpenMap j
  /-- Along most Frobenii, the characteristic polynomials approach `P` uniformly in the
  coefficient index. -/
  eventually_coeff_mem ⦃U : Set K⦄ (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      ∀ i : ℕ, ((ρ x).charpoly - P y.place).coeff i ∈ U

variable {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
  {P P' : HeightOneSpectrum (𝓞 F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}

/-- Unfolding `TauCeti.ContinuousRep.IsAttached` into its three conditions. -/
theorem isAttached_iff : ρ.IsAttached P j ↔ ρ.toRepresentation.IsSemisimpleRepresentation ∧
    IsOpenMap j ∧ ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ x : H, j x = y.frob → ∀ i : ℕ, ((ρ x).charpoly - P y.place).coeff i ∈ U :=
  ⟨fun h ↦ ⟨h.isSemisimple, h.isOpenMap, fun _ hU ↦ h.eventually_coeff_mem hU⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun _ hU ↦ h₃ _ hU⟩⟩

/-- Attachment along the same map is invariant under continuous equivariant isomorphisms of
finite-dimensional representations. -/
theorem Iso.isAttached_iff {τ : ContinuousRep H K N} (e : Iso ρ τ) :
    ρ.IsAttached P j ↔ τ.IsAttached P j := by
  simp only [ContinuousRep.isAttached_iff, e.toRepresentationEquiv.isSemisimpleRepresentation_iff,
    e.charpoly_apply_eq]

namespace IsAttached

/-- Attachment only depends on the system `P` along most Frobenii. -/
theorem congr (h : ρ.IsAttached P j)
    (hP : (fun y : FrobeniusDatum F ↦ P y.place) =ᶠ[mostFrobenii F] fun y ↦ P' y.place) :
    ρ.IsAttached P' j where
  isSemisimple := h.isSemisimple
  isOpenMap := h.isOpenMap
  eventually_coeff_mem _ hU := by
    filter_upwards [h.eventually_coeff_mem hU, hP] with y hy hPy
    simpa only [← hPy] using hy

/-- A semisimple representation, read through an open `j`, whose characteristic polynomials
equal `P` exactly along most Frobenii is attached to `P`. -/
theorem of_eventually_charpoly_eq (hs : ρ.toRepresentation.IsSemisimpleRepresentation)
    (hj : IsOpenMap j)
    (h : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      (ρ x).charpoly = P y.place) :
    ρ.IsAttached P j where
  isSemisimple := hs
  isOpenMap := hj
  eventually_coeff_mem _ hU :=
    h.mono fun y hy x hx i ↦ by
      simpa only [hy x hx, sub_self, Polynomial.coeff_zero] using mem_of_mem_nhds hU

/-- If a continuous representation on a subgroup `S ≤ G_F` is attached along `S.subtype`, then `S`
is an open subgroup of `G_F`. -/
theorem isOpen_subgroup {S : Subgroup (Field.absoluteGaloisGroup F)}
    {ρ : ContinuousRep S K M} (hρ : ρ.IsAttached P S.subtype) :
    IsOpen (S : Set (Field.absoluteGaloisGroup F)) := by
  simpa only [Subgroup.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] using
    hρ.isOpenMap.isOpen_range

end IsAttached

/-- Attachment only depends on the system `P` along most Frobenii. -/
theorem isAttached_congr
    (hP : (fun y : FrobeniusDatum F ↦ P y.place) =ᶠ[mostFrobenii F] fun y ↦ P' y.place) :
    ρ.IsAttached P j ↔ ρ.IsAttached P' j :=
  ⟨(·.congr hP), (·.congr hP.symm)⟩

/-- Two systems that agree outside a set `W` of places have the same attached representations, if
most Frobenius data have places outside `W`. -/
theorem isAttached_congr_of_eqOn_compl {W : Set (HeightOneSpectrum (𝓞 F))}
    (hW : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, y.place ∉ W) (hP : Set.EqOn P P' Wᶜ) :
    ρ.IsAttached P j ↔ ρ.IsAttached P' j :=
  isAttached_congr (hW.mono fun _ hy ↦ hP hy)

namespace IsAttached

/-- Fiberwise approximation along most Frobenii at any `g`: for each neighborhood `U` of `0`,
eventually every `i`-th coefficient of `det (X - ρ z) - P w` with `j z = s` lies in `U`. This is
the hypothesis of `TauCeti.ContinuousRep.tendsto_charpoly_coeff_mostFrobeniiAt` and
`TauCeti.ContinuousRep.charpoly_eq_of_mostFrobeniiAt_approx`. -/
theorem eventually_coeff_mem_mostFrobeniiAt (h : ρ.IsAttached P j)
    (g : Field.absoluteGaloisGroup F) (i : ℕ) {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F g, ∀ z : H, j z = y.frob →
      ((ρ z).charpoly - P y.place).coeff i ∈ U :=
  mostFrobeniiAt_le_mostFrobenii g <|
    (h.eventually_coeff_mem hU).mono fun _ hy z hz ↦ hy z hz i

/-- If `ρ`, read through `j`, is attached to `P`, `K` is `T1`, `mostFrobeniiAt F (j x)` is proper,
and along `mostFrobeniiAt F (j x)` the polynomials `P y.place` are eventually monic of degree `n`,
then `Module.finrank K M = n`. -/
theorem finrank_eq [T1Space K] (h : ρ.IsAttached P j) {x : H} [NeBot (mostFrobeniiAt F (j x))]
    {n : ℕ} (hmon : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      (P y.place).Monic ∧ (P y.place).natDegree = n) :
    Module.finrank K M = n := by
  have hU : ({(1 : K), -1}ᶜ : Set K) ∈ 𝓝 (0 : K) :=
    (isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds (by
      simp [Set.mem_compl_iff, zero_ne_one])
  have h_range : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x), y.frob ∈ Set.range j :=
    tendsto_frob_mostFrobeniiAt (j x) (h.isOpenMap.isOpen_range.mem_nhds ⟨x, rfl⟩)
  obtain ⟨y, ⟨z, hz⟩, ⟨hPm, hPd⟩, hy⟩ :=
    (h_range.and (hmon.and (mostFrobeniiAt_le_mostFrobenii (j x)
      (h.eventually_coeff_mem hU)))).exists
  rw [← (ρ z).charpoly_natDegree, ← hPd]
  exact (ρ z).charpoly_monic.natDegree_eq_of_coeff_sub_ne hPm
    (fun hc ↦ hy z hz _ (.inl hc)) (fun hc ↦ hy z hz _ (.inr hc))

variable [IsTopologicalRing K] [IsModuleTopology K M] [IsModuleTopology K N]

/-- If `ρ`, read through `j`, is attached to `P`, then for every `x : H` and every `i`, the `i`-th
coefficient of `P w` tends to the `i`-th coefficient of `det (X - ρ x)` along most Frobenii at
`j x`, for `K` a topological ring and `M` with the module topology. This is
`TauCeti.ContinuousRep.tendsto_charpoly_coeff_mostFrobeniiAt` for an attached representation. -/
theorem tendsto_charpoly_coeff (h : ρ.IsAttached P j) (x : H) (i : ℕ) :
    Tendsto (fun y : FrobeniusDatum F ↦ (P y.place).coeff i) (mostFrobeniiAt F (j x))
      (𝓝 ((ρ x).charpoly.coeff i)) :=
  ρ.tendsto_charpoly_coeff_mostFrobeniiAt (j := j) (x := x)
    (fun _ hs ↦ h.isOpenMap.image_mem_nhds hs) (P := fun y ↦ P y.place) i
    fun _ hU ↦ h.eventually_coeff_mem_mostFrobeniiAt (j x) i hU

variable [T2Space K]

/-- If `ρ`, read through `j`, is attached to `P`, `K` is a Hausdorff topological field, `M` carries
the module topology, `mostFrobeniiAt F (j x)` is proper, and every coefficient `(P y.place).coeff i`
tends to `Q.coeff i` along `mostFrobeniiAt F (j x)`, then `(ρ x).charpoly = Q`. -/
theorem charpoly_eq_of_tendsto (hρ : ρ.IsAttached P j) {x : H} [NeBot (mostFrobeniiAt F (j x))]
    {Q : K[X]} (hQ : ∀ i : ℕ, Tendsto (fun y : FrobeniusDatum F ↦ (P y.place).coeff i)
      (mostFrobeniiAt F (j x)) (𝓝 (Q.coeff i))) :
    (ρ x).charpoly = Q := by
  ext i
  exact tendsto_nhds_unique (hρ.tendsto_charpoly_coeff x i) (hQ i)

/-- Two representations attached to the same system `P`, through `j` and `j'`, have the same
characteristic polynomial at `x` and `x'` whenever `j x = j' x'` and most Frobenii at `j x` is a
proper filter, for `K` a Hausdorff topological ring and `M`, `N` with the module topology. -/
theorem charpoly_eq (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P j') {x : H} {x' : H'}
    [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x') :
    (ρ x).charpoly = (σ x').charpoly :=
  hρ.charpoly_eq_of_tendsto fun i ↦ hxx' ▸ hσ.tendsto_charpoly_coeff x' i

/-- Two representations attached to the same system `P`, through `j` and `j'`, have the same trace
at `x` and `x'` whenever `j x = j' x'` and most Frobenii at `j x` is a proper filter, for `K` a
Hausdorff topological ring and `M`, `N` with the module topology. -/
theorem trace_eq (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P j') {x : H} {x' : H'}
    [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x') :
    LinearMap.trace K M (ρ x) = LinearMap.trace K N (σ x') :=
  LinearMap.trace_eq_of_charpoly_eq (hρ.charpoly_eq hσ hxx')

/-- Two representations over a Hausdorff topological field, with the module topology on their
carriers, have the same determinant at elements with identical Galois images if they are attached
to the same system and most Frobenii at that image form a proper filter. -/
theorem det_eq (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P j') {x : H} {x' : H'}
    [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x') : (ρ x).det = (σ x').det :=
  LinearMap.det_eq_of_charpoly_eq (hρ.charpoly_eq hσ hxx')

/-- Two finite-dimensional continuous representations attached to the same system through the same
map are continuously isomorphic if most Frobenii is proper at every point in the image of the map.
The coefficient field is Hausdorff and the representation spaces have their module topologies. -/
theorem nonempty_iso {τ : ContinuousRep H K N} (hρ : ρ.IsAttached P j) (hτ : τ.IsAttached P j)
    (hproper : ∀ x : H, NeBot (mostFrobeniiAt F (j x))) : Nonempty (Iso ρ τ) := by
  have := hρ.isSemisimple
  have := hτ.isSemisimple
  refine ρ.nonempty_iso_of_charpoly_eq τ fun x ↦ ?_
  have := hproper x
  exact hρ.charpoly_eq hτ (x := x) (x' := x) rfl

/-- If one finite-dimensional continuous representation is attached, another is attached to the
same system through the same map exactly if it is continuously isomorphic to the first. The
coefficient field is Hausdorff and topological, the representation spaces have their module
topologies, and most Frobenii is proper at every point in the image of the map. -/
theorem isAttached_iff_nonempty_iso {τ : ContinuousRep H K N} (hρ : ρ.IsAttached P j)
    (hproper : ∀ x : H, NeBot (mostFrobeniiAt F (j x))) :
    τ.IsAttached P j ↔ Nonempty (Iso τ ρ) :=
  ⟨fun hτ ↦ hτ.nonempty_iso hρ hproper, fun ⟨e⟩ ↦ e.isAttached_iff.mpr hρ⟩

end IsAttached

end Topological

section Normed

variable {F H K M : Type*} [Field F] [Monoid H] [TopologicalSpace H] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  {ρ : ContinuousRep H K M} {P : HeightOneSpectrum (𝓞 F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F}

/-- Over a normed field, `ρ` is attached to `P` through `j` if and only if it is semisimple, `j` is
open, and for every `η > 0`, for most Frobenius data `y` and every `x : H` with `j x = y.frob`,
the coefficient sup norm of `det (X - ρ x) - P y.place` is at most `η`. -/
theorem isAttached_iff_supNorm_le : ρ.IsAttached P j ↔
    ρ.toRepresentation.IsSemisimpleRepresentation ∧ IsOpenMap j ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
        ∀ x : H, j x = y.frob → ((ρ x).charpoly - P y.place).supNorm ≤ η := by
  refine isAttached_iff.trans <| and_congr_right' <| and_congr_right' ?_
  rw [Metric.nhds_basis_closedBall.forall_iff fun U V hUV h ↦
    h.mono fun y hy x hx i ↦ hUV (hy x hx i)]
  simp only [mem_closedBall_zero_iff, Polynomial.supNorm_le_iff]

end Normed

end TauCeti.ContinuousRep
