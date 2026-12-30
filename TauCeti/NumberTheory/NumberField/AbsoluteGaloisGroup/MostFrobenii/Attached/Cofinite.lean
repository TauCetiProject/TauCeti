/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Comparing attachment at almost all places with attachment along most Frobenii

A finite-dimensional continuous semisimple representation is attached to a polynomial system at
almost all places if it is unramified and its geometric Frobenius characteristic polynomials
agree with the system at all but finitely many places of prime norm.

Such a representation is attached along most Frobenii. Over a number field and a Hausdorff
topological coefficient field, suppose that two finite-dimensional continuous representations
carry their module topologies and one is attached at almost all places. The other is attached
along most Frobenii exactly if the representations are continuously isomorphic.
`Iso.isUnramifiedAt_and_frob_charpoly_eq_iff` transfers the local conditions at each place, so
the same finite exceptional set works for either representation.

## Main definitions

* `TauCeti.ContinuousRep.IsAttachedAtAlmostAllPlaces`: semisimplicity, unramifiedness and exact
  agreement of geometric Frobenius characteristic polynomials outside a finite set of places of
  prime norm.

## Main results

* `TauCeti.ContinuousRep.IsAttachedAtAlmostAllPlaces.isAttached`: exact attachment of a
  finite-dimensional continuous representation implies attachment along most Frobenii.
* `TauCeti.ContinuousRep.Iso.isUnramifiedAt_and_frob_charpoly_eq_iff`: unramifiedness and
  agreement with the polynomial system at a fixed place are invariant under continuous
  equivariant isomorphisms of finite-dimensional representations.
* `TauCeti.ContinuousRep.Iso.isAttachedAtAlmostAllPlaces_iff`: attachment at almost all places
  is invariant under continuous equivariant isomorphisms of finite-dimensional representations.
* `TauCeti.ContinuousRep.IsAttachedAtAlmostAllPlaces.isAttached_iff_nonempty_iso`: if one
  finite-dimensional continuous representation of the Galois group of a number field is
  attached at almost all places, another is attached along most Frobenii exactly if it is
  continuously isomorphic to the first, over a Hausdorff topological coefficient field and for
  representations with the module topology.

## References

* R. Taylor, *Galois representations*, Ann. Fac. Sci. Toulouse Math. (6) **13** (2004), §1,
  for the use of Frobenius characteristic polynomials to specify a Galois representation.
-/

public section

open Filter IsDedekindDomain NumberField Topology
open scoped Polynomial

namespace TauCeti.ContinuousRep

open GaloisRep

variable {F K M N : Type*} [Field F] [Field K]
  [AddCommGroup M] [Module K M] [TopologicalSpace M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N] [TopologicalSpace N] [FiniteDimensional K N]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
  {σ : ContinuousRep (Field.absoluteGaloisGroup F) K N}
  {P P' : HeightOneSpectrum (𝓞 F) → K[X]}

/-- A finite-dimensional continuous representation `ρ` is attached to `P` at almost all places
if it is semisimple and, at all but finitely many finite places of prime norm, it is unramified
and has the prescribed characteristic polynomial at every geometric Frobenius element. -/
structure IsAttachedAtAlmostAllPlaces (ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M)
    (P : HeightOneSpectrum (𝓞 F) → K[X]) : Prop where
  /-- The representation is semisimple. -/
  isSemisimple : ρ.toRepresentation.IsSemisimpleRepresentation
  /-- At almost all prime-norm places, inertia acts trivially and the Frobenius polynomials
  agree with the system. -/
  eventually_unramified_charpoly_eq :
    ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite, (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime →
      ρ.IsUnramifiedAt w ∧ ∀ y : FrobeniusDatum F, y.place = w → (ρ y.frob).charpoly = P w

/-- Attachment at almost all places is semisimplicity together with unramifiedness and exact
agreement with `P` for all but finitely many places of prime norm. -/
theorem isAttachedAtAlmostAllPlaces_iff :
    ρ.IsAttachedAtAlmostAllPlaces P ↔ ρ.toRepresentation.IsSemisimpleRepresentation ∧
      ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite, (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime →
        ρ.IsUnramifiedAt w ∧ ∀ y : FrobeniusDatum F, y.place = w → (ρ y.frob).charpoly = P w :=
  ⟨fun h ↦ ⟨h.isSemisimple, h.eventually_unramified_charpoly_eq⟩,
    fun ⟨hs, h⟩ ↦ ⟨hs, h⟩⟩

namespace IsAttachedAtAlmostAllPlaces

/-- Attachment at almost all places only depends on the system at almost all places of prime
norm. -/
theorem congr (h : ρ.IsAttachedAtAlmostAllPlaces P)
    (hP : ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite,
      (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime → P w = P' w) : ρ.IsAttachedAtAlmostAllPlaces P' where
  isSemisimple := h.isSemisimple
  eventually_unramified_charpoly_eq := by
    filter_upwards [h.eventually_unramified_charpoly_eq, hP] with w hw hPw hp
    simpa only [← hPw hp] using hw hp

/-- A finite-dimensional continuous representation attached at almost all places is attached
along most Frobenii. -/
theorem isAttached [TopologicalSpace K] (hρ : ρ.IsAttachedAtAlmostAllPlaces P) :
    ρ.IsAttached P id := by
  refine IsAttached.of_eventually_charpoly_eq hρ.isSemisimple IsOpenMap.id ?_
  filter_upwards [eventually_mostFrobenii hρ.eventually_unramified_charpoly_eq] with y hy x hx
  rw [id_eq] at hx
  rw [hx]
  exact (hy y.prime_natCard).2 y rfl

end IsAttachedAtAlmostAllPlaces

/-- Two systems that agree at almost all places of prime norm have the same representations
attached at almost all places. -/
theorem isAttachedAtAlmostAllPlaces_congr
    (hP : ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite,
      (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime → P w = P' w) :
    ρ.IsAttachedAtAlmostAllPlaces P ↔ ρ.IsAttachedAtAlmostAllPlaces P' :=
  ⟨(·.congr hP), (·.congr (hP.mono fun _ hw hp ↦ (hw hp).symm))⟩

/-- A continuous equivariant isomorphism preserves and reflects unramifiedness and the prescribed
Frobenius characteristic polynomials at a fixed place. In particular, the same exceptional
places work for either representation. -/
theorem Iso.isUnramifiedAt_and_frob_charpoly_eq_iff (e : Iso ρ σ) (w : HeightOneSpectrum (𝓞 F)) :
    (ρ.IsUnramifiedAt w ∧ ∀ y : FrobeniusDatum F, y.place = w → (ρ y.frob).charpoly = P w) ↔
    (σ.IsUnramifiedAt w ∧ ∀ y : FrobeniusDatum F, y.place = w → (σ y.frob).charpoly = P w) := by
  simp only [e.isUnramifiedAt_iff, e.charpoly_apply_eq]

/-- Attachment at almost all places is invariant under a continuous equivariant isomorphism of
finite-dimensional representations. -/
theorem Iso.isAttachedAtAlmostAllPlaces_iff (e : Iso ρ σ) :
    ρ.IsAttachedAtAlmostAllPlaces P ↔ σ.IsAttachedAtAlmostAllPlaces P := by
  rw [ContinuousRep.isAttachedAtAlmostAllPlaces_iff (ρ := ρ),
    ContinuousRep.isAttachedAtAlmostAllPlaces_iff (ρ := σ)]
  exact and_congr e.toRepresentationEquiv.isSemisimpleRepresentation_iff
    (Filter.eventually_congr (Eventually.of_forall fun w ↦
      imp_congr_right fun _ ↦ e.isUnramifiedAt_and_frob_charpoly_eq_iff w))

namespace IsAttachedAtAlmostAllPlaces

/-- Over a number field, if one finite-dimensional continuous representation is attached at
almost all places, another is attached along most Frobenii exactly if it is continuously
isomorphic to the first. The coefficient field is Hausdorff and the representation spaces
carry their module topologies. -/
theorem isAttached_iff_nonempty_iso [NumberField F] [TopologicalSpace K] [IsTopologicalRing K]
    [T2Space K] [IsModuleTopology K M] [IsModuleTopology K N]
    (hρ : ρ.IsAttachedAtAlmostAllPlaces P) : σ.IsAttached P id ↔ Nonempty (Iso σ ρ) :=
  hρ.isAttached.isAttached_iff_nonempty_iso fun _ ↦ inferInstance

end IsAttachedAtAlmostAllPlaces

end TauCeti.ContinuousRep
