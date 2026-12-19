/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Descent.Saturation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Effective descent along finite faithfully flat morphisms

An open contains a largest stable open whenever the projection of the descent relation is
closed. For a finite base change, the orbit of each point is finite. If the orbits admit affine
neighborhoods and the scheme is locally Noetherian, these largest stable opens are quasi-affine
and cover the scheme. Effective quasi-affine descent then gives a model over the base.

The stable interior, finite orbit neighborhoods and effectivity argument follow the
quasi-affine variant of SGA 1, Exposé VIII, Corollary 7.6. Here local Noetherianity
ensures that the stable opens inside the affine neighborhoods are quasi-compact.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

local notation "r" => pullback.snd p (X.hom ≫ p)

/-- The open of points whose whole descent orbit lies in `U`, for a closed source projection. -/
def stableInterior (hr : IsClosedMap r) (U : X.left.Opens) : X.left.Opens :=
  ⟨Set.kernImage r (D.act ⁻¹' (U : Set X.left)),
    (isClosedMap_iff_kernImage.mp hr) (U.isOpen.preimage D.act.continuous)⟩

/-- Membership in the stable interior is equivalent to membership of every orbit point. -/
theorem mem_stableInterior_iff (hr : IsClosedMap r) (U : X.left.Opens) (x : X.left) :
    x ∈ D.stableInterior hr U ↔ ∀ z, r z = x → D.act z ∈ U :=
  Iff.rfl

/-- The stable interior is contained in the original open. -/
theorem stableInterior_le (hr : IsClosedMap r) (U : X.left.Opens) :
    D.stableInterior hr U ≤ U := by
  intro x hx
  obtain ⟨z, hz, ha⟩ := D.exists_orbit_arrow_refl x
  exact ha ▸ (D.mem_stableInterior_iff hr U x).mp hx z hz

/-- The stable interior is stable under the descent action. -/
theorem isStable_stableInterior (hr : IsClosedMap r) (U : X.left.Opens) :
    D.IsStable (D.stableInterior hr U) := by
  refine isStable_of_forall_mem fun z hz ↦ (D.mem_stableInterior_iff hr U (D.act z)).mpr ?_
  intro w hw
  obtain ⟨v, hv, ha⟩ := D.exists_orbit_arrow_trans z w hw
  exact ha ▸ (D.mem_stableInterior_iff hr U (r z)).mp hz v hv

/-- A stable open lies in the stable interior precisely when it lies in the original open. -/
theorem IsStable.le_stableInterior_iff {D : DescentDatum p X} {V U : X.left.Opens}
    (hV : D.IsStable V) (hr : IsClosedMap r) :
    V ≤ D.stableInterior hr U ↔ V ≤ U := by
  refine ⟨fun h ↦ h.trans (D.stableInterior_le hr U), fun h x hx ↦
    (D.mem_stableInterior_iff hr U x).mpr fun z hz ↦ h ?_⟩
  exact (isStable_iff.mp hV z).mpr (hz ▸ hx)

/-- For a finite base change, finite subsets in a common fibre having affine neighborhoods
give a stable quasi-affine neighborhood of every point of a locally Noetherian scheme. -/
theorem exists_isStable_isQuasiAffine_mem_of_isFinite [IsFinite p] [IsLocallyNoetherian X.left]
    (haff : ∀ (x : S) (s : Set X.left), s.Finite → s ⊆ (X.hom ≫ p) ⁻¹' {x} →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ s ⊆ U)
    (x : X.left) :
    ∃ U : X.left.Opens, x ∈ U ∧ D.IsStable U ∧ U.toScheme.IsQuasiAffine := by
  let orbit := D.act '' (r ⁻¹' ({x} : Set X.left))
  have hfin : orbit.Finite := ((r).finite_preimage_singleton x).image _
  have hfibre : orbit ⊆ (X.hom ≫ p) ⁻¹' {((X.hom ≫ p) x)} := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
    rw [← Scheme.Hom.comp_apply, D.act_comp_hom_comp, Scheme.Hom.comp_apply, hz]
  obtain ⟨U, hU, hsub⟩ := haff _ _ hfin hfibre
  let V := D.stableInterior (r).isClosedMap U
  have hVU : V ≤ U := D.stableInterior_le _ _
  have : NoetherianSpace (U : Set X.left) :=
    TauCeti.AlgebraicGeometry.noetherianSpace_of_isCompact hU.isCompact
  have : NoetherianSpace (V : Set X.left) :=
    (Topology.IsEmbedding.inclusion hVU).isInducing.noetherianSpace
  have : CompactSpace V.toScheme := inferInstanceAs (CompactSpace (V : Set X.left))
  have : IsAffine U.toScheme := hU
  exact ⟨V, (D.mem_stableInterior_iff _ _ x).mpr fun z hz ↦ hsub ⟨z, hz, rfl⟩,
    D.isStable_stableInterior _ _, Scheme.IsQuasiAffine.of_isImmersion (X.left.homOfLE hVU)⟩

/-- A finite faithfully flat descent datum over an affine base is effective if the given scheme
is locally Noetherian and finite sets in fibres have affine neighborhoods. -/
theorem exists_baseChange_hom_isIso_of_isFinite [IsAffine S] [IsFinite p] [Flat p] [Surjective p]
    [IsLocallyNoetherian X.left]
    (haff : ∀ (x : S) (s : Set X.left), s.Finite → s ⊆ (X.hom ≫ p) ⁻¹' {x} →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ s ⊆ U) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  have : IsAffine S' := isAffine_of_isAffineHom p
  choose U hx hs hqa using D.exists_isStable_isQuasiAffine_mem_of_isFinite haff
  let (x : X.left) : (U x).toScheme.IsQuasiAffine := hqa x
  exact D.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine U
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩) hs

end TauCeti.DescentDatum
