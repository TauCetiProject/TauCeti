/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine

import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Descent.Saturation

/-!
# Effective descent along finite faithfully flat morphisms

For finite faithfully flat base change over an affine base, suppose the given scheme is locally
Noetherian and every finite subset of each fibre admits an affine neighborhood. The orbit of each
point is a finite subset of its fibre, so it has such a neighborhood. The largest stable opens
inside these neighborhoods are quasi-affine and cover the scheme. Effective quasi-affine descent
then gives a model over the base.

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

/-- When the source projection is universally closed and locally quasi-finite, finite subsets
in a common fibre having affine neighborhoods give a stable quasi-affine neighborhood of every
point of a locally Noetherian scheme. -/
theorem exists_isStable_isQuasiAffine_mem_of_universallyClosed_of_locallyQuasiFinite
    [UniversallyClosed r] [LocallyQuasiFinite r] [IsLocallyNoetherian X.left]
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
  let V := (r).fiberSubsetOpen (D.act ⁻¹ᵁ U)
  have hVU : V ≤ U := D.fiberSubsetOpen_le U
  have : IsAffine U.toScheme := hU
  have : CompactSpace V.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (X.left.homOfLE hVU)
  exact ⟨V, ((r).mem_fiberSubsetOpen _ x).mpr fun z hz ↦ hsub ⟨z, hz, rfl⟩,
    D.isStable_fiberSubsetOpen U, Scheme.IsQuasiAffine.of_isImmersion (X.left.homOfLE hVU)⟩

/-- A finite faithfully flat descent datum over an affine base is effective if the given scheme
is locally Noetherian and finite sets in fibres have affine neighborhoods. -/
theorem exists_baseChange_hom_isIso_of_isFinite [IsAffine S] [IsFinite p] [Flat p] [Surjective p]
    [IsLocallyNoetherian X.left]
    (haff : ∀ (x : S) (s : Set X.left), s.Finite → s ⊆ (X.hom ≫ p) ⁻¹' {x} →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ s ⊆ U) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  have : IsAffine S' := isAffine_of_isAffineHom p
  choose U hx hs hqa using
    D.exists_isStable_isQuasiAffine_mem_of_universallyClosed_of_locallyQuasiFinite haff
  let (x : X.left) : (U x).toScheme.IsQuasiAffine := hqa x
  exact D.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine U
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩) hs

end TauCeti.DescentDatum
