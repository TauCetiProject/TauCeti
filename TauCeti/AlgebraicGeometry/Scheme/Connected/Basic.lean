/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

/-!
# Connectedness of schemes from their global functions

A scheme whose ring of global functions is local is connected
(`AlgebraicGeometry.Scheme.connectedSpace_of_isLocalRing_Γ`): it is nonempty since the global
functions of the empty scheme form the zero ring, and a decomposition into two disjoint nonempty
open subsets would split the global functions as a product of two nonzero rings, which is not
local.

Consequently a morphism `f : X ⟶ S` is geometrically connected as soon as the global functions of
each base change `X ×_S Spec K` along a field-valued point `Spec K ⟶ S` are `K`
(`AlgebraicGeometry.GeometricallyConnected.of_forall_isIso_appTop_pullback_snd`).
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme whose ring of global functions is local is connected: it is nonempty since a local
ring is nonzero, and a decomposition into two disjoint nonempty open subsets would split the
global functions as a product of two nonzero rings. -/
theorem connectedSpace_of_isLocalRing_Γ (X : Scheme.{u}) [IsLocalRing Γ(X, ⊤)] :
    ConnectedSpace X := by
  have : Nonempty X := by
    by_contra! h
    exact not_subsingleton Γ(X, ⊤) inferInstance
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun s hs ↦ ?_⟩
  by_contra! hne
  let V : X.Opens := ⟨s, hs.isOpen⟩
  let W : X.Opens := ⟨sᶜ, hs.isClosed.isOpen_compl⟩
  have : Nonempty ↥V := hne.1.to_subtype
  have : Nonempty ↥W := (Set.nonempty_compl.mpr hne.2).to_subtype
  have hVW : V ⊓ W = ⊥ := by ext; simp [V, W]
  have hsup : V ⊔ W = ⊤ := by ext; simp [V, W]
  -- `Γ(X, 𝒪)` is the product of the nonzero rings `Γ(V, 𝒪)` and `Γ(W, 𝒪)`.
  let φ : Γ(X, ⊤) ≃+* Γ(X, V) × Γ(X, W) :=
    (X.presheaf.mapIso (eqToIso hsup).op ≪≫
      (X.sheaf.isProductOfDisjoint V W hVW).conePointUniqueUpToIso
        (CommRingCat.prodFanIsLimit _ _)).commRingCatIsoToRingEquiv
  have hadd : φ.symm (1, 0) + φ.symm (0, 1) = 1 := by
    simp [← map_add, ← Prod.one_eq_mk]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with h | h
  · exact not_isUnit_zero (Prod.isUnit_iff.mp (by simpa using h.map φ)).2
  · exact not_isUnit_zero (Prod.isUnit_iff.mp (by simpa using h.map φ)).1

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-- A morphism `f : X ⟶ S` is geometrically connected if, for every field-valued point
`y : Spec K ⟶ S`, the base change `X ×_S Spec K ⟶ Spec K` is an isomorphism on global functions:
then the global functions of `X ×_S Spec K` are `K`, a local ring, so it is connected. -/
theorem GeometricallyConnected.of_forall_isIso_appTop_pullback_snd {X S : Scheme.{u}}
    {f : X ⟶ S}
    (H : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ S), IsIso (pullback.snd f y).appTop) :
    GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  have := H K y
  let e : CommRingCat.of K ≅ Γ(pullback f y, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm ≪≫ asIso (pullback.snd f y).appTop
  have : IsLocalRing Γ(pullback f y, ⊤) := e.commRingCatIsoToRingEquiv.isLocalRing
  exact Scheme.connectedSpace_of_isLocalRing_Γ _

end AlgebraicGeometry
