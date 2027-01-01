/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.Flat.Noetherian

/-!
# Descent of local Noetherianity along flat open morphisms

Let `f : X ⟶ Y` be a flat morphism of schemes that is an open map, for instance a flat morphism
locally of finite presentation. If `X` is locally Noetherian, then every point of the image of `f`
has an affine open neighbourhood in `Y` with Noetherian ring of sections. So `Y` is locally
Noetherian as soon as such morphisms from locally Noetherian schemes cover it.

Given `x : X`, there are affine opens `W ∋ x` of `X` and `D ∋ f x` of `Y` such that `f` restricts to
a surjection `W ⟶ D`. The ring of sections over `W` is then faithfully flat over that over `D`, and
Noetherianity descends along faithfully flat ring maps (`IsNoetherianRing.of_faithfullyFlat`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_affineOpens_isNoetherianRing_of_flat`: Noetherian affine
  neighbourhoods of the points of the image.
* `TauCeti.AlgebraicGeometry.isLocallyNoetherian_of_forall_exists_flat`: descent for a covering by
  flat open morphisms.
* `AlgebraicGeometry.Scheme.Hom.isLocallyNoetherian_of_flat_of_surjective`: descent along a flat
  surjective morphism that is universally open, for instance locally of finite presentation.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Let `f : X ⟶ Y` be a flat morphism that is an open map, with `X` locally Noetherian. Every point
`f x` of its image has an affine open neighbourhood in `Y` with Noetherian ring of sections. -/
theorem Scheme.Hom.exists_affineOpens_isNoetherianRing_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [IsLocallyNoetherian X] (hf : IsOpenMap f) (x : X) :
    ∃ V : Y.affineOpens, f x ∈ (V : Y.Opens) ∧ IsNoetherianRing Γ(Y, V) := by
  -- Affine opens `V ∋ f x` and `W ∋ x` with `f(W) ⊆ V`, and a basic open `D(g) ⊆ f(W)` of `V`.
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨W, hW, hxW, hWV⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ V) hxV
  replace hWV : W ≤ f ⁻¹ᵁ V := SetLike.coe_subset_coe.1 hWV
  let O : Y.Opens := ⟨f '' (W : Set X), hf _ W.isOpen⟩
  obtain ⟨g, hgO, hxg⟩ := hV.exists_basicOpen_le (V := O) ⟨f x, x, hxW, rfl⟩ hxV
  -- The part `W'` of `W` over `D(g)` is affine and surjects onto `D(g)`.
  let W' : X.Opens := X.basicOpen (f.appLE V W hWV g)
  have hW'eq : W' = W ⊓ f ⁻¹ᵁ Y.basicOpen g := Scheme.basicOpen_appLE f W V hWV g
  have hle : W' ≤ f ⁻¹ᵁ Y.basicOpen g := hW'eq.le.trans inf_le_right
  have hW' : IsAffine W' := hW.basicOpen _
  have hD : IsAffine (Y.basicOpen g) := hV.basicOpen g
  let h : W'.toScheme ⟶ (Y.basicOpen g).toScheme := f.resLE (Y.basicOpen g) W' hle
  have hsurj : Surjective h := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨w, hwW, hwy⟩ := hgO y.property
    have hw : w ∈ W' := by
      rw [hW'eq]
      refine ⟨hwW, ?_⟩
      rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, hwy]
      exact y.property
    exact ⟨⟨w, hw⟩, Subtype.ext ((f.coe_resLE_apply hle ⟨w, hw⟩).trans hwy)⟩
  have hff : h.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine h).1 ⟨inferInstance, hsurj⟩
  have hNW : IsNoetherianRing Γ(W', ⊤) :=
    IsLocallyNoetherian.component_noetherian (X := W'.toScheme) ⟨⊤, isAffineOpen_top _⟩
  have hND : IsNoetherianRing Γ(Y.basicOpen g, ⊤) := by
    algebraize [h.appTop.hom]
    exact IsNoetherianRing.of_faithfullyFlat Γ(W', ⊤)
  exact ⟨⟨Y.basicOpen g, hV.basicOpen g⟩, hxg,
    isNoetherianRing_of_ringEquiv Γ(Y.basicOpen g, ⊤)
      (Y.basicOpen g).topIso.commRingCatIsoToRingEquiv⟩

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- **Descent of local Noetherianity.** A scheme is locally Noetherian if each of its points is in
the image of a flat open morphism from a locally Noetherian scheme. -/
theorem isLocallyNoetherian_of_forall_exists_flat {Y : Scheme.{u}}
    (h : ∀ y : Y, ∃ (X : Scheme.{u}) (f : X ⟶ Y),
      Flat f ∧ IsOpenMap f ∧ y ∈ Set.range f ∧ IsLocallyNoetherian X) :
    IsLocallyNoetherian Y := by
  have key (y : Y) : ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧ IsNoetherianRing Γ(Y, V) := by
    obtain ⟨X, f, _, hf, ⟨x, rfl⟩, _⟩ := h y
    exact f.exists_affineOpens_isNoetherianRing_of_flat hf x
  choose V hmem hV using key
  refine isLocallyNoetherian_of_affine_cover (S := V) ?_ hV
  ext y
  exact ⟨fun _ ↦ trivial, fun _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hmem y⟩⟩

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-- Local Noetherianity descends along a flat, universally open and surjective morphism, for
instance a flat surjective morphism locally of finite presentation. -/
theorem Scheme.Hom.isLocallyNoetherian_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [UniversallyOpen f] [Surjective f] [IsLocallyNoetherian X] :
    IsLocallyNoetherian Y :=
  TauCeti.AlgebraicGeometry.isLocallyNoetherian_of_forall_exists_flat fun y ↦
    ⟨X, f, inferInstance, f.isOpenMap, f.surjective y, inferInstance⟩

end AlgebraicGeometry
