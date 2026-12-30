/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Fibers.Dimension.Local
public import TauCeti.Topology.KrullDimension.Local
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Local.OpenMap

/-!
# Dimension under flat surjective morphisms

A flat morphism of schemes is generalizing, so a flat, surjective morphism `f : X ⟶ Y` cannot
increase dimension, and if it is moreover locally quasi-finite it preserves dimension. A flat,
locally quasi-finite morphism locally of finite presentation is open, and preserves local dimension.
Precomposing with such a morphism, for instance an étale one, preserves local fibre dimension.
The pointwise dimension formula for generalizing morphisms, which in particular applies to flat
ones, is `AlgebraicGeometry.Scheme.Hom.coheight_eq_coheight_add_coheight_preimage` in
`TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_flat_of_surjective`: a flat,
  surjective morphism of schemes cannot increase dimension.
* `Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite`: a flat,
  surjective, locally quasi-finite morphism of schemes preserves dimension.
* `Scheme.Hom.topologicalKrullDim_opens_eq_of_flat_of_surjective_of_locallyQuasiFinite`: the
  condition that every nonempty open has a prescribed dimension descends along such a morphism.
* `Scheme.Hom.topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite`: a flat, locally
  quasi-finite morphism locally of finite presentation preserves local dimension.
* `Scheme.Hom.fiberDimAt_comp_of_flat_of_locallyQuasiFinite`: precomposing with such a morphism
  preserves local fibre dimension.
-/

public section

open CategoryTheory Topology AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- The target of a flat, surjective morphism of schemes has Krull dimension at most that of
the source. -/
theorem Scheme.Hom.topologicalKrullDim_le_of_flat_of_surjective (f : X ⟶ Y)
    [Flat f] [Surjective f] : topologicalKrullDim Y ≤ topologicalKrullDim X :=
  (Flat.generalizingMap f).topologicalKrullDim_le_of_surjective f.continuous f.surjective

/-- A flat, surjective, locally quasi-finite morphism of schemes preserves Krull dimension.
In particular, this applies to finite faithfully flat covers. -/
theorem Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite (f : X ⟶ Y)
    [Flat f] [Surjective f] [LocallyQuasiFinite f] :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm f.topologicalKrullDim_le f.topologicalKrullDim_le_of_flat_of_surjective

/-- If every nonempty open of the source of a flat, surjective, locally quasi-finite morphism
has dimension `d`, the same holds for every nonempty open of its target. This is the dimension
condition used together with descent of regularity along finite faithfully flat covers. -/
theorem Scheme.Hom.topologicalKrullDim_opens_eq_of_flat_of_surjective_of_locallyQuasiFinite
    (f : X ⟶ Y) [Flat f] [Surjective f] [LocallyQuasiFinite f] {d : WithBot ℕ∞}
    (hd : ∀ U : X.Opens, Nonempty U → topologicalKrullDim U = d)
    (U : Y.Opens) [Nonempty U] : topologicalKrullDim U = d := by
  have : Surjective (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹Surjective f› U
  have : Nonempty (f ⁻¹ᵁ U) := by
    obtain ⟨x, -⟩ := (f ∣_ U).surjective (Classical.choice ‹Nonempty U›)
    exact ⟨x⟩
  rw [← (f ∣_ U).topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite]
  exact hd (f ⁻¹ᵁ U) inferInstance

/-- A flat, locally quasi-finite morphism locally of finite presentation, for instance an étale
morphism, preserves local Krull dimension. -/
theorem Scheme.Hom.topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite (f : X ⟶ Y)
    [Flat f] [LocallyQuasiFinite f] [LocallyOfFinitePresentation f] (x : X) :
    TauCeti.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt Y (f x) := by
  rw [f.isOpenMap.topologicalKrullDimAt_eq_add f.continuous isOpen_univ (Set.mem_univ x) (d := 0),
    add_zero]
  -- An open `U` maps onto its image by a flat, locally quasi-finite morphism.
  intro U _ hU
  let U' : X.Opens := ⟨U, hU⟩
  let W : Y.Opens := ⟨f '' U, f.isOpenMap _ hU⟩
  have hUW : U' ≤ f ⁻¹ᵁ W := fun u hu ↦ ⟨u, hu, rfl⟩
  have : Flat (f.resLE W U' hUW) := inferInstance
  have : LocallyQuasiFinite (f.resLE W U' hUW) := by
    have : LocallyQuasiFinite (f.resLE W U' hUW ≫ W.ι) := by
      rw [Scheme.Hom.resLE_comp_ι]
      infer_instance
    exact .of_comp _ W.ι
  have : Surjective (f.resLE W U' hUW) := f.surjective_resLE_of_subset_image hUW subset_rfl
  rw [add_zero]
  exact (f.resLE W U' hUW).topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite

/-- Precomposing with a flat, locally quasi-finite morphism locally of finite presentation, for
instance an étale morphism, preserves local fibre dimension. -/
theorem Scheme.Hom.fiberDimAt_comp_of_flat_of_locallyQuasiFinite (f : X ⟶ Y) (g : Y ⟶ Z)
    [Flat f] [LocallyQuasiFinite f] [LocallyOfFinitePresentation f] (x : X) :
    (f ≫ g).fiberDimAt x = g.fiberDimAt (f x) := by
  -- The map of fibres is a base change of `f`, so it has the same three properties.
  let z := (f ≫ g) x
  have hsq := (f.isPullback_fiberCompMap g z).flip
  have : Flat (f.fiberCompMap g z) := MorphismProperty.of_isPullback hsq ‹Flat f›
  have : LocallyQuasiFinite (f.fiberCompMap g z) :=
    MorphismProperty.of_isPullback hsq ‹LocallyQuasiFinite f›
  have : LocallyOfFinitePresentation (f.fiberCompMap g z) :=
    MorphismProperty.of_isPullback hsq ‹LocallyOfFinitePresentation f›
  have h := (f.fiberCompMap g z).topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite
    ((f ≫ g).asFiber x)
  rwa [topologicalKrullDimAt_fiber, topologicalKrullDimAt_fiber, fiberι_asFiber,
    fiberι_fiberCompMap_asFiber] at h

end AlgebraicGeometry
