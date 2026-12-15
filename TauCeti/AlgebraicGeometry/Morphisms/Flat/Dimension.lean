/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Topology.KrullDimension.Basic

/-!
# Dimension under flat surjective morphisms

A flat morphism of schemes is generalizing, so a flat, surjective morphism `f : X ⟶ Y` cannot
increase dimension, and if it is moreover locally quasi-finite it preserves dimension. Pointwise,
a flat, locally quasi-finite morphism preserves the codimension of every point, that is the
dimension of every local ring, since chains of generalizations lift along a flat morphism and
the fibres of a locally quasi-finite morphism are discrete. The
pointwise dimension formula for generalizing morphisms, which in particular applies to flat ones,
is `AlgebraicGeometry.Scheme.Hom.coheight_eq_coheight_add_coheight_preimage` in
`TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.coheight_apply_eq_of_flat_of_locallyQuasiFinite` and
  `AlgebraicGeometry.Scheme.Hom.ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite`: a flat,
  locally quasi-finite morphism preserves the codimension of points and the dimension of local
  rings.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_flat_of_surjective`: a flat,
  surjective morphism of schemes cannot increase dimension.
* `Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite`: a flat,
  surjective, locally quasi-finite morphism of schemes preserves dimension.
* `Scheme.Hom.topologicalKrullDim_opens_eq_of_flat_of_surjective_of_locallyQuasiFinite`: the
  condition that every nonempty open has a prescribed dimension descends along such a morphism.
-/

public section

open CategoryTheory Topology AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A flat, locally quasi-finite morphism of schemes preserves the codimension of every point. -/
@[simp] theorem Scheme.Hom.coheight_apply_eq_of_flat_of_locallyQuasiFinite (f : X ⟶ Y) [Flat f]
    [LocallyQuasiFinite f] (x : X) : Order.coheight (f x) = Order.coheight x :=
  le_antisymm ((Flat.generalizingMap f).coheight_apply_le_coheight f.continuous x)
    (f.coheight_le_coheight_apply x)

/-- A flat, locally quasi-finite morphism of schemes preserves the dimension of every local ring.
In particular, this applies to finite flat morphisms. -/
theorem Scheme.Hom.ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite (f : X ⟶ Y) [Flat f]
    [LocallyQuasiFinite f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    f.coheight_apply_eq_of_flat_of_locallyQuasiFinite]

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

end AlgebraicGeometry
