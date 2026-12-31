/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Sites.Etale.Rigid.Cover
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.FieldTheory.IsSepClosed

/-!
# Rigid pullback to the affine line

Let `K` be a separably closed field, and let `Spec K` carry its canonical geometric point and the
affine line `𝔸¹` over `K` all its `K`-valued points. As for geometric points in general, a
`K`-valued point is here any morphism of schemes `Spec K ⟶ 𝔸¹`. It need not be a morphism over
`Spec K`: its composite with the structure morphism is an arbitrary endomorphism of `Spec K`. The
rational points of `𝔸¹` are the `K`-valued points over `Spec K`, and there are already infinitely
many of them (`AlgebraicGeometry.AffineSpace.infinite_rationalPoints`).

A rigid cover `U` of `Spec K` is `Spec K` itself, so its ordinary base change to `𝔸¹` is the
connected scheme `𝔸¹` (`TauCeti.AlgebraicGeometry.connectedSpace_pullback_totalHom_affineLine`).
Its rigid pullback has instead one copy of `𝔸¹` for each `K`-valued point of `𝔸¹`
(`TauCeti.AlgebraicGeometry.isIso_hom_pullback_affineLine`), in particular different copies at the
rational points `0` and `1`, and infinitely many connected components
(`TauCeti.AlgebraicGeometry.infinite_connectedComponents_pullback_affineLine`).

So the rigid pullback of a rigid cover is not the base change of its total space, and rigid covers
have to allow infinite families of geometric points.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable (K : Type u) [Field K] [IsSepClosed K]

/-- The spectrum of a separably closed field with its canonical geometric point. -/
@[expose, simps]
noncomputable def pointedSpec : GeometricallyPointedScheme.{u} where
  scheme := Spec (.of K)
  ι := PUnit
  point _ := { Ω := K, hom := 𝟙 _ }

/-- The affine line over a separably closed field `K` with all its `K`-valued points, that is all
morphisms of schemes `Spec K ⟶ 𝔸¹`, including those that are not morphisms over `Spec K`. -/
noncomputable abbrev pointedAffineLine : GeometricallyPointedScheme.{u} :=
  (GeometricallyPointedScheme.valued fun _ : PUnit.{u + 1} ↦ K).obj
    𝔸(PUnit.{u + 1}; Spec (.of K))

/-- The structure morphism of the affine line, with all `K`-valued points of the line sent to the
canonical point of `Spec K`. -/
@[expose, simps]
noncomputable def pointedAffineLineHom : pointedAffineLine K ⟶ pointedSpec K where
  base := 𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)
  index _ := PUnit.unit
  field p := p.2 ≫ 𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)
  w _ := Category.comp_id _

instance : IsLocallyNoetherian (pointedAffineLine K).scheme :=
  inferInstanceAs (IsLocallyNoetherian 𝔸(PUnit.{u + 1}; Spec (.of K)))

instance : ConnectedSpace (pointedAffineLine K).scheme :=
  inferInstanceAs (ConnectedSpace (𝔸(PUnit.{u + 1}; Spec (.of K)) : Scheme.{u}))

/-- The affine line over a separably closed field has infinitely many `K`-valued points, since it
already has infinitely many rational points. -/
instance : Infinite (pointedAffineLine K).ι := by
  have := IsSepClosed.infinite K
  exact @Infinite.of_injective _ _ (AffineSpace.infinite_rationalPoints PUnit K) _
    ((sigma_mk_injective (i := PUnit.unit)).comp Subtype.val_injective)

/-- Every piece of the rigid pullback of a rigid cover of `Spec K` to the affine line is a copy of
the affine line. -/
theorem isIso_hom_pullback_affineLine (U : RigidCover (pointedSpec K))
    (p : (pointedAffineLine K).ι) :
    IsIso ((RigidCover.pullback (pointedAffineLineHom K)).obj U p).hom := by
  have : IsIso (U PUnit.unit).hom :=
    RigidNeighborhood.isIso_hom_of_isSepClosed (K := K) (U PUnit.unit)
  rw [RigidCover.pullback_obj_apply]
  exact RigidNeighborhood.isIso_hom_pullback _ _ _ (U PUnit.unit)

/-- The rigid pullback of a rigid cover of `Spec K` to the affine line has infinitely many connected
components, one for each `K`-valued point. -/
theorem infinite_connectedComponents_pullback_affineLine (U : RigidCover (pointedSpec K)) :
    Infinite (ConnectedComponents
      ((RigidCover.pullback (pointedAffineLineHom K)).obj U).total) :=
  .of_injective _ (RigidCover.connectedComponentsTotalEquiv _).symm.injective

/-- The ordinary base change of a rigid cover of `Spec K` to the affine line is connected. -/
theorem connectedSpace_pullback_totalHom_affineLine (U : RigidCover (pointedSpec K)) :
    ConnectedSpace (Limits.pullback U.totalHom (pointedAffineLineHom K).base : Scheme.{u}) := by
  have : IsIso (U PUnit.unit).hom :=
    RigidNeighborhood.isIso_hom_of_isSepClosed (K := K) (U PUnit.unit)
  -- the cover has a single piece, so its total space is `Spec K`
  have : Subsingleton (pointedSpec K).ι := inferInstanceAs (Subsingleton PUnit)
  have := U.isIso_ι PUnit.unit
  have : IsIso U.totalHom := .of_isIso_fac_left (U.ι_totalHom PUnit.unit)
  exact TauCeti.connectedSpace_pullback_of_isIso U.totalHom (pointedAffineLineHom K).base

end TauCeti.AlgebraicGeometry
