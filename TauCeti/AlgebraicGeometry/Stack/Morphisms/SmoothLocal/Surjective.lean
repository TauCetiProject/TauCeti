/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Morphisms.SmoothLocal
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct

/-!
# Surjective morphisms of stacks

Surjectivity of morphisms of schemes is smooth local on the source and on the target, so it defines
a property `SmoothLocal @Surjective f` of morphisms `f : X ⟶ Y` of stacks. For `X` and `Y` with
smooth atlases it holds exactly when the map `|X| → |Y|` on points is surjective. The morphism `f`
need not be representable by algebraic spaces.

## Main results

* `TauCeti.AlgebraicGeometry.smoothLocal_surjective_iff`: surjectivity is surjectivity on points.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.smoothLocal_surjective`: a smooth atlas is surjective.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids (ofScheme ofSchemeMap)

universe u

variable {X Y Z : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- Let `u : U ⟶ Z` be a smooth atlas. A morphism `q` from `Z` to a scheme is surjective on points
exactly when its composite with `u` is surjective. -/
theorem SmoothAtlas.surjective_iff_pointSetMap_surjective
    {u : (ofScheme U).toSchPseudofunctor ⟶ Z} (hu : SmoothAtlas u)
    {q : Z ⟶ (ofScheme V).toSchPseudofunctor} {g : U ⟶ V} (hg : u ≫ q = ofSchemeMap g) :
    Surjective g ↔ Function.Surjective (pointSetMap q) := by
  rw [surjective_iff, ← pointSetMap_ofSchemeMap_surjective_iff, ← hg, pointSetMap_comp]
  exact Function.Surjective.of_comp_iff _
    (pointSetOfHom_surjective_iff.1 hu.pointSetOfHom_surjective)

/-- **Surjective morphisms of stacks.** A morphism `f : X ⟶ Y` of stacks with smooth atlases is
surjective, tested on smooth atlases, exactly when the map `|X| → |Y|` is surjective. -/
theorem smoothLocal_surjective_iff {f : X ⟶ Y}
    (hX : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas a)
    (hY : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas b) :
    SmoothLocal @Surjective f ↔ Function.Surjective (pointSetMap f) := by
  obtain ⟨V, v, hv⟩ := hY
  obtain ⟨U, u, hu⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hv.smooth.isRepresentableBySpaces.baseChange f) hX
  obtain ⟨g, hg⟩ := StackInGroupoids.exists_ofSheafMap_yoneda_map_eq
    (u ≫ twoFiberProduct.snd.{u + 1, u} f v)
  exact (SmoothLocal.atlas_independent (P := @Surjective) hv hu hg).trans
    ((hu.surjective_iff_pointSetMap_surjective hg).trans
      (pointSetMap_snd_surjective_iff f
        (pointSetOfHom_surjective_iff.1 hv.pointSetOfHom_surjective)))

/-- A smooth atlas is a surjective morphism of stacks. -/
theorem SmoothAtlas.smoothLocal_surjective {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : SmoothAtlas a) : SmoothLocal @Surjective a :=
  (smoothLocal_surjective_iff ⟨U, _, StackInGroupoids.smoothAtlas_id U⟩ ⟨U, a, ha⟩).2
    (pointSetOfHom_surjective_iff.1 ha.pointSetOfHom_surjective)

end TauCeti.AlgebraicGeometry
