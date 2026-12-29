/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth
public import TauCeti.AlgebraicGeometry.Stack.Immersion

/-!
# Open immersions of stacks are smooth

A morphism of stacks whose base changes to schemes are morphisms of schemes with a property that
implies smoothness is representable by algebraic spaces and smooth. In particular open immersions
of stacks in groupoids are smooth.

## Main results

* `TauCeti.AlgebraicGeometry.RepresentableProperty.smoothSpace_of_presheaf`: morphisms whose base
  changes to schemes are smooth morphisms of schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsOpenImmersion.smoothSpace`: open immersions.

## References

* [Stacks Project, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

/-- A morphism of stacks whose base changes to schemes are morphisms of schemes with a property `Q`
that implies smoothness is smooth. -/
theorem RepresentableProperty.smoothSpace_of_presheaf {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] (hQ : Q ≤ @Smooth) {X Y : SchPseudofunctor.{u}}
    {f : X ⟶ Y} (hf : RepresentableProperty Q.presheaf f) :
    RepresentableProperty Spaces.SmoothSpace f := by
  refine (representableProperty_iff_forall_exists f).2 fun T y ↦ ?_
  obtain ⟨W, g, φ, hφ, hg, hQg⟩ := (representableProperty_presheaf_iff f).1 hf y
  exact ⟨_, φ, _, .yoneda_obj W, hφ, hg, Spaces.SmoothSpace.yoneda_map_iff.2 (hQ g hQg)⟩

/-- An open immersion of stacks in groupoids is smooth. -/
theorem StackInGroupoids.Hom.IsOpenImmersion.smoothSpace
    {X Y : StackInGroupoids.{u}} {f : Hom X Y} (hf : f.IsOpenImmersion) :
    RepresentableProperty Spaces.SmoothSpace f :=
  RepresentableProperty.smoothSpace_of_presheaf
    (Q := @_root_.AlgebraicGeometry.IsOpenImmersion.{u})
    (fun _ _ g (_ : _root_.AlgebraicGeometry.IsOpenImmersion g) ↦ (inferInstance : Smooth g))
    ((isOpenImmersion_iff_representableProperty f).1 hf)

end TauCeti.AlgebraicGeometry
