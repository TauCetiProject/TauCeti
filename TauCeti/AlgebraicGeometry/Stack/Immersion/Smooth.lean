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

The base changes of an open immersion of stacks in groupoids to schemes are open immersions of
schemes, which are smooth. So an open immersion is representable by algebraic spaces and smooth.

## Main results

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

/-- An open immersion of stacks in groupoids is smooth. -/
theorem StackInGroupoids.Hom.IsOpenImmersion.smoothSpace
    {X Y : StackInGroupoids.{u}} {f : Hom X Y} (hf : f.IsOpenImmersion) :
    RepresentableProperty Spaces.SmoothSpace f :=
  RepresentableProperty.of_presheaf (Q := @_root_.AlgebraicGeometry.IsOpenImmersion.{u})
    (fun _ _ g (_ : _root_.AlgebraicGeometry.IsOpenImmersion g) ↦
      Spaces.SmoothSpace.yoneda_map_iff.2 inferInstance)
    ((isOpenImmersion_iff_representableProperty f).1 hf)

end TauCeti.AlgebraicGeometry
