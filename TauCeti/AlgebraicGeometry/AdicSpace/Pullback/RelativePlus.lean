/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
public import TauCeti.RingTheory.Huber.TensorProduct.RelativePlus

/-!
# Relative plus rings and affinoid pullbacks

The comparison between relative and absolute compactifications on affinoids uses a square
of Huber pairs with the least rings of integral elements at the top.

* `AdicSpace.isPullback_relativePlus` gives the pullback when the rings are complete and
  Hausdorff and all four pairs are sheafy for every presentation.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §18, Propositions 18.6 and 18.7.
* `TauCeti.Huber.Pair.Hom.isCompletedPushout_relativePlus` and
  `TauCeti.AdicSpace.isPullback_ofPair_of_isCompletedPushout`.
-/

public section

namespace TauCeti.AdicSpace

open _root_.CategoryTheory Huber Huber.Pair PreAdicSpace ValuationSpectrum

universe u

/-- For complete Hausdorff Huber rings, if the source, both least plus pairs and the
relative plus pair are sheafy for every presentation, the relative square is a pullback. -/
theorem isPullback_relativePlus {A B : Type u}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B} (f : Pair.Hom S T)
    (hA : IsSheafyForEveryPresentation (leastPlusPair A).plus)
    (hB : IsSheafyForEveryPresentation (leastPlusPair B).plus)
    (hS : IsSheafyForEveryPresentation S.plus)
    (hR : IsSheafyForEveryPresentation f.relativePlus.plus) :
    IsPullback
      (comapOfPair hB hR (Pair.Hom.ofLE (leastPlusPair_le f.relativePlus)))
      (comapOfPair hS hR f.toRelativePlus)
      (comapOfPair hA hB (Pair.Hom.onLeastPlusPairs f.toRingHom f.continuous_toRingHom))
      (comapOfPair hA hS (Pair.Hom.ofLE (leastPlusPair_le S))) :=
  isPullback_ofPair_of_isCompletedPushout hA hB hS hR f.isCompletedPushout_relativePlus

end TauCeti.AdicSpace
