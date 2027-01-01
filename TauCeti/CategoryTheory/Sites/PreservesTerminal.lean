/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Functors between coefficient categories preserve terminal objects

If an object `U` of a site is covered by the empty sieve, such as the empty scheme or the empty open
subset, then the value of every sheaf on `U` is terminal
(`CategoryTheory.Sheaf.isTerminalOfBotCover`). Hence a functor between coefficient categories which
sends sheaves on this site to sheaves preserves terminal objects. In particular, if the target
category has zero morphisms, it sends zero objects to zero objects.

## Main results

* `CategoryTheory.GrothendieckTopology.preservesTerminal_of_hasSheafCompose`: a functor which sends
  sheaves to sheaves, on a site with an object covered by the empty sieve, preserves terminal
  objects.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.GrothendieckTopology

/-- Let `F : A ⥤ B` send sheaves to sheaves on a site in which some object `U` is covered by the
empty sieve. Then `F` preserves terminal objects: apply it to the constant sheaf with terminal
value, and evaluate on `U`. -/
theorem preservesTerminal_of_hasSheafCompose {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {U : C} (hU : ⊥ ∈ J U) {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [J.HasSheafCompose F] : PreservesLimit (Functor.empty.{0} A) F where
  preserves {c} hc := by
    have hT : IsTerminal c.pt := isLimitEmptyConeEquiv A c (asEmptyCone c.pt) (Iso.refl _) hc
    exact ⟨(isLimitEmptyConeEquiv B (F.mapCone c) (asEmptyCone (F.obj c.pt)) (Iso.refl _)).symm
      (((sheafCompose J F).obj (Sheaf.terminal J hT)).isTerminalOfBotCover U hU)⟩

end CategoryTheory.GrothendieckTopology
