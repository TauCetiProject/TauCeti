/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The internal hom takes pushouts to pullbacks

In a braided monoidal closed category, the contravariant functor `X ↦ [X, Z]` sends colimits to
limits. This file gives the case of pushout squares, with explicit maps: precomposition with the
maps of a pushout square gives a pullback square of internal homs
(`CategoryTheory.IsPushout.isPullback_pre_app`). The case of coproducts is
`CategoryTheory.Limits.IsColimit.isLimitFanPre`.
-/

public section

namespace CategoryTheory.IsPushout

open MonoidalClosed

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]

/-- **The internal hom takes pushouts to pullbacks.** If `P` is the pushout of `B ⟵ A ⟶ D`, then
the internal hom `[P, Z]` is the pullback of `[B, Z] ⟶ [A, Z] ⟵ [D, Z]`, and all maps are given by
precomposition. -/
theorem isPullback_pre_app {A B D P : C} {i : A ⟶ B} {g : A ⟶ D} {l : B ⟶ P} {r : D ⟶ P}
    (sq : IsPushout i g l r) (Z : C) :
    IsPullback ((pre l).app Z) ((pre r).app Z) ((pre i).app Z) ((pre g).app Z) :=
  sq.op.flip.map (internalHom.flip.obj Z)

end CategoryTheory.IsPushout
