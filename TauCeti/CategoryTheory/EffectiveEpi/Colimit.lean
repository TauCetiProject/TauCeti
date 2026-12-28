/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# The legs of a colimit cocone form an effective epimorphic family

If `c` is a colimit cocone on a diagram `F`, then the morphisms `c.ι.app k : F.obj k ⟶ c.pt` form an
effective epimorphic family (`CategoryTheory.Limits.IsColimit.effectiveEpiFamily`): a family of
morphisms out of the objects `F.obj k` that is compatible on all overlaps is in particular a cocone
on `F`, so it factors uniquely through `c`.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] {K : Type*} [Category* K] {F : K ⥤ C} {c : Cocone F}

/-- The coprojections of a colimit cocone form an effective epimorphic family. -/
theorem IsColimit.effectiveEpiFamily (hc : IsColimit c) : EffectiveEpiFamily F.obj c.ι.app :=
  -- A compatible family of maps out of the objects `F.obj k` is a cocone on `F`.
  ⟨⟨{ desc := fun {W} e he ↦ hc.desc (Cocone.mk W
        { app := e
          naturality := fun i j u ↦ by
            simpa using he j i (F.map u) (𝟙 _) (by simp) })
      fac := fun _ _ k ↦ hc.fac _ k
      uniq := fun e he m hm ↦ hc.uniq (Cocone.mk _ { app := e, naturality := _ }) m hm }⟩⟩

end CategoryTheory.Limits
