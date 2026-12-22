/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic

/-!
# Composing locally constant sheaves with a functor

Let `(C, J)` be a site and `U : A ⥤ B` a functor that composes sheaves to sheaves and preserves
sheafification, such as the forgetful functor from modules to sets. If `F` is a sheaf with values
in `A` that is locally constant with values in `P`, then `F ⋙ U` is locally constant with values in
every property `Q` satisfied by the objects `U.obj M` for `M` in `P`
(`CategoryTheory.Sheaf.IsLocallyConstantIn.sheafCompose`), since `U` commutes with constant sheaves
(Mathlib's `CategoryTheory.Sheaf.constantCommuteCompose`). In particular the sheaf of sets
underlying a locally constant sheaf of modules is locally constant.
-/

public section

open CategoryTheory

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A B : Type*} [Category* A]
  [Category* B] [HasWeakSheafify J A] [HasWeakSheafify J B] {P : ObjectProperty A}

/-- **Composing a locally constant sheaf with a functor.** If `U` composes sheaves to sheaves and
preserves sheafification, the composite with `U` of a sheaf locally constant with values in `P` is
locally constant with values in every property `Q` satisfied by `U.obj M` for `M` in `P`. -/
theorem IsLocallyConstantIn.sheafCompose (U : A ⥤ B) [J.HasSheafCompose U]
    [∀ Y, (J.over Y).HasSheafCompose U] [J.PreservesSheafification U] {Q : ObjectProperty B}
    (hPQ : ∀ M, P M → Q (U.obj M)) {F : Sheaf J A} (hF : F.IsLocallyConstantIn J P) :
    ((CategoryTheory.sheafCompose J U).obj F).IsLocallyConstantIn J Q := by
  refine (isLocallyConstantIn_iff _ _).2 fun X ↦ J.superset_covering (fun Y f hf ↦ ?_)
    ((isLocallyConstantIn_iff _ _).1 hF X)
  obtain ⟨M, hM, ⟨e⟩⟩ := (locallyConstantSieve_apply _ _ f).1 hf
  -- Restriction to `Over Y` commutes with composition with `U` by definition.
  exact (locallyConstantSieve_apply _ _ f).2 ⟨U.obj M, hPQ M hM,
    ⟨(CategoryTheory.sheafCompose (J.over Y) U).mapIso e ≪≫
      (J.overPullback B Y).mapIso ((constantCommuteCompose J U).app M)⟩⟩

end CategoryTheory.Sheaf
