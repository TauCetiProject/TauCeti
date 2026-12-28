/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Transposes into base changes

Let `s : Y ⟶ X` be a morphism along which pullbacks exist. A morphism `φ : s_! A ⟶ B` over `X`,
that is, a morphism `A ⟶ B` of underlying objects over `s`, corresponds under the adjunction
`Over.map s ⊣ Over.pullback s` to a morphism `A ⟶ s^* B` over `Y`. This file describes this
transpose: its composite with the first pullback projection is `φ`, and it is an isomorphism exactly
when the square formed by `φ` and `s` is cartesian.

## Main declarations

* `CategoryTheory.Over.mapPullbackAdj_homEquiv_left_fst`: the first component of the transpose.
* `CategoryTheory.Over.isIso_mapPullbackAdj_homEquiv_iff`: the transpose is an isomorphism if and
  only if the square is cartesian.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {X Y : C} (s : Y ⟶ X) [HasPullbacksAlong s] {A : Over Y}
  {B : Over X} (φ : (Over.map s).obj A ⟶ B)

/-- The first component of the transpose `A ⟶ s^* B` of `φ : s_! A ⟶ B` is `φ`. -/
@[reassoc (attr := simp)]
theorem mapPullbackAdj_homEquiv_left_fst :
    ((mapPullbackAdj s).homEquiv A B φ).left ≫ pullback.fst B.hom s = φ.left := by
  rw [← mapPullbackAdj_homEquiv_symm_left, Equiv.symm_apply_apply]

/-- The transpose `A ⟶ s^* B` of `φ : s_! A ⟶ B` is an isomorphism if and only if `φ` exhibits `A`
as the pullback of `B` along `s`. -/
theorem isIso_mapPullbackAdj_homEquiv_iff :
    IsIso ((mapPullbackAdj s).homEquiv A B φ) ↔ IsPullback φ.left A.hom B.hom s := by
  have hfst := mapPullbackAdj_homEquiv_left_fst s φ
  have hsnd : ((mapPullbackAdj s).homEquiv A B φ).left ≫ pullback.snd B.hom s = A.hom :=
    Over.w ((mapPullbackAdj s).homEquiv A B φ)
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · exact .of_iso_pullback ⟨Over.w φ⟩ (asIso ((mapPullbackAdj s).homEquiv A B φ).left) hfst hsnd
  · have e : (Over.forget Y).map ((mapPullbackAdj s).homEquiv A B φ) = h.isoPullback.hom :=
      pullback.hom_ext (hfst.trans h.isoPullback_hom_fst.symm)
        (hsnd.trans h.isoPullback_hom_snd.symm)
    have : IsIso ((Over.forget Y).map ((mapPullbackAdj s).homEquiv A B φ)) :=
      e ▸ h.isoPullback.isIso_hom
    exact isIso_of_reflects_iso _ (Over.forget Y)

end CategoryTheory.Over
