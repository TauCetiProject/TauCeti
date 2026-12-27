/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# The discrete pseudofunctor of a restricted presheaf

Let `F` be a presheaf of types on `C` and `P : D ⥤ C` a functor. The discrete pseudofunctor of the
restriction `P.op ⋙ F` and the restriction along `P` of the discrete pseudofunctor of `F` have the
same fibres and the same pullback functors. This file gives the strong transformation between them
which is the identity on fibres.

## Main declarations

* `CategoryTheory.Pseudofunctor.ofPresheafPrecomp P F`: the strong transformation from
  `ofPresheaf (P.op ⋙ F)` to the restriction of `ofPresheaf F` along `P`.
-/

public section

universe w' w v₁ v u₁ u

open Opposite

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]

/-- The fibres of the restriction along `P` of the discrete pseudofunctor of `F` are discrete. -/
instance isDiscrete_toPseudofunctor_comp_ofPresheaf_obj (P : D ⥤ C) (F : Cᵒᵖ ⥤ Type w)
    (a : LocallyDiscrete Dᵒᵖ) :
    IsDiscrete ((P.op.toPseudofunctor.comp (ofPresheaf.{w'} F)).obj a) :=
  isDiscrete_ofPresheaf_obj F (P.op.toPseudofunctor.obj a)

/-- The strong transformation from the discrete pseudofunctor of the restriction of `F` along `P` to
the restriction of the discrete pseudofunctor of `F`. It is the identity on fibres. -/
@[expose]
def ofPresheafPrecomp (P : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) : StrongTrans (ofPresheaf.{w'} (P.op ⋙ F))
    (P.op.toPseudofunctor.comp (ofPresheaf.{w'} F)) where
  app a := 𝟙 ((ofPresheaf.{w'} (P.op ⋙ F)).obj a)
  naturality _ := Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ Subsingleton.elim _ _)
  naturality_naturality _ := by ext; exact Subsingleton.elim _ _
  naturality_id _ := by ext; exact Subsingleton.elim _ _
  naturality_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- The strong transformation `ofPresheafPrecomp` keeps the underlying element. -/
@[simp]
lemma ofPresheaf.objEquiv_ofPresheafPrecomp_app_toFunctor_obj (P : D ⥤ C) (F : Cᵒᵖ ⥤ Type w)
    {U : Dᵒᵖ} (x : (ofPresheaf.{w'} (P.op ⋙ F)).obj (.mk U)) :
    ofPresheaf.objEquiv (P.op.obj U) (((ofPresheafPrecomp P F).app (.mk U)).toFunctor.obj x) =
      ofPresheaf.objEquiv U x :=
  rfl

end CategoryTheory.Pseudofunctor
