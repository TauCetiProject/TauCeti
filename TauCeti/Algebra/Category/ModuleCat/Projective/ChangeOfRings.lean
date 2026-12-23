/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Module.Shrink
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Reflection

/-!
# Reflecting projective dimension bounds by restriction of scalars

For a ring map with full restriction of scalars, it suffices to check positive Ext
vanishing on the regular module of the target ring. Coproducts give the corresponding
vanishing for free modules of arbitrary rank.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe v u w

namespace ModuleCat

/-- If restriction along `f` is full and the restricted regular module has vanishing
positive Ext to all restricted modules, restriction cannot decrease projective dimension.
The regular module is represented in the module universe by `Shrink B`. -/
theorem projectiveDimension_le_restrictScalars_of_ext_eq_zero
    {A : Type u} {B : Type w} [Ring A] [Ring B] [Small.{v} A] [Small.{v} B]
    (f : A →+* B) [(restrictScalars.{v} f).Full]
    (h : ∀ (Y : ModuleCat.{v} B) (n : ℕ),
      ∀ e : Ext.{v} ((restrictScalars f).obj (of B (Shrink.{v} B)))
        ((restrictScalars f).obj Y) (n + 1), e = 0)
    (M : ModuleCat.{v} B) :
    projectiveDimension M ≤ projectiveDimension ((restrictScalars f).obj M) := by
  let F := restrictScalars.{v} f
  let G := of B (Shrink.{v} B)
  have hG : IsSeparator G := ModuleCat.isSeparator B
  refine F.projectiveDimension_le_obj_of_exists_epi (fun X ↦ ?_) M
  refine ⟨_, Sigma.desc fun f : G ⟶ X ↦ f, (isSeparator_iff_epi G).mp hG X, ?_⟩
  intro Y n e
  have hc := isColimitCofanMkObjOfIsColimit F (fun _ : G ⟶ X ↦ G) _
    (coproductIsCoproduct _)
  apply (Ext.coproductAddEquiv hc (F.obj Y) (n + 1)).map_eq_zero_iff.mp
  exact funext fun _ ↦ h Y n _

end ModuleCat
