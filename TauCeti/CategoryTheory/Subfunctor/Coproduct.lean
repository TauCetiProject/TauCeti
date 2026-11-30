/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Subfunctors of coproducts

A subfunctor `G` of a coproduct `F` of type-valued functors `Y j` is the coproduct of its
preimages on the summands, with the induced maps `CategoryTheory.Subfunctor.fromPreimage` as
coprojections (`CategoryTheory.Subfunctor.isColimitCofanOfPreimage`). More generally, any
subfunctors of the `Y j` containing these preimages, with maps into `G` lifting the coprojections,
exhibit `G` as their coproduct (`CategoryTheory.Subfunctor.isColimitCofanOfPreimageLE`); this
applies to subfunctors described in another form, such as simplicial subcomplexes. For instance,
a restricted term of an unordered Čech nerve is the coproduct of the restrictions of its tuple
intersections.
-/

public section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w} {J : Type w} {Y : J → C ⥤ Type w}

/-- Let `F` be the coproduct of the functors `Y j` along `f j`, and let `G` be a subfunctor of
`F`. Subfunctors `P j` of the `Y j` containing the preimages of `G`, with maps `g j` into `G`
lifting the `f j`, exhibit `G` as the coproduct of the `P j`. -/
noncomputable def isColimitCofanOfPreimageLE (G : Subfunctor F) (f : ∀ j, Y j ⟶ F)
    (h : IsColimit (Cofan.mk F f)) (P : ∀ j, Subfunctor (Y j))
    (hP : ∀ j, G.preimage (f j) ≤ P j) (g : ∀ j, (P j).toFunctor ⟶ G.toFunctor)
    (hg : ∀ j, g j ≫ G.ι = (P j).ι ≫ f j) :
    IsColimit (Cofan.mk G.toFunctor g) := by
  refine evaluationJointlyReflectsColimits _ fun n ↦ (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_
  have hn := isColimitMapCoconeCofanMkEquiv ((evaluation _ _).obj n) _ _
    (isColimitOfPreserves ((evaluation _ _).obj n) h)
  -- In degree `n`, the leg `g j` sends `x` to the image of `x` under `f j`.
  have hg' (j : J) (x : (P j).obj n) : ((g j).app n x).val = (f j).app n x.val :=
    congr_arg (fun k ↦ k.app n x) (hg j)
  refine ((Cofan.isColimit_cofanTypes_iff _).1 (CofanTypes.isColimit_mk _ ?_ ?_ ?_)).some
  · intro y
    obtain ⟨j, x, hx⟩ := Cofan.inj_jointly_surjective_of_isColimit hn y.val
    have hxG : (f j).app n x ∈ G.obj n := hx ▸ y.property
    exact ⟨j, ⟨x, hP j n hxG⟩, Subtype.ext ((hg' j _).trans hx)⟩
  · intro j x₁ x₂ hx
    exact Subtype.ext (Cofan.inj_injective_of_isColimit hn j
      ((hg' j x₁).symm.trans ((congr_arg Subtype.val hx).trans (hg' j x₂))))
  · intro i j x₁ x₂ hx
    exact Cofan.eq_of_inj_apply_eq_of_isColimit hn x₁.val x₂.val
      ((hg' i x₁).symm.trans ((congr_arg Subtype.val hx).trans (hg' j x₂)))

/-- A subfunctor of the point of a coproduct cocone is the coproduct of its preimages along the
cocone inclusions. -/
noncomputable def isColimitCofanOfPreimage (G : Subfunctor F) (f : ∀ j, Y j ⟶ F)
    (h : IsColimit (Cofan.mk F f)) :
    IsColimit (Cofan.mk G.toFunctor (fun j ↦ G.fromPreimage (f j))) :=
  G.isColimitCofanOfPreimageLE f h _ (fun _ ↦ le_rfl) _ (fun j ↦ G.fromPreimage_ι (f j))

end CategoryTheory.Subfunctor
