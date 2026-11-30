/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Subcomplexes of simplicial coproducts

A subcomplex of a coproduct is the coproduct of its preimages on the summands.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace SSet.Subcomplex

/-- A subcomplex of the point of a coproduct cocone is the coproduct of its preimages
along the cocone inclusions. -/
def isColimitCofanOfPreimage {J : Type u} {X : SSet.{u}} {Y : J → SSet.{u}}
    (S : X.Subcomplex) (f : ∀ j, Y j ⟶ X) (h : IsColimit (Cofan.mk X f)) :
    IsColimit (Cofan.mk S.toSSet (fun j ↦ S.fromPreimage (f j))) := by
  apply evaluationJointlyReflectsColimits
  intro n
  refine (isColimitMapCoconeCofanMkEquiv ((evaluation _ _).obj n) _ _).symm ?_
  refine ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mpr ?_).some
  have hb : Function.Bijective (fun z : Σ j, (Y j).obj n ↦ (f z.fst).app n z.snd) :=
    (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mp
      ⟨(isColimitMapCoconeCofanMkEquiv _ _ _)
        (isColimitOfPreserves ((evaluation _ _).obj n) h)⟩
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ e
    have hv : (⟨i, x.val⟩ : Σ j, (Y j).obj n) = ⟨j, y.val⟩ :=
      hb.injective (congrArg Subtype.val e)
    cases congrArg Sigma.fst hv
    exact congrArg (Sigma.mk i) (Subtype.ext (heq_iff_eq.mp (Sigma.mk.inj hv).right))
  · intro x
    obtain ⟨⟨j, y⟩, hy⟩ := hb.surjective x.val
    have hm : y ∈ (S.preimage (f j)).obj n := by
      -- The preimage subcomplex imposes the image membership condition at this degree.
      change (f j).app n y ∈ S.obj n
      have he : (f j).app n y = x.val := hy
      exact he.symm ▸ x.property
    exact ⟨⟨j, ⟨y, hm⟩⟩, Subtype.ext hy⟩

end SSet.Subcomplex
