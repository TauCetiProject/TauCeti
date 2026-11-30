/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Subcomplexes of simplicial coproducts

A subcomplex of a coproduct is the coproduct of its preimages on the summands, with the induced
inclusions `SSet.Subcomplex.fromPreimage` as coprojections
(`SSet.Subcomplex.isColimitCofanOfPreimage`). Compatible constructions on the restricted summands
therefore assemble to the subcomplex; for instance, a restricted term of an unordered Čech nerve
is the coproduct of the restrictions of its tuple intersections.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace SSet.Subcomplex

/-- A subcomplex of the point of a coproduct cocone is the coproduct of its preimages
along the cocone inclusions. -/
def isColimitCofanOfPreimage {J : Type w} {X : SSet.{u}} {Y : J → SSet.{u}}
    (S : X.Subcomplex) (f : ∀ j, Y j ⟶ X) (h : IsColimit (Cofan.mk X f)) :
    IsColimit (Cofan.mk S.toSSet (fun j ↦ S.fromPreimage (f j))) := by
  apply evaluationJointlyReflectsColimits
  intro n
  refine (isColimitMapCoconeCofanMkEquiv ((evaluation _ _).obj n) _ _).symm ?_
  refine ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mpr ?_).some
  obtain ⟨hinj, hsurj⟩ := (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mp
    ⟨(isColimitMapCoconeCofanMkEquiv _ _ _) (isColimitOfPreserves ((evaluation _ _).obj n) h)⟩
  simp only [evaluation_obj_obj, evaluation_obj_map, Subfunctor.toFunctor_obj] at hinj hsurj ⊢
  -- The restricted inclusion of `j` sends `x` to the image of `x` under `f j`.
  have hS (j : J) (x : (S.preimage (f j)).obj n) :
      ((S.fromPreimage (f j)).app n x).val = (f j).app n x.val := by
    simpa only [NatTrans.comp_app, Subfunctor.ι_app, types_comp_apply, ConcreteCategory.hom_ofHom,
      TypeCat.Fun.coe_mk] using congr_arg (fun g ↦ g.app n x) (S.fromPreimage_ι (f j))
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨j₁, x₁⟩ := z₁
    obtain ⟨j₂, x₂⟩ := z₂
    have hz' := congr_arg Subtype.val hz
    simp only [CofanTypes.fromSigma, Cofan.cofanTypes_ι, cofan_mk_inj, hS] at hz'
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp (@hinj ⟨j₁, x₁.val⟩ ⟨j₂, x₂.val⟩ (by
      simp only [CofanTypes.fromSigma, Cofan.cofanTypes_ι, cofan_mk_inj]
      exact hz'))
    rw [Subtype.ext (eq_of_heq hx)]
  · obtain ⟨⟨j, x⟩, hx⟩ := hsurj y.val
    simp only [CofanTypes.fromSigma, Cofan.cofanTypes_ι, cofan_mk_inj] at hx
    have hxS : x ∈ (S.preimage (f j)).obj n := by
      rw [preimage_obj, Set.mem_preimage, hx]
      exact y.property
    refine ⟨⟨j, ⟨x, hxS⟩⟩, Subtype.ext ?_⟩
    simp only [CofanTypes.fromSigma, Cofan.cofanTypes_ι, cofan_mk_inj, hS]
    exact hx

end SSet.Subcomplex
