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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Data.Set.Restrict
import Mathlib.Logic.Equiv.Sigma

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
def isColimitCofanOfPreimage {J : Type w} {X : SSet.{u}} {Y : J → SSet.{u}}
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
  let T := (fun z : Σ j, (Y j).obj n ↦ (f z.fst).app n z.snd) ⁻¹' S.obj n
  have hT : Set.univ.sigma (fun j ↦ Sigma.mk j ⁻¹' T) = T :=
    Set.univ_sigma_preimage_mk T
  let e : (Σ j, (S.preimage (f j)).obj n) ≃ T :=
    (Equiv.sigmaCongrLeft (Equiv.Set.univ J)).symm.trans <|
      (Equiv.Set.sigma Set.univ (fun j ↦ Sigma.mk j ⁻¹' T)).symm.trans (Set.equivOfEq hT)
  have he (z : Σ j, (S.preimage (f j)).obj n) : (e z).val = ⟨z.fst, z.snd.val⟩ := by
    obtain ⟨j, x⟩ := z
    rfl
  have hc : (fun z : Σ j, (S.preimage (f j)).obj n ↦
      (⟨(f z.fst).app n z.snd.val, z.snd.property⟩ : S.obj n)) =
      (S.obj n).restrictPreimage (fun z : Σ j, (Y j).obj n ↦ (f z.fst).app n z.snd) ∘ e := by
    funext z
    exact Subtype.ext (congrArg (fun y : Σ j, (Y j).obj n ↦ (f y.fst).app n y.snd) (he z).symm)
  -- Evaluation and the cofan map in Type give the subtype-valued function on the left of hc.
  change Function.Bijective (fun z : Σ j, (S.preimage (f j)).obj n ↦
    (⟨(f z.fst).app n z.snd.val, z.snd.property⟩ : S.obj n))
  rw [hc]
  exact (hb.restrictPreimage (S.obj n)).comp e.bijective

end SSet.Subcomplex
