/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exact limits and finite-colimit preservation in functor categories

A limit of finite-colimit-preserving functors preserves finite colimits if the
target has exact limits of the given shape.

A pointwise colimit of functors that preserve a given colimit also preserves it
(`CategoryTheory.Limits.preservesColimit_of_isColimit_mapCocone_evaluation`). No other colimits need
exist in the target.
-/

public section

open CategoryTheory

namespace CategoryTheory.Limits

/-- If limits of the given shape commute with finite colimits in the target,
the vertex of a limiting cone of finite-colimit-preserving functors also
preserves finite colimits. -/
theorem IsLimit.preservesFiniteColimits {B D I : Type*}
    [Category* B] [Category* D] [Category* I]
    [HasLimitsOfShape I D] [HasExactLimitsOfShape I D]
    {K : I ⥤ B ⥤ D} {t : Cone K} (ht : IsLimit t)
    (h : ∀ i, PreservesFiniteColimits (K.obj i)) : PreservesFiniteColimits t.pt := by
  have : PreservesFiniteColimits K.flip := preservesFiniteColimits_of_evaluation _ h
  let e := ht.conePointUniqueUpToIso (limit.isLimit K) ≪≫ limitIsoFlipCompLim K
  exact preservesFiniteColimits_of_natIso e.symm

/-- If the functor `c.pt` is a pointwise colimit of the functors `G.obj s`, with coprojections
`c.ι`, then it preserves every colimit that all the `G.obj s` preserve. -/
theorem preservesColimit_of_isColimit_mapCocone_evaluation {J S C D : Type*} [Category* J]
    [Category* S] [Category* C] [Category* D] {K : J ⥤ D} {G : S ⥤ D ⥤ C} (c : Cocone G)
    (hc : ∀ X, IsColimit (((evaluation D C).obj X).mapCocone c))
    [∀ s, PreservesColimit K (G.obj s)] : PreservesColimit K c.pt where
  preserves {e} he := by
    let d (t : Cocone (K ⋙ c.pt)) (s : S) : (G.obj s).obj e.pt ⟶ t.pt :=
      (isColimitOfPreserves (G.obj s) he).desc
        ⟨t.pt, { app j := (c.ι.app s).app (K.obj j) ≫ t.ι.app j
                 naturality _ _ u := by simpa using (c.ι.app s).app _ ≫= t.ι.naturality u }⟩
    have hd (t : Cocone (K ⋙ c.pt)) (s : S) (j : J) :
        (G.obj s).map (e.ι.app j) ≫ d t s = (c.ι.app s).app (K.obj j) ≫ t.ι.app j :=
      (isColimitOfPreserves (G.obj s) he).fac _ j
    let D (t : Cocone (K ⋙ c.pt)) : Cocone (G ⋙ (evaluation _ _).obj e.pt) :=
      ⟨t.pt, { app := d t
               naturality s s' f := (isColimitOfPreserves (G.obj s) he).hom_ext fun j ↦ by
                have h := congr($(c.w f).app (K.obj j))
                simp only [NatTrans.comp_app] at h
                simp [hd, NatTrans.naturality_assoc, reassoc_of% h] }⟩
    have hD (t : Cocone (K ⋙ c.pt)) (s : S) :
        (c.ι.app s).app e.pt ≫ (hc e.pt).desc (D t) = d t s := (hc e.pt).fac (D t) s
    refine ⟨{ desc t := (hc e.pt).desc (D t), fac t j := ?_, uniq t m hm := ?_ }⟩
    · refine (hc (K.obj j)).hom_ext fun s ↦ ?_
      simp [← NatTrans.naturality_assoc, hD, hd]
    · refine (hc e.pt).hom_ext fun s ↦ (isColimitOfPreserves (G.obj s) he).hom_ext fun j ↦ ?_
      have h := hm j
      simp only [Functor.mapCocone_ι_app] at h
      simp [hD, hd, h]

end CategoryTheory.Limits
