/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Simplices of colimits of simplicial sets

Colimits of simplicial sets are computed degreewise, since evaluation at each degree is a left
adjoint. This file records the resulting descriptions of the simplices of a colimit cocone: every
simplex of the cocone point comes from some stage of the diagram, and for a filtered diagram two
simplices of the same stage become equal in the colimit exactly when they become equal at a later
stage. No colimit-existence hypothesis is needed, and the diagram may have any size.

## Main results

* `SSet.exists_ι_app_eq_of_isColimit`: every simplex of a colimit comes from some stage.
* `SSet.ι_app_eq_ι_app_iff_of_isColimit`: in a filtered colimit, two simplices of a stage have the
  same image exactly when they agree at a later stage.
* `SSet.ι_app_map_app`: the image of a simplex in the cocone point does not change when the
  simplex is first pushed to a later stage.
* `SSet.iSup_range_map_yonedaEquiv_symm_eq_top`: preservation of the cover by
  nondegenerate standard simplices under functors preserving epimorphisms and
  the corresponding coproduct.

The standard-simplex cover is the one used by Joël Riou in Mathlib's
`SSet.Finite.exists_epi_from_isCardinalPresentable`.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

variable {J : Type*} [Category* J] {F : J ⥤ SSet.{u}} {c : Cocone F}

/-- The image of a simplex of `F.obj j` in the cocone point does not change when the simplex is
first pushed to `F.obj k` along `f : j ⟶ k`. -/
@[simp]
lemma ι_app_map_app {j k : J} (f : j ⟶ k) {m : ℕ} (x : (F.obj j) _⦋m⦌) :
    dsimp% (c.ι.app k).app _ ((F.map f).app _ x) = (c.ι.app j).app _ x := by
  rw [← c.w f]
  rfl

variable (hc : IsColimit c)

include hc in
/-- Every simplex of a colimit of simplicial sets comes from some stage of the diagram. -/
lemma exists_ι_app_eq_of_isColimit {m : ℕ} (x : c.pt _⦋m⦌) :
    ∃ j y, (c.ι.app j).app _ y = x :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋m⦌)) hc) x

include hc in
/-- In a filtered colimit of simplicial sets, two simplices of the same stage have the same image
exactly when they agree at some later stage. -/
lemma ι_app_eq_ι_app_iff_of_isColimit [IsFilteredOrEmpty J] {m : ℕ} {j : J}
    (x y : (F.obj j) _⦋m⦌) :
    (c.ι.app j).app _ x = (c.ι.app j).app _ y ↔
      ∃ (k : J) (f : j ⟶ k), (F.map f).app _ x = (F.map f).app _ y :=
  Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋m⦌)) hc) x y

/-- A functor preserving epimorphisms and the coproduct indexed by the
nondegenerate simplices carries the standard-simplex cover to a jointly
surjective family. -/
lemma iSup_range_map_yonedaEquiv_symm_eq_top (X : SSet.{u}) (G : SSet.{u} ⥤ SSet.{u})
    [G.PreservesEpimorphisms]
    [PreservesColimitsOfShape (Discrete X.N) G] :
    ⨆ s : X.N, Subcomplex.range (G.map (yonedaEquiv.symm s.simplex)) = ⊤ := by
  let p : (∐ fun s : X.N ↦ Δ[s.dim]) ⟶ X :=
    Sigma.desc (fun s ↦ yonedaEquiv.symm s.simplex)
  have : Epi p := by
    simp only [← Subcomplex.range_eq_top_iff, p, range_eq_iSup_sigma_ι,
      colimit.ι_desc, Cofan.mk_ι_app, ← N.iSup_subcomplex_eq_top,
      Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  have hp := (Subcomplex.range_eq_top_iff (G.map p)).mpr inferInstance
  rw [range_eq_iSup_of_isColimit
    (isColimitOfPreserves G (coproductIsCoproduct (fun s : X.N ↦ Δ[s.dim])))] at hp
  apply top_unique
  rw [← hp]
  refine iSup_le fun j ↦ ?_
  simpa only [Functor.mapCocone_ι_app, ← G.map_comp, p, colimit.ι_desc,
    Cofan.mk_ι_app] using
      (le_iSup (fun s : X.N ↦ Subcomplex.range (G.map (yonedaEquiv.symm s.simplex))) j.as)

end SSet
