/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.LeftExact
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.CategoryTheory.Topos.Quasicompact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Preadditive.LiftToFinset
import TauCeti.CategoryTheory.Sites.Limits

/-!
# The free abelian sheaf on a quasicompact sheaf is compact

For a quasicompact sheaf of sets `U` on a small site, morphisms out of the free abelian sheaf `ℤ[U]`
commute with small direct sums.

## Main results

* `CategoryTheory.Sheaf.isCompactForCoproducts_composeAndSheafify_free_obj`: `ℤ[U]` is compact for
  coproducts.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Proposition 3.2.3.
-/

public section

universe v

open CategoryTheory Limits Opposite TauCeti TauCeti.Topos

namespace CategoryTheory.Sheaf

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}

/-- For a quasicompact sheaf of
sets `U`, the free abelian sheaf `ℤ[U]` is compact for coproducts. -/
theorem isCompactForCoproducts_composeAndSheafify_free_obj (U : Sheaf J (Type v))
    (hU : IsQuasicompact U) :
    IsCompactForCoproducts ((composeAndSheafify J AddCommGrpCat.free).obj U) := by
  classical
  refine (isCompactForCoproducts_iff_surjective _).2 fun I X _ f ↦ ?_
  let adj := Sheaf.adjunction J AddCommGrpCat.adj.{v}
  have := preservesColimitsOfShape_sheafCompose_of_preservesSheafification (J := J)
    (forget AddCommGrpCat.{v}) (Finset (Discrete I))
  have hc := isColimitOfPreserves (sheafCompose J (forget AddCommGrpCat.{v}))
    (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone X)
  have (s : Finset (Discrete I)) : HasColimitsOfShape (Discrete s) (Sheaf J AddCommGrpCat.{v}) :=
    hasColimitsOfShape_discrete _ _
  let incl (s : Finset (Discrete I)) : (∐ fun x : s ↦ X x.val.as) ⟶ ∐ X :=
    Sigma.desc fun x ↦ Sigma.ι X x.val.as
  -- The legs of the cocone of finite subsums are by definition the inclusions `incl s`.
  have hincl (s : Finset (Discrete I)) :
      (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone X).ι.app s = incl s := rfl
  have (s : Finset (Discrete I)) : Mono (incl s) := by
    have : HasColimitsOfShape (Discrete ((Set.range fun x : s ↦ x.val.as)ᶜ : Set I))
        (Sheaf J AddCommGrpCat.{v}) := Sheaf.instHasColimitsOfShape
    exact MonoCoprod.mono_of_injective' X (fun x : s ↦ x.val.as)
      fun x y h ↦ Subtype.ext (Discrete.ext h)
  have := Functor.preservesMonomorphisms_of_adjunction adj
  have (s : Finset (Discrete I)) : Mono (((sheafCompose J (forget AddCommGrpCat.{v})).mapCocone
      (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone X)).ι.app s) := by
    rw [Functor.mapCocone_ι_app, hincl]
    exact (sheafCompose J (forget AddCommGrpCat.{v})).map_mono (incl s)
  obtain ⟨s, g, hg⟩ := hU.exists_comp_ι_app_eq hc (adj.homEquiv U (∐ X) f)
  obtain ⟨g', hg'⟩ := (adj.homEquiv U (∐ fun x : s ↦ X x.val.as)).surjective g
  have hf : g' ≫ incl s = f := by
    apply (adj.homEquiv U (∐ X)).injective
    rw [adj.homEquiv_naturality_right, hg']
    rwa [Functor.mapCocone_ι_app, hincl] at hg
  have hid : ∑ i : s, Sigma.π (fun x : s ↦ X x.val.as) i ≫ Sigma.ι X i.val.as = incl s := by
    rw [← hincl, Finset.univ_eq_attach]
    exact (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone_ι_app_eq_sum X s).symm
  refine ⟨∑ i : s, DirectSum.of (fun j ↦ _ ⟶ X j) i.val.as (g' ≫ Sigma.π _ i), ?_⟩
  rw [map_sum, ← hf, ← hid, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sigmaComparisonAddHom_of, Category.assoc]

end CategoryTheory.Sheaf
