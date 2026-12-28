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
public import Mathlib.CategoryTheory.Limits.Filtered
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

For a quasicompact sheaf of sets `U`, morphisms out of the free abelian sheaf `ℤ[U]` commute with
small direct sums. Morphisms `ℤ[U] ⟶ F` are the sections of `F` over `U`, so this says that sections
of abelian sheaves over `U` commute with small direct sums. It is the degree-zero input for the
compactness of `ℤ[U]` in the derived category when `U` is moreover weakly contractible. The same
holds for the free sheaf on `U` with values in any preadditive category with a right adjoint
functor to types that preserves filtered colimits and sheafification.

## Main results

* `CategoryTheory.Sheaf.isCompactForCoproducts_composeAndSheafify_obj`: the free sheaf on `U` with
  values in such a preadditive category is compact for coproducts.
* `CategoryTheory.Sheaf.isCompactForCoproducts_composeAndSheafify_free_obj`: `ℤ[U]` is compact for
  coproducts.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, the proof of Proposition 3.2.3.
-/

public section

universe v u

open CategoryTheory Limits Opposite TauCeti TauCeti.Topos

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let `G` be left adjoint to a functor `F : A ⥤ Type (max u v)` from a preadditive category, and
let `F` preserve filtered colimits and sheafification. For a quasicompact sheaf of sets `U`,
the free sheaf on `U` with values in `A` is compact for coproducts. -/
theorem isCompactForCoproducts_composeAndSheafify_obj {A : Type*} [Category.{max u v} A]
    [Preadditive A] {F : A ⥤ Type (max u v)} {G : Type (max u v) ⥤ A}
    [HasWeakSheafify J A] [J.PreservesSheafification F]
    [HasFiniteCoproducts A] [HasFilteredColimitsOfSize.{max u v, max u v} A]
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F]
    (U : Sheaf J (Type (max u v))) (adj : G ⊣ F)
    (hU : IsQuasicompact U) :
    IsCompactForCoproducts ((composeAndSheafify J G).obj U) := by
  classical
  have := adj.isRightAdjoint
  have : HasCoproducts.{max u v} A := hasCoproducts_of_finite_and_filtered
  refine (isCompactForCoproducts_iff_surjective _).2 fun I X _ f ↦ ?_
  let adj := Sheaf.adjunction J adj
  have := F.preservesColimitsOfShape_sheafCompose_of_preservesSheafification (J := J)
    (Finset (Discrete I))
  have hc := isColimitOfPreserves (sheafCompose J F)
    (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone X)
  have (s : Finset (Discrete I)) : HasColimitsOfShape (Discrete s) (Sheaf J A) :=
    hasColimitsOfShape_discrete _ _
  let incl (s : Finset (Discrete I)) : (∐ fun x : s ↦ X x.val.as) ⟶ ∐ X :=
    Sigma.desc fun x ↦ Sigma.ι X x.val.as
  -- The legs of the cocone of finite subsums are by definition the inclusions `incl s`.
  have hincl (s : Finset (Discrete I)) :
      (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone X).ι.app s = incl s := rfl
  have (s : Finset (Discrete I)) : Mono (incl s) := by
    have : HasColimitsOfShape (Discrete ((Set.range fun x : s ↦ x.val.as)ᶜ : Set I))
        (Sheaf J A) := Sheaf.instHasColimitsOfShape
    exact MonoCoprod.mono_of_injective' X (fun x : s ↦ x.val.as)
      fun x y h ↦ Subtype.ext (Discrete.ext h)
  have := Functor.preservesMonomorphisms_of_adjunction adj
  have (s : Finset (Discrete I)) : Mono (((sheafCompose J F).mapCocone
      (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone X)).ι.app s) := by
    rw [Functor.mapCocone_ι_app, hincl]
    exact (sheafCompose J F).map_mono (incl s)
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

/-- For a quasicompact sheaf of sets `U`, the free abelian sheaf `ℤ[U]` is compact for
coproducts. -/
theorem isCompactForCoproducts_composeAndSheafify_free_obj (U : Sheaf J (Type (max u v)))
    (hU : IsQuasicompact U) :
    IsCompactForCoproducts ((composeAndSheafify J AddCommGrpCat.free).obj U) :=
  isCompactForCoproducts_composeAndSheafify_obj U AddCommGrpCat.adj hU

end CategoryTheory.Sheaf
