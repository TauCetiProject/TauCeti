/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.Algebra.Category.ModuleCat.ReducedFree
public import TauCeti.AlgebraicTopology.DoldKan.Degenerate
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.AlgebraicTopology.SimplicialObject.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic

/-!
# The reduced homology of a simplicial pointed set

The reduced chains of a simplicial pointed set `X`, with coefficients in a ring `k`, are the reduced
free `k`-modules on the pointed sets `Xₙ`, with the alternating sum of the faces as differential.
Their homology is the reduced homology of `X`. The reduced homology of a cyclic pointed set is that
of its underlying simplicial pointed set.

## Main definitions

* `CategoryTheory.SimplicialObject.reducedHomology k n`: the reduced homology in degree `n`, as a
  functor on simplicial pointed sets.

Reduced homology preserves the colimits of every shape whose colimits of `k`-modules are exact, such
as coproducts and filtered colimits.

## Main results

* `CategoryTheory.SimplicialObject.degenerateChains_comp_reducedFree`: the degenerate reduced chains
  are spanned by the degenerate simplices.
* `CategoryTheory.SimplicialObject.isZero_reducedHomology_of_isWeaklyContractible`: the reduced
  homology of a weakly contractible simplicial pointed set is zero.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace CategoryTheory.SimplicialObject

variable (k : Type u) [Ring k] (n : ℕ)

/-- The reduced homology in degree `n`, with coefficients in `k`, of a simplicial pointed set: the
homology of the chain complex of its reduced free `k`-modules with the alternating sum of the faces
as differential. -/
abbrev reducedHomology : SimplicialObject Pointed.{u} ⥤ ModuleCat.{u} k :=
  ((SimplicialObject.whiskering _ _).obj (ModuleCat.reducedFree k) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _) ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Reduced homology preserves the colimits of every shape whose colimits of modules are exact. -/
instance {J : Type*} [Category* J] [HasColimitsOfShape J Pointed.{u}]
    [HasColimitsOfShape J (ModuleCat.{u} k)] [HasExactColimitsOfShape J (ModuleCat.{u} k)] :
    PreservesColimitsOfShape J (reducedHomology k n) :=
  have : PreservesColimitsOfShape J ((SimplicialObject.whiskering _ _).obj
      (ModuleCat.reducedFree k) ⋙ AlgebraicTopology.alternatingFaceMapComplex _) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun m ↦
      -- By definition, the term of degree `m` is the reduced free module on the `m`-simplices.
      inferInstanceAs (PreservesColimitsOfShape _
        ((evaluation _ Pointed.{u}).obj (op ⦋m⦌) ⋙ ModuleCat.reducedFree k))
  comp_preservesColimitsOfShape _ _

/-! ### Degenerate reduced chains -/

open ModuleCat in
/-- The degenerate chains of the reduced free simplicial module on a simplicial pointed set are
spanned by the degenerate simplices. -/
lemma degenerateChains_comp_reducedFree (X : SimplicialObject Pointed.{u}) (m : ℕ) :
    SimplicialObject.degenerateChains (X ⋙ reducedFree k) (m + 1) =
      Submodule.span k (M := (reducedFree k).obj (X _⦋m + 1⦌))
        (reducedFreeMk '' ⋃ i, Set.range (X.σ i).toFun) := by
  rw [Set.image_iUnion, Submodule.span_iUnion]
  -- The degeneracies of `X ⋙ reducedFree k` are the images of those of `X` by definition.
  exact (degenerateChains_succ _ m).trans (iSup_congr fun i ↦ range_reducedFree_map k (X.σ i))

/-- If every simplex of degree `m + 1` of a simplicial pointed set is degenerate, then so is every
reduced chain. -/
lemma degenerateChains_comp_reducedFree_eq_top (X : SimplicialObject Pointed.{u}) {m : ℕ}
    (h : ∀ z, ∃ i y, (X.σ (n := m) i).toFun y = z) :
    SimplicialObject.degenerateChains (X ⋙ ModuleCat.reducedFree k) (m + 1) = ⊤ := by
  have : (⋃ i, Set.range (X.σ (n := m) i).toFun) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 (h z)
  rw [degenerateChains_comp_reducedFree, this, Set.image_univ]
  exact ModuleCat.span_range_reducedFreeMk k _

/-! ### Weakly contractible simplicial pointed sets -/

section WeaklyContractible

open ModuleCat

/-- The natural map from the reduced free module on a pointed type `X` to the free module on `X`
sending the generator of `x` to the difference of `x` and the basepoint. -/
private def reducedFreeToFree : reducedFree k ⟶ forget Pointed ⋙ free k where
  app X := reducedFreeDesc (M := (free k).obj X)
    ⟨fun x ↦ (freeMk x - freeMk X.point : (free k).obj X),
      sub_self (freeMk X.point : (free k).obj X)⟩
  naturality X Y f := reducedFree_hom_ext fun x ↦ by
    have h : ((free k).map ((forget Pointed).map f)).hom (freeMk X.point) = freeMk Y.point :=
      (free_map_apply _ _).trans (congrArg freeMk f.map_point)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, reducedFree_map_mk, reducedFreeDesc_mk]
    exact ((map_sub _ _ _).trans (congrArg₂ (· - ·) (free_map_apply _ x) h)).symm

variable {k} in
/-- The linear map out of the free module given by a map `φ` of types sends the image of the
generator of `x` under `reducedFreeToFree` to the difference of the values of `φ` at `x` and at the
basepoint. -/
private lemma reducedFreeToFree_comp_counit_mk {X : Pointed.{u}} {M : ModuleCat.{u} k}
    (φ : (forget Pointed).obj X ⟶ (forget (ModuleCat k)).obj M) (x : X) :
    ((reducedFreeToFree k).app X ≫ (free k).map φ ≫ (adj k).counit.app M).hom (reducedFreeMk x) =
      (φ x - φ X.point : M) := by
  have h (y : X) : ((free k).map φ ≫ (adj k).counit.app M).hom (freeMk y) = φ y := by
    simp [adj, freeHomEquiv]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, reducedFreeToFree, reducedFreeDesc_mk]
  exact (map_sub _ _ _).trans (congrArg₂ _ (h x) (h X.point))

/-- The reduced homology of a weakly contractible simplicial pointed set `X` is zero. -/
theorem isZero_reducedHomology_of_isWeaklyContractible (X : SimplicialObject Pointed.{u})
    [SSet.IsWeaklyContractible (X ⋙ forget Pointed)] : IsZero ((reducedHomology k n).obj X) := by
  -- The map from `X` to its reduced chains sending a simplex to its generator is homotopic to a
  -- constant map, so the linear extensions of the two maps are homotopic. On the differences of a
  -- simplex and the basepoint they are the identity and zero.
  let M : SimplicialObject (ModuleCat.{u} k) := X ⋙ reducedFree k
  let f : X ⋙ forget Pointed ⟶ M ⋙ forget (ModuleCat k) :=
    { app m := ↾fun x ↦ reducedFreeMk (R := k) (X := X.obj m) x
      naturality m m' g := by
        ext x
        exact (reducedFree_map_mk (X.map g) x).symm }
  obtain ⟨z, ⟨H⟩⟩ := SSet.IsWeaklyContractible.exists_homotopy_const f
  let H' := ((H.toSimplicialObjectHomotopy.whiskerRight (free k)).postcomp
    (Functor.whiskerLeft M (adj k).counit)).precomp (Functor.whiskerLeft X (reducedFreeToFree k))
  have h := ((H'.congrLeft (f' := 0) ?_).congrRight (g' := 𝟙 M) ?_).map_homology_eq n
  · rw [Functor.map_zero, Functor.map_zero, Functor.map_id, Functor.map_id] at h
    exact (IsZero.iff_id_eq_zero _).2 h.symm
  · refine NatTrans.ext (funext fun m ↦ ?_)
    refine reducedFree_hom_ext fun x ↦ (reducedFreeToFree_comp_counit_mk _ x).trans ?_
    exact sub_self _
  · refine NatTrans.ext (funext fun m ↦ ?_)
    refine reducedFree_hom_ext fun x ↦ (reducedFreeToFree_comp_counit_mk _ x).trans ?_
    exact (congrArg _ (reducedFreeMk_point (R := k))).trans (sub_zero _)

end WeaklyContractible

end CategoryTheory.SimplicialObject
