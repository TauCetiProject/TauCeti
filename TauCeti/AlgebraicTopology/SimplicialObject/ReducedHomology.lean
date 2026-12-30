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
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits

/-!
# The reduced homology of a simplicial pointed set

The reduced chains of a simplicial pointed set `X`, with coefficients in a ring `k`, are the reduced
free `k`-modules on the pointed sets `Xₙ`, with the alternating sum of the faces as differential.
Their homology is the reduced homology of `X`. The reduced homology of a cyclic pointed set is that
of its underlying simplicial pointed set.

## Main definitions

* `CategoryTheory.SimplicialObject.reducedChains k`: the complex of reduced chains, as a functor on
  simplicial pointed sets.
* `CategoryTheory.SimplicialObject.reducedHomology k n`: the reduced homology in degree `n`, as a
  functor on simplicial pointed sets.

Reduced homology preserves the colimits of every shape whose colimits of `k`-modules are exact, such
as coproducts and filtered colimits.

## Main results

* `CategoryTheory.SimplicialObject.degenerateChains_comp_reducedFree`: the degenerate reduced chains
  are spanned by the degenerate simplices.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace CategoryTheory.SimplicialObject

variable (k : Type u) [Ring k] (n : ℕ)

/-- The complex of reduced chains, with coefficients in `k`, of a simplicial pointed set: its
reduced free `k`-modules with the alternating sum of the faces as differential. -/
abbrev reducedChains : SimplicialObject Pointed.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (SimplicialObject.whiskering _ _).obj (ModuleCat.reducedFree k) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _

/-- The reduced homology in degree `n`, with coefficients in `k`, of a simplicial pointed set: the
homology of the complex of its reduced chains. -/
abbrev reducedHomology : SimplicialObject Pointed.{u} ⥤ ModuleCat.{u} k :=
  reducedChains k ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Reduced homology preserves the colimits of every shape whose colimits of modules are exact. -/
instance {J : Type*} [Category* J] [HasColimitsOfShape J Pointed.{u}]
    [HasColimitsOfShape J (ModuleCat.{u} k)] [HasExactColimitsOfShape J (ModuleCat.{u} k)] :
    PreservesColimitsOfShape J (reducedHomology k n) :=
  have : PreservesColimitsOfShape J (reducedChains k) :=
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

end CategoryTheory.SimplicialObject
