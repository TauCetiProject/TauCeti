/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree
public import TauCeti.Probability.MarkovBranching.ScaledTree

/-!
# Unordered rooted trees as measured metric spaces

`TauCeti.ButcherTree.sampleClass` is the rooted Gromov–Hausdorff–Prokhorov class of
a unit-edge tree with uniform vertex or leaf sampling. Both conventions retain all
vertices. The class is independent of the plane representative by
`TauCeti.ScaledTree.exists_isometryEquiv_of_forgetPlane_eq`.
-/

public noncomputable section

namespace TauCeti

open PlaneTree (equivOrderedTree)

namespace ButcherTree

/-- The rooted measured isometry class of an unordered shape, with unit edges
and a uniform sample from its vertices or leaves. -/
def sampleClass (b : Size) (τ : ButcherTree) : RootedGHPSpace :=
  let t := equivOrderedTree.symm τ.out
  toRootedGHPSpace (ScaledTree t 1) (ScaledTree.root t 1) (ScaledTree.sampleMeasure t b)

/-- The class can be computed on any plane representative, in either sampling convention. -/
theorem sampleClass_forgetPlane (b : Size) (t : PlaneTree Unit) :
    sampleClass b t.forgetPlane = toRootedGHPSpace (ScaledTree t 1) (ScaledTree.root t 1)
      (ScaledTree.sampleMeasure t b) := by
  have h : (equivOrderedTree.symm t.forgetPlane.out).forgetPlane = t.forgetPlane := by
    simp [PlaneTree.forgetPlane_eq_mk]
  obtain ⟨e, hr, hm⟩ := ScaledTree.exists_isometryEquiv_of_forgetPlane_eq h
  unfold sampleClass
  exact toRootedGHPSpace_eq_toRootedGHPSpace_iff.mpr ⟨e, hm b, hr⟩

/-- In the vertex convention the class is the plane tree class with unit edges. -/
@[simp] theorem sampleClass_vertices_forgetPlane (t : PlaneTree Unit) :
    sampleClass .vertices t.forgetPlane = scaledTreeClass t 1 := by
  rw [sampleClass_forgetPlane, ScaledTree.sampleMeasure_vertices, scaledTreeClass_def]

end ButcherTree

end TauCeti
