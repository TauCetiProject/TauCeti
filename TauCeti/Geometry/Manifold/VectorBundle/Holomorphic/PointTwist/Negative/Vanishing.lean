/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.Sections
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Section.Vanishing

/-!
# Vanishing conditions for negative twists

The images of the section inclusions depend only on the multiplicities of the points.
-/

public noncomputable section

open Bundle Filter
open scoped ContDiff Manifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)] [∀ z, TopologicalSpace (E z)]
  [FiberBundle F E] [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [VectorBundle ℂ F E]

variable (F E) in
/-- The section range of an effective divisor consists of sections vanishing to at least
the multiplicity at every point, independently of any choice of presentation. -/
theorem negDivisorTwistSectionRange_eq_vanishingSubmodule [DecidableEq X] (D : Multiset X) :
    negDivisorTwistSectionRange F E D = ContMDiffSection.vanishingSubmodule F E D.count := by
  ext s
  rw [mem_negDivisorTwistSectionRange, ContMDiffSection.mem_vanishingSubmodule]

variable (F E) in
/-- The image of the iterated twist consists of sections vanishing to at least the multiplicity
of every point in the list, including points that occur several times. -/
theorem range_iteratedNegPointTwistInclusion_eq_vanishingSubmodule [DecidableEq X]
    (x : X) (l : List X) :
    LinearMap.range (iteratedNegPointTwistInclusion (n := ω) F E x l) =
      ContMDiffSection.vanishingSubmodule F E (↑(l ++ [x]) : Multiset X).count := by
  have hp : (↑(x :: l) : Multiset X) = ↑(l ++ [x]) :=
    Multiset.coe_eq_coe.mpr (List.perm_append_comm (l₁ := [x]) (l₂ := l))
  rw [← negDivisorTwistSectionRange_coe_cons, hp,
    negDivisorTwistSectionRange_eq_vanishingSubmodule]

end TauCeti
