/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.ConstRepresentability

/-!
# Distinguishing the twists on the projective line

The integer-indexed coproduct of the base maps to the relative Picard fppf sheaf of the
projective line, using the twisting sheaf of the corresponding index on each summand.
This map is injective on all test schemes because the twists have distinct degrees over
every residue field.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (k : Type u) [Field k]

local notation "π" => (projectiveLine k ↘ Spec (CommRingCat.of k))

/-- The degree of the sheaf section attached to the `n`th twist is `n`. -/
theorem ofLineBundleClass_twistingSheafClass_mem_relativePicardDegreeFppfSubfunctor (n : ℤ) :
    picardSheafPoints.ofLineBundleClass π (Additive.ofMul (twistingSheafClass k n)) ∈
      (relativePicardDegreeFppfSubfunctor π n).obj (op (Over.mk (𝟙 (Spec (.of k))))) :=
  (picardSheafPoints.ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff
    (twistingSheafClass k n)).mpr (eulerDegree_twistingSheafClass k n)

/-- The projective-line Picard map from the degree coproduct is injective on each test scheme. -/
theorem relativePicardCoproductMap_app_injective (T : Over (Spec (.of k))) :
    Function.Injective ((relativePicardCoproductMap k).app (op T)) := by
  rw [relativePicardCoproductMap_eq_picardSectionCoproductMap]
  exact picardSectionCoproductMap_app_injective_of_degree π _
    (ofLineBundleClass_twistingSheafClass_mem_relativePicardDegreeFppfSubfunctor k) T

end

end TauCeti.AlgebraicGeometry.projectiveLine
