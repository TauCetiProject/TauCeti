/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import TauCeti.RepresentationTheory.Continuous.RotationWeight.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.FiniteIsotypic
import TauCeti.RepresentationTheory.Continuous.RotationWeight.Finite

/-!
# Finite-dimensional weight spaces of the rotations consist of smooth vectors

Let `π` be a strongly continuous representation of a real Lie group `G` on a complex Banach space,
and let `j : SL(2, ℝ) → G` be a continuous homomorphism, such as the inclusion in `GL(2, ℝ)`. If the
space of the vectors `v` with `π(j(k_θ)) v = e^{imθ} v`, `k_θ = rotation θ`, is finite-dimensional,
its vectors are smooth for `G`
(`ContRepresentation.rotationWeightSpace_restrict_le_lieSmoothVectors`).
This is the case of the circle group, acting through the rotations, of
`ContRepresentation.weightSpace_restrict_le_lieSmoothVectors`.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §§2 and 4.1.
-/

public section

open TauCeti
open scoped ContDiff Manifold MatrixGroups

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V}

/-- **A finite-dimensional weight space of the rotations consists of smooth vectors**, for a
strongly continuous Banach representation of a Lie group `G` and a continuous homomorphism
`SL(2, ℝ) → G`. -/
theorem rotationWeightSpace_restrict_le_lieSmoothVectors (hπ : ∀ v, Continuous fun g ↦ π g v)
    {j : SL(2, ℝ) →* G} (hj : Continuous j) (m : ℤ)
    [FiniteDimensional ℂ ((π.restrict j).rotationWeightSpace m)] :
    (π.restrict j).rotationWeightSpace m ≤ lieSmoothVectors I π := by
  have hcomp : π.restrict (j.comp circleRotationSL) = (π.restrict j).restrict circleRotationSL :=
    DFunLike.ext _ _ fun z ↦ by simp only [restrict_apply, MonoidHom.comp_apply]
  have hspace : (π.restrict (j.comp circleRotationSL)).toRepresentation.weightSpace
      (Circle.coeHom.comp (zpowGroupHom m)) = (π.restrict j).rotationWeightSpace m := by
    rw [hcomp, weightSpace_restrict_circleRotationSL]
  have : FiniteDimensional ℂ ((π.restrict (j.comp circleRotationSL)).toRepresentation.weightSpace
      (Circle.coeHom.comp (zpowGroupHom m))) := by
    rwa [hspace]
  rw [← hspace]
  exact weightSpace_restrict_le_lieSmoothVectors (j := j.comp circleRotationSL) hπ
    (hj.comp continuous_circleRotationSL) _

end ContRepresentation
