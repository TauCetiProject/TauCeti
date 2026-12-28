/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Annulus.Projection
public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic

/-!
# Projected filling width from product annuli

A uniform bound on the annular costs between lifts of two families bounds the increase
in filling width after projection. The lifted loops may have nonzero winding in the
first factor, so no filling disks in the product are required.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.7.
* [LeanEval annular transfer](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Deformation/Transfer/AnnularInfimum.lean).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Manifold
open scoped ENNReal Manifold TauCeti Topology

namespace TauCeti

variable {E E' H H' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [PseudoEMetricSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace J x)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N] [TopologicalSpace P]

/-- If the lifts obtained by adjoining the first components `c₀` and `c₁` can be joined
pointwise at annular cost at most `B`, the projected filling width can increase by at most
`B`. The bound has coefficient one for any metric on the first factor. -/
theorem _root_.ContinuousMap.familyFillingWidth_le_add_of_annularFillingArea_prod_le
    (F₀ F₁ : C(P, contractibleLoops N)) (c₀ c₁ : P → Circle → M) {B : ℝ≥0∞}
    (hB : ∀ p, annularFillingArea (I.prod J)
      (fun z : Circle ↦ (c₀ p z, (F₀ p).val z))
      (fun z : Circle ↦ (c₁ p z, (F₁ p).val z)) ≤ B) :
    familyFillingWidth J F₁ ≤ familyFillingWidth J F₀ + B := by
  refine familyFillingWidth_le_iff.2 fun p ↦ ?_
  exact (fillingArea_snd_le_add_annularFillingArea
    ((fun z ↦ (c₀ p z, (F₀ p).val z)) ∘ EuclideanSpace.sphereHomeomorphCircle)
    ((fun z ↦ (c₁ p z, (F₁ p).val z)) ∘ EuclideanSpace.sphereHomeomorphCircle)).trans
    (add_le_add (fillingArea_le_familyFillingWidth F₀ p) (by simpa using hB p))

end TauCeti
