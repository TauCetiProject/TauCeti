/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.SweptAnnulus
public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Reparametrization

/-!
# Filling width along a moving family of loops

For each moving loop, integrate the product of its time and angular speeds over the time
interval and one angular period. A uniform upper bound on these integrals bounds the increase
of the family width. The comparison uses the same target metric at both times.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 19.23.
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] [IsRiemannianManifold I M]
  [TopologicalSpace P]

/-- If each loop motion is `C¹` on the closed time interval times the circle and its
`loopMotionAreaBound` is at most `A`, the family width increases by at most `A`.
The bound `loopMotionAreaBound` integrates the product of the time and angular speeds. -/
theorem familyFillingWidth_le_add_of_loopMotionAreaBound
    (F : ℝ → C(P, contractibleLoops M)) {s t : ℝ}
    (hF : ∀ p, ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) I 1
      (fun z : ℝ × Circle ↦ (F z.1 p).val z.2) (uIcc s t ×ˢ univ))
    {A : ℝ≥0∞}
    (hA : ∀ p, Manifold.loopMotionAreaBound (I := I) (fun z ↦ (F z.1 p).val z.2) s t ≤ A) :
    familyFillingWidth I (F t) ≤ familyFillingWidth I (F s) + A := by
  apply familyFillingWidth_le_iff.2
  intro p
  rw [fillingArea_comp_sphereHomeomorphCircle]
  have hs := fillingArea_le_familyFillingWidth (I := I) (F s) p
  rw [fillingArea_comp_sphereHomeomorphCircle] at hs
  exact (Manifold.fillingArea_le_add_loopMotionAreaBound (hF p)).trans
    (add_le_add hs (hA p))

end TauCeti
