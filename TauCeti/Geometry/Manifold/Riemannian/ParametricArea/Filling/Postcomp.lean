/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz.Compact

/-!
# Postcomposition of Lipschitz fillings

A locally Lipschitz outer map is Lipschitz on the compact preconnected image of
each spanning disk. If the outer map is differentiable with bounded differential,
the bound controls the area of the postcomposed disk and the infimum over
fillings of its boundary.

## References

* [`m67PostcomposeDisk` and `m67PostcomposeDisk_area_le`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/Transport/Event/Geometry.lean#L20).
* The filling-area step of [`m67_family_width_transport`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/Transport/EventWidthTransport.lean#L31).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {F E E' H H' M N : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (TangentSpace J : N → Type _)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- A locally Lipschitz differentiable map with differential norm everywhere at most `C` bounds
the filling area of the postcomposed boundary by `C ^ dim F` times the source filling area.
If this multiplier vanishes, a source Lipschitz filling suffices for the comparison. -/
theorem _root_.LocallyLipschitz.fillingArea_postcomp_le
    {γ : sphere (0 : F) 1 → M} {g : M → N} {C : ℝ≥0}
    (hLip : LocallyLipschitz g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ))
    (hfill : (C : ℝ≥0∞) ^ Module.finrank ℝ F = 0 → ∃ f, IsLipschitzFilling γ f) :
    fillingArea J (g ∘ γ) ≤ (C : ℝ≥0∞) ^ Module.finrank ℝ F * fillingArea I γ := by
  have hpowTop : ((C : ℝ≥0∞) ^ Module.finrank ℝ F) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hnonempty (hzero : (C : ℝ≥0∞) ^ Module.finrank ℝ F = 0) :
      Nonempty {f : F → M // IsLipschitzFilling γ f} := by
    obtain ⟨f, hf⟩ := hfill hzero
    exact ⟨⟨f, hf⟩⟩
  have hInf : fillingArea I γ =
      ⨅ f : {f // IsLipschitzFilling γ f}, parametricAreaOn I f.val (closedBall 0 1) := by
    rw [fillingArea_def]
    exact iInf_subtype' (p := fun f : F → M ↦ IsLipschitzFilling γ f)
      (f := fun f _ ↦ parametricAreaOn I f (closedBall (0 : F) 1))
  rw [hInf,
    ENNReal.mul_iInf' (fun htop _ ↦ (hpowTop htop).elim) hnonempty]
  refine le_iInf fun f ↦ ?_
  obtain ⟨K, hK⟩ := f.property.exists_lipschitzOnWith
  have hcompact : IsCompact (f.val '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hK.continuousOn
  have hconnected : IsPreconnected (f.val '' closedBall 0 1) :=
    (convex_closedBall (0 : F) 1).isPreconnected.image _ hK.continuousOn
  obtain ⟨L, hL⟩ := hLip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact_isPreconnected
    hcompact hconnected
  exact (fillingArea_le (f.property.postcomp hL)).trans
    ((hK.mono ball_subset_closedBall).locallyLipschitzOn.parametricAreaOn_postcomp_le_closedBall
      (fun y _ ↦ hg y) (fun y _ ↦ hC y))

end TauCeti
