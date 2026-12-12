/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Postcomp
import TauCeti.Geometry.Manifold.Riemannian.Rademacher
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Postcomposition of Lipschitz fillings

A Lipschitz outer map sends a spanning disk to a spanning disk with the
postcomposed boundary parametrization. A differential bound on the outer
map then bounds the filling area.
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold NNReal

namespace TauCeti

/-- A Lipschitz target map takes a Lipschitz filling to a Lipschitz filling
of the postcomposed boundary. -/
theorem IsLipschitzFilling.postcomp {F M N : Type*} [NormedAddCommGroup F]
    [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    {γ : sphere (0 : F) 1 → M} {f : F → M} (hf : IsLipschitzFilling γ f)
    {g : M → N} {K : ℝ≥0} (hg : LipschitzWith K g) :
    IsLipschitzFilling (g ∘ γ) (g ∘ f) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith
  exact ⟨⟨K * L, hg.comp_lipschitzOnWith hL⟩, fun x ↦ congrArg g (hf.apply_eq x)⟩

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

/-- For a Lipschitz filling, a differentiable outer map scales the area by at most
the differential bound to the power of the dimension of the filling domain. -/
theorem IsLipschitzFilling.parametricAreaOn_postcomp_le {γ : sphere (0 : F) 1 → M}
    {f : F → M} (hf : IsLipschitzFilling γ f) {g : M → N} {C : ℝ≥0}
    (hg : MDifferentiable I J g) (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) :
    parametricAreaOn J (g ∘ f) (closedBall 0 1) ≤
      (C : ℝ≥0∞) ^ Module.finrank ℝ F * parametricAreaOn I f (closedBall 0 1) := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith
  have hball : ∀ᵐ x ∂(volume : Measure F), x ∈ closedBall (0 : F) 1 ↔ x ∈ ball (0 : F) 1 := by
    have hs := measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_sphere_of_ne_zero (volume : Measure F) 0 one_ne_zero)
    filter_upwards [hs] with x hx
    have hne : dist x 0 ≠ 1 := fun h ↦ hx (mem_sphere.2 h)
    simp only [mem_closedBall, mem_ball]
    exact ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩
  have hdiff := (hK.mono ball_subset_closedBall).locallyLipschitzOn.ae_restrict_mdifferentiableAt
    (I := I) isOpen_ball (μ := volume)
  rw [← Measure.restrict_congr_set hball] at hdiff
  exact TauCeti.parametricAreaOn_postcomp_le
    (hdiff.mono fun x hx ↦ ⟨hx, hg (f x), hC (f x)⟩)

/-- A Lipschitz differentiable target map controls the filling area of the postcomposed boundary.
If the area multiplier vanishes, a source filling suffices for the comparison. -/
theorem fillingArea_postcomp_le {γ : sphere (0 : F) 1 → M} {g : M → N} {K C : ℝ≥0}
    (hLip : LipschitzWith K g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ))
    (hfill : (C : ℝ≥0∞) ^ Module.finrank ℝ F = 0 → ∃ f, IsLipschitzFilling γ f) :
    fillingArea J (g ∘ γ) ≤ (C : ℝ≥0∞) ^ Module.finrank ℝ F * fillingArea I γ := by
  have hle (f : F → M) (hf : IsLipschitzFilling γ f) :=
    (fillingArea_le (hf.postcomp hLip)).trans (hf.parametricAreaOn_postcomp_le hg hC)
  by_cases hzero : (C : ℝ≥0∞) ^ Module.finrank ℝ F = 0
  · obtain ⟨f, hf⟩ := hfill hzero
    simpa only [hzero, zero_mul] using hle f hf
  · have hpowTop : ((C : ℝ≥0∞) ^ Module.finrank ℝ F) ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.coe_ne_top
    simp only [fillingArea_def (I := I), ENNReal.mul_iInf_of_ne hzero hpowTop]
    exact le_iInf fun f ↦ le_iInf fun hf ↦ hle f hf

end TauCeti
