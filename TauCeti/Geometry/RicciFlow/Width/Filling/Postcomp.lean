/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
public import TauCeti.Topology.MappingSpace.FreeLoop.Postcomp
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Postcomp

/-!
# Postcomposition of filling widths

The family and homotopy-class widths of continuous null-loop families obey
the disk area bound under a Lipschitz comparison map. In particular, when the
differential stretches lengths by at most `1 + δ`, the resulting additive
width error at a finite reference width `w` is `(2 * δ + δ ^ 2) * w`.
When the target is a `C¹` manifold, a zero differential makes each image
loop constant and its constant disk has zero area.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Function Manifold MeasureTheory Metric
open scoped ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (TangentSpace J : N → Type _)] [TopologicalSpace P]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- A bound on the differential of a Lipschitz target map controls the filling width of the
postcomposed family by its square. At zero bound, each source loop needs a Lipschitz filling. -/
theorem familyFillingWidth_postcomp_le (g : C(M, N)) {K C : ℝ≥0}
    (hLip : LipschitzWith K g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M))
    (hfill : C = 0 → ∀ p, ∃ f,
      IsLipschitzFilling ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle) f) :
    familyFillingWidth J ((mapContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * familyFillingWidth I F := by
  apply familyFillingWidth_le_iff.2
  intro p
  let γ := (F p).val ∘ EuclideanSpace.sphereHomeomorphCircle
  have h := fillingArea_postcomp_le (γ := γ) hLip hg hC
    (fun hzero ↦ hfill (ENNReal.coe_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)) p)
  calc
    _ ≤ (C : ℝ≥0∞) ^ 2 * fillingArea I γ := by
      simpa only [γ, finrank_euclideanSpace_fin, ContinuousMap.comp_apply, coe_mapContractibleLoops,
        Function.comp_def] using h
    _ ≤ _ := by
      gcongr
      exact fillingArea_le_familyFillingWidth F p

/-- Postcomposition controls class width by sending homotopic representatives to representatives
of the image class. At zero bound, a source representative with fillable loops suffices. -/
theorem classFillingWidth_postcomp_le (g : C(M, N)) {K C : ℝ≥0}
    (hLip : LipschitzWith K g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M))
    (hfill : C = 0 → ∃ G, F.Homotopic G ∧ ∀ p, ∃ f,
      IsLipschitzFilling ((G p).val ∘ EuclideanSpace.sphereHomeomorphCircle) f) :
    classFillingWidth J ((mapContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * classFillingWidth I F := by
  by_cases hzero : C = 0
  · obtain ⟨G, hFG, hG⟩ := hfill hzero
    have h := (classFillingWidth_le_of_homotopic
      ((ContinuousMap.Homotopic.refl _).comp hFG)).trans
      (familyFillingWidth_postcomp_le g hLip hg hC G fun _ ↦ hG)
    simpa [hzero] using h
  · have hpow₀ : ((C : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero _ (ENNReal.coe_ne_zero.2 hzero)
    have hpowTop : ((C : ℝ≥0∞) ^ 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    simp only [classFillingWidth_eq_iInf (I := I), ENNReal.mul_iInf_of_ne hpow₀ hpowTop]
    refine le_iInf fun G ↦ le_iInf fun hFG ↦ ?_
    exact (classFillingWidth_le_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hFG)).trans
      (familyFillingWidth_postcomp_le g hLip hg hC G fun h ↦ (hzero h).elim)

section IsManifoldTarget

variable [IsManifold J 1 N]

omit [FiniteDimensional ℝ E] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem familyFillingWidth_postcomp_eq_zero_of_mfderiv_eq_zero
    (g : C(M, N)) (hg : MDifferentiable I J g) (hzero : ∀ x, mfderiv I J g x = 0)
    (F : C(P, contractibleLoops M)) :
    familyFillingWidth J ((mapContractibleLoops g).comp F) = 0 := by
  refine nonpos_iff_eq_zero.mp (familyFillingWidth_le_iff.mpr fun p ↦ ?_)
  let z := g ((F p).val 1)
  have hloc := (hg.isLocallyConstant_of_mfderiv_eq_zero hzero).comp_continuous (F p).val.continuous
  have hconst : (((mapContractibleLoops g).comp F p).val ∘
      EuclideanSpace.sphereHomeomorphCircle) = fun _ ↦ z := by
    funext x
    simpa only [ContinuousMap.comp_apply, coe_mapContractibleLoops, Function.comp_apply, z]
      using hloc.apply_eq_of_preconnectedSpace (EuclideanSpace.sphereHomeomorphCircle x) 1
  rw [hconst, fillingArea_const]

/-- For a `C¹` target manifold, the area bound controls family filling width
also at zero differential, where every image loop has a constant filling. -/
theorem familyFillingWidth_postcomp_le_of_isManifold (g : C(M, N)) {K C : ℝ≥0}
    (hLip : LipschitzWith K g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M)) :
    familyFillingWidth J ((mapContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * familyFillingWidth I F := by
  by_cases hzero : C = 0
  · subst C
    have hderiv (x : M) : mfderiv I J g x = 0 := by
      apply (ContinuousLinearMap.opNorm_zero_iff (mfderiv I J g x)).mp
      exact le_antisymm (by simpa only [NNReal.coe_zero] using hC x) (norm_nonneg _)
    rw [familyFillingWidth_postcomp_eq_zero_of_mfderiv_eq_zero g hg hderiv F]
    exact zero_le
  · exact familyFillingWidth_postcomp_le g hLip hg hC F fun h ↦ (hzero h).elim

/-- For a `C¹` target manifold, the class width obeys the squared differential
bound. At zero differential the given image family already has width zero. -/
theorem classFillingWidth_postcomp_le_of_isManifold (g : C(M, N)) {K C : ℝ≥0}
    (hLip : LipschitzWith K g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M)) :
    classFillingWidth J ((mapContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * classFillingWidth I F := by
  by_cases hzero : C = 0
  · subst C
    have hderiv (x : M) : mfderiv I J g x = 0 := by
      apply (ContinuousLinearMap.opNorm_zero_iff (mfderiv I J g x)).mp
      exact le_antisymm (by simpa only [NNReal.coe_zero] using hC x) (norm_nonneg _)
    exact (classFillingWidth_le _).trans
      ((familyFillingWidth_postcomp_eq_zero_of_mfderiv_eq_zero g hg hderiv F).trans_le zero_le)
  · exact classFillingWidth_postcomp_le g hLip hg hC F fun h ↦ (hzero h).elim

end IsManifoldTarget

/-- A post-event family homotopic to the image of a finite-width pre-event
family has finite class width. A differential bound of `1 + δ` gives the
explicit nonnegative additive error `(2 * δ + δ ^ 2) * w`, where `w` is the
pre-event class width in real numbers. For `δ = 0` this gives nonincrease. -/
theorem classFillingWidth_le_add_of_homotopic_postcomp (g : C(M, N)) {K δ : ℝ≥0}
    (hLip : LipschitzWith K g) (hg : MDifferentiable I J g)
    (hδ : ∀ x, ‖mfderiv I J g x‖ ≤ 1 + (δ : ℝ))
    {F : C(P, contractibleLoops M)} {G : C(P, contractibleLoops N)}
    (hFG : ((mapContractibleLoops g).comp F).Homotopic G) (hF : classFillingWidth I F ≠ ⊤) :
    classFillingWidth J G ≠ ⊤ ∧
      (classFillingWidth J G).toReal ≤ (classFillingWidth I F).toReal +
        (2 * (δ : ℝ) + (δ : ℝ) ^ 2) * (classFillingWidth I F).toReal := by
  let C : ℝ≥0 := 1 + δ
  have hC : C ≠ 0 := by positivity
  have h : classFillingWidth J G ≤ (C : ℝ≥0∞) ^ 2 * classFillingWidth I F := by
    rw [← classFillingWidth_eq_of_homotopic hFG]
    exact classFillingWidth_postcomp_le g hLip hg (by simpa [C] using hδ) F
      (fun h ↦ (hC h).elim)
  have hTop : (C : ℝ≥0∞) ^ 2 * classFillingWidth I F ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hF
  refine ⟨ne_top_of_le_ne_top hTop h, (ENNReal.toReal_mono hTop h).trans_eq ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  push_cast [C]
  ring

end TauCeti
