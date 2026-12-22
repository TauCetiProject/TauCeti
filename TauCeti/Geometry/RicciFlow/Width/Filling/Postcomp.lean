/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Postcomp

/-!
# Postcomposition of filling widths

For a locally Lipschitz differentiable comparison map with differential norm
everywhere at most `C`, the family and homotopy-class filling widths of continuous
null-loop families are bounded by `C ^ 2` times their original widths. At `C = 0`,
the family comparison assumes fillability of the given loops and the class
comparison assumes a representative with fillable loops. When the target is
a `C¹` manifold, a differentiable map with zero differential everywhere sends
each loop to a constant loop, whose constant disk has zero area. In particular,
if a locally Lipschitz differentiable comparison map has differential norm
everywhere at most `1 + δ`, the additive width error at a finite reference width
`w` is at most `(2 * δ + δ ^ 2) * w` for the image homotopy class.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [`m67_family_width_transport_exact`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/Transport/EventWidthTransport.lean#L73).
* [`m67_based_width_transport_of_rebased_family`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/Transport/BasedEventTransport.lean#L19).
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric TauCeti
open scoped ENNReal Manifold NNReal Topology

namespace ContinuousMap

variable {E E' H H' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (TangentSpace J : N → Type _)] [TopologicalSpace P]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section TopologicalSource

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold J 1 N]

/-- A differentiable map with differential zero everywhere sends each loop to a constant loop.
The image family has zero filling width. -/
theorem familyFillingWidth_postcompContractibleLoops_comp_eq_zero_of_mfderiv_eq_zero
    (g : C(M, N)) (hg : MDifferentiable I J g) (hzero : ∀ x, mfderiv I J g x = 0)
    (F : C(P, contractibleLoops M)) :
    familyFillingWidth J ((postcompContractibleLoops g).comp F) = 0 := by
  have hconst : g.postcompContractibleLoops.comp F =
      constContractibleLoop.comp (g.comp (basepointContractibleLoop.comp F)) := by
    ext p : 1
    apply Subtype.ext
    ext x
    have hloc := (hg.isLocallyConstant_of_mfderiv_eq_zero hzero).comp_continuous
      (F p).val.continuous
    simpa only [ContinuousMap.comp_apply, coe_postcompContractibleLoops, coe_constContractibleLoop,
      ContinuousMap.const_apply, basepointContractibleLoop_apply, Function.comp_apply] using
      hloc.apply_eq_of_preconnectedSpace x 1
  rw [hconst, familyFillingWidth_constContractibleLoop]

/-- For a differentiable map with differential zero everywhere, the image class has zero
filling width. -/
theorem classFillingWidth_postcompContractibleLoops_comp_eq_zero_of_mfderiv_eq_zero
    (g : C(M, N)) (hg : MDifferentiable I J g) (hzero : ∀ x, mfderiv I J g x = 0)
    (F : C(P, contractibleLoops M)) :
    classFillingWidth J (g.postcompContractibleLoops.comp F) = 0 :=
  nonpos_iff_eq_zero.mp ((classFillingWidth_le _).trans_eq
    (g.familyFillingWidth_postcompContractibleLoops_comp_eq_zero_of_mfderiv_eq_zero hg hzero F))

end TopologicalSource

variable [FiniteDimensional ℝ E] [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- A locally Lipschitz differentiable map with differential norm everywhere at most `C`
bounds the filling width of the image family by `C ^ 2` times its original width.
When `C = 0`, each source loop needs a Lipschitz filling. -/
theorem familyFillingWidth_postcompContractibleLoops_comp_le (g : C(M, N)) {C : ℝ≥0}
    (hLip : LocallyLipschitz g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M))
    (hfill : C = 0 → ∀ p, ∃ f,
      IsLipschitzFilling ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle) f) :
    familyFillingWidth J ((postcompContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * familyFillingWidth I F := by
  apply familyFillingWidth_le_iff.2
  intro p
  let γ := (F p).val ∘ EuclideanSpace.sphereHomeomorphCircle
  have h := hLip.fillingArea_postcomp_le (γ := γ) hg hC
    (fun hzero ↦ hfill (ENNReal.coe_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)) p)
  calc
    _ ≤ (C : ℝ≥0∞) ^ 2 * fillingArea I γ := by
      simpa only [γ, finrank_euclideanSpace_fin, ContinuousMap.comp_apply,
        coe_postcompContractibleLoops, Function.comp_def] using h
    _ ≤ _ := by
      gcongr
      exact fillingArea_le_familyFillingWidth F p

/-- For a locally Lipschitz differentiable map with differential norm everywhere at most `C`,
the image class width is at most `C ^ 2` times the source class width. When `C = 0`, a source
representative with Lipschitz fillings suffices. -/
theorem classFillingWidth_postcompContractibleLoops_comp_le (g : C(M, N)) {C : ℝ≥0}
    (hLip : LocallyLipschitz g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M))
    (hfill : C = 0 → ∃ G, F.Homotopic G ∧ ∀ p, ∃ f,
      IsLipschitzFilling ((G p).val ∘ EuclideanSpace.sphereHomeomorphCircle) f) :
    classFillingWidth J ((postcompContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * classFillingWidth I F := by
  have hle (G : C(P, contractibleLoops M)) (hFG : F.Homotopic G)
      (hG : C = 0 → ∀ p, ∃ f,
        IsLipschitzFilling ((G p).val ∘ EuclideanSpace.sphereHomeomorphCircle) f) :=
    (classFillingWidth_le_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hFG)).trans
      (g.familyFillingWidth_postcompContractibleLoops_comp_le hLip hg hC G hG)
  have hpowTop : ((C : ℝ≥0∞) ^ 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hInf : classFillingWidth I F =
      ⨅ G : {G // F.Homotopic G}, familyFillingWidth I G.val := by
    rw [classFillingWidth_eq_iInf]
    exact iInf_subtype' (p := fun G ↦ F.Homotopic G)
      (f := fun G _ ↦ familyFillingWidth I G)
  rw [hInf,
    ENNReal.mul_iInf' (fun htop _ ↦ (hpowTop htop).elim)
      (fun _ ↦ ⟨⟨F, ContinuousMap.Homotopic.refl F⟩⟩)]
  refine le_iInf fun G ↦ ?_
  by_cases hzero : C = 0
  · obtain ⟨F₀, hF₀, hf₀⟩ := hfill hzero
    simpa [hzero] using hle F₀ hF₀ (fun _ ↦ hf₀)
  · exact hle G.val G.property (fun h ↦ (hzero h).elim)

section IsManifoldTarget

variable [IsManifold J 1 N]

/-- For a locally Lipschitz differentiable map into a `C¹` manifold with differential norm
everywhere at most `C`, the image family has filling width at most `C ^ 2` times its original
width. At `C = 0`, every image loop has a constant filling. -/
theorem familyFillingWidth_postcompContractibleLoops_comp_le_of_isManifold (g : C(M, N)) {C : ℝ≥0}
    (hLip : LocallyLipschitz g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M)) :
    familyFillingWidth J ((postcompContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * familyFillingWidth I F := by
  by_cases hzero : C = 0
  · subst C
    have hderiv (x : M) : mfderiv I J g x = 0 := by
      apply (ContinuousLinearMap.opNorm_zero_iff (mfderiv I J g x)).mp
      have hnorm : ‖mfderiv I J g x‖ ≤ 0 := by simpa only [NNReal.coe_zero] using hC x
      exact le_antisymm hnorm (norm_nonneg _)
    rw [familyFillingWidth_postcompContractibleLoops_comp_eq_zero_of_mfderiv_eq_zero g hg hderiv F]
    exact zero_le
  · exact familyFillingWidth_postcompContractibleLoops_comp_le g hLip hg hC F fun h ↦ (hzero h).elim

/-- For a locally Lipschitz differentiable map into a `C¹` manifold with differential norm
everywhere at most `C`, the image class width is at most `C ^ 2` times its original width.
At `C = 0`, the given image family already has width zero. -/
theorem classFillingWidth_postcompContractibleLoops_comp_le_of_isManifold (g : C(M, N)) {C : ℝ≥0}
    (hLip : LocallyLipschitz g) (hg : MDifferentiable I J g)
    (hC : ∀ x, ‖mfderiv I J g x‖ ≤ (C : ℝ)) (F : C(P, contractibleLoops M)) :
    classFillingWidth J ((postcompContractibleLoops g).comp F) ≤
      (C : ℝ≥0∞) ^ 2 * classFillingWidth I F := by
  by_cases hzero : C = 0
  · simpa [hzero] using (classFillingWidth_le _).trans
      (g.familyFillingWidth_postcompContractibleLoops_comp_le_of_isManifold hLip hg hC F)
  · exact classFillingWidth_postcompContractibleLoops_comp_le g hLip hg hC F fun h ↦ (hzero h).elim

end IsManifoldTarget

/-- A locally Lipschitz differentiable map with differential norm everywhere at most `1 + δ` sends a
finite-width class to a finite-width class, with the
explicit nonnegative additive error `(2 * δ + δ ^ 2) * w`, where `w` is the
pre-event class width in real numbers. For `δ = 0` this gives nonincrease. -/
theorem classFillingWidth_ne_top_and_toReal_le_add_of_homotopic_postcompContractibleLoops_comp
    (g : C(M, N)) {δ : ℝ≥0}
    (hLip : LocallyLipschitz g) (hg : MDifferentiable I J g)
    (hδ : ∀ x, ‖mfderiv I J g x‖ ≤ 1 + (δ : ℝ))
    {F : C(P, contractibleLoops M)} {G : C(P, contractibleLoops N)}
    (hFG : ((postcompContractibleLoops g).comp F).Homotopic G) (hF : classFillingWidth I F ≠ ⊤) :
    classFillingWidth J G ≠ ⊤ ∧
      (classFillingWidth J G).toReal ≤ (classFillingWidth I F).toReal +
        (2 * (δ : ℝ) + (δ : ℝ) ^ 2) * (classFillingWidth I F).toReal := by
  let C : ℝ≥0 := 1 + δ
  have hC : C ≠ 0 := by positivity
  have h : classFillingWidth J G ≤ (C : ℝ≥0∞) ^ 2 * classFillingWidth I F := by
    rw [← classFillingWidth_eq_of_homotopic hFG]
    exact classFillingWidth_postcompContractibleLoops_comp_le g hLip hg (by simpa [C] using hδ) F
      (fun h ↦ (hC h).elim)
  have hTop : (C : ℝ≥0∞) ^ 2 * classFillingWidth I F ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hF
  refine ⟨ne_top_of_le_ne_top hTop h, (ENNReal.toReal_mono hTop h).trans_eq ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  push_cast [C]
  ring

/-- Let the comparison map be locally Lipschitz and differentiable with differential norm
everywhere at most `1 + δ`. Suppose `W` tends from the left to the finite source class width
`w` and `W b` equals the width of a class homotopic to the image. For every `η > 0`, frequently
as `s → b⁻`, `W b` is at most `W s + (2 * δ + δ ^ 2) * w + η`. -/
theorem frequently_width_le_add_of_tendsto_left_of_homotopic_postcompContractibleLoops_comp
    (g : C(M, N)) {δ : ℝ≥0} (hLip : LocallyLipschitz g) (hg : MDifferentiable I J g)
    (hδ : ∀ x, ‖mfderiv I J g x‖ ≤ 1 + (δ : ℝ))
    {F : C(P, contractibleLoops M)} {G : C(P, contractibleLoops N)}
    (hFG : (g.postcompContractibleLoops.comp F).Homotopic G) (hF : classFillingWidth I F ≠ ⊤)
    {W : ℝ → ℝ} {b : ℝ}
    (hleft : Tendsto W (𝓝[<] b) (𝓝 (classFillingWidth I F).toReal))
    (hpost : W b = (classFillingWidth J G).toReal) :
    ∀ η > 0, ∃ᶠ s in 𝓝[<] b, W b ≤ W s +
      (2 * (δ : ℝ) + (δ : ℝ) ^ 2) * (classFillingWidth I F).toReal + η := by
  intro η hη
  have hbound :=
    (classFillingWidth_ne_top_and_toReal_le_add_of_homotopic_postcompContractibleLoops_comp
      g hLip hg hδ hFG hF).2
  rw [← hpost] at hbound
  have hnear := (tendsto_order.mp hleft).1 _ (sub_lt_self _ hη)
  exact (hnear.mono fun s hs ↦ by linarith).frequently

end ContinuousMap
