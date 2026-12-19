/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.SecondDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Covariant derivatives of raised Ricci curvature

Metric compatibility allows raising a Ricci index before differentiating. Taking
the negative trace of the second derivative therefore agrees with the rough
Laplacian of the raised Ricci endomorphism.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Lowering the raised Ricci derivative gives the covariant derivative of Ricci. -/
theorem IsMetricCompatible.inner_hom_ricciEndomorphism_eq_derivRicciTensor
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (a u v : TangentSpace I x) :
    inner ℝ (cov.hom cov (cov.ricciEndomorphism
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)) x a u) v =
        cov.derivRicciTensor x u v a := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hA := cov.contMDiff_ricciEndomorphism_ofRiemannianBundle
  have hu := hU.mdifferentiableAt (by simp) (x := x)
  have hv := hV.mdifferentiableAt (by simp) (x := x)
  have hd := hcov.mvfderiv_inner_eq (fun _ ↦ a)
    ((hA.mdifferentiableAt (by simp)).clm_bundle_apply hu) hv
  simp only [cov.inner_ricciEndomorphism_ofRiemannianBundle] at hd
  rw [cov.hom_apply cov (hA.mdifferentiableAt (by simp)) hu,
    cov.derivRicciTensor_apply hu hv]
  simp only [inner_sub_left, cov.inner_ricciEndomorphism_ofRiemannianBundle]
  linarith only [hd]

/-- Lowering a raised Ricci index commutes with the second covariant derivative. -/
theorem IsMetricCompatible.inner_secondCovariantDerivative_ricciEndomorphism
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (a b u v : TangentSpace I x) :
    inner ℝ ((cov.hom cov).secondCovariantDerivative cov (cov.ricciEndomorphism
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)) x a b u) v =
      cov.secondCovariantDerivativeRicciTensor x a b u v := by
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hA := cov.contMDiff_ricciEndomorphism_ofRiemannianBundle
  have hD := (cov.hom cov).contMDiff_apply hB hA
  have hu := hU.mdifferentiableAt (by simp) (x := x)
  have hv := hV.mdifferentiableAt (by simp) (x := x)
  have hfirst := hcov.inner_hom_ricciEndomorphism_eq_derivRicciTensor
  have hd := hcov.mvfderiv_inner_eq (fun _ ↦ a)
    ((hD.mdifferentiableAt (by simp)).clm_bundle_apply hu) hv
  simp only [hfirst] at hd
  rw [cov.secondCovariantDerivative_hom_apply cov cov hA hB hu a,
    secondCovariantDerivativeRicciTensor_def,
    cov.secondCovariantDerivative_bilinear_apply cov cov.contMDiff_ricciTensor hB x hu hv]
  simp only [inner_sub_left, hfirst, bilinear_ricciTensor_apply]
  linarith only [hd]

/-- The negative rough Laplacian of raised Ricci paired against a tangent vector gives the
metric trace of the second covariant derivative of Ricci. -/
theorem IsLeviCivitaConnection.neg_inner_roughLaplacian_ricciEndomorphism_eq_sum
    (hcov : CovariantDerivative.IsLeviCivitaConnection I cov)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    -inner ℝ ((cov.hom cov).roughLaplacian (leviCivitaConnection I M) (cov.ricciEndomorphism
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)) x u) v =
      ∑ i, cov.secondCovariantDerivativeRicciTensor x (b i) (b i) u v := by
  rw [(cov.hom cov).roughLaplacian_eq_sum (leviCivitaConnection I M) _ x b]
  simp only [neg_apply, inner_neg_left, neg_neg, sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hcov.isMetricCompatible.inner_secondCovariantDerivative_ricciEndomorphism]
  obtain ⟨Y, hY, hYi⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  -- Uniqueness of Levi-Civita is needed only on the smooth section in the derivative slot.
  conv_lhs => rw [← hYi]
  conv_rhs => rw [← hYi]
  rw [secondCovariantDerivative_apply _ _ cov.contMDiff_ricciEndomorphism_ofRiemannianBundle x hY,
    secondCovariantDerivative_apply _ _ cov.contMDiff_ricciEndomorphism_ofRiemannianBundle x hY,
    hcov.uniqueness I (isLeviCivitaConnection_leviCivitaConnection I)
      (hY.mdifferentiableAt (by simp))]

end CovariantDerivative
