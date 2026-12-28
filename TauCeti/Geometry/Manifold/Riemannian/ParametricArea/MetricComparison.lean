/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Gram.MetricComparison

/-!
# Parametric area under a change of metric

A pointwise comparison of the target metric quadratic forms bounds the Jacobian of
any parametrization, including at points of deficient rank. An almost-everywhere bound
under the restricted measure compares the parametric areas with factor
`Real.sqrt c ^ Module.finrank ℝ F`, where `c` is the metric comparison constant.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n m : ℕ∞ω} [NormedAddCommGroup F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

section Jacobian

variable [NormedSpace ℝ F]

/-- If `g₁` is bounded above by `c • g₀` on the image fibre, the `g₁`-Jacobian is at most
`Real.sqrt c ^ Fintype.card ι` times the `g₀`-Jacobian. -/
theorem riemannianJacobian_le_of_inner_le
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₁ : ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ F) (f : F → M) (x : F) {c : ℝ}
    (h : ∀ v, g₁.inner (f x) v v ≤ c * g₀.inner (f x) v v) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
     riemannianJacobian (I := I) b f x) ≤
      Real.sqrt c ^ Fintype.card ι *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
         riemannianJacobian (I := I) b f x) := by
  rw [g₁.riemannianJacobian_eq_sqrt_det_inner, g₀.riemannianJacobian_eq_sqrt_det_inner]
  exact g₀.sqrt_det_matrix_inner_le_of_inner_le g₁ (f x)
    (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i)) h

end Jacobian

section Area

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A quadratic comparison almost everywhere on the carrier bounds parametric area, even
when the parametrization has singular points or infinite area. -/
theorem parametricAreaOn_le_of_inner_le
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₁ : ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _))
    (f : F → M) {s : Set F} {c : ℝ}
    (h : ∀ᵐ x ∂volume.restrict s, ∀ v, g₁.inner (f x) v v ≤ c * g₀.inner (f x) v v) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
     parametricAreaOn I f s) ≤
      ENNReal.ofReal (Real.sqrt c ^ Module.finrank ℝ F) *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
         parametricAreaOn I f s) := by
  classical
  let b := stdOrthonormalBasis ℝ F
  -- Match the classical decidable equality used by `parametricAreaOn_eq_lintegral`.
  let _ : DecidableEq (Fin (Module.finrank ℝ F)) := Classical.decEq _
  rw [g₁.parametricAreaOn_eq_lintegral b f s,
    g₀.parametricAreaOn_eq_lintegral b f s,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [b, Fintype.card_fin] using g₀.riemannianJacobian_le_of_inner_le
    g₁ b.toBasis f x hx

end Area

end Bundle.ContMDiffRiemannianMetric
