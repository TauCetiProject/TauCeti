/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.BilinearForm.End
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum

/-!
# Ricci curvature with one raised index

A native nondegenerate metric identifies covectors and vectors. Composing its inverse flat map
with a connection's native Ricci tensor gives the Ricci endomorphism. Lowering the index
recovers the original Ricci tensor, and raising the index preserves its kernel. The connection
need not be compatible with the metric.
An orthonormal basis computes the lowered square of the Ricci endomorphism by a coefficient sum.
For a metric-compatible torsion-free connection, raising the index by the tangent metric
gives a fibrewise self-adjoint endomorphism.

The kernel identity is adapted from
[LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions) and the
[Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

namespace CovariantDerivative

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Ricci curvature with one index raised by a supplied nondegenerate metric. The connection
need not be metric compatible; its native Ricci tensor is used without changing the connection. -/
def ricciEndomorphism
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (g x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap

/-- Raising a Ricci index composes its continuous bilinear form with the inverse flat map. -/
theorem ricciEndomorphism_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    cov.ricciEndomorphism g x =
      (g x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap := (rfl)

/-- Raising a Ricci index preserves its kernel. -/
@[simp] theorem ker_ricciEndomorphism
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (cov.ricciEndomorphism g x).ker = (cov.ricciTensor x).toContinuousBilinearMap.ker := by
  rw [ricciEndomorphism_def, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr (g.isStrong.isInvertible x).inverse.injective)

/-- Lowering the raised index recovers the native Ricci tensor. -/
@[simp]
theorem inner_ricciEndomorphism
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (v w : TangentSpace I x) :
    g x (cov.ricciEndomorphism g x v) w = cov.ricciTensor x v w := by
  rw [ricciEndomorphism_def, ContinuousLinearMap.comp_apply]
  have hinv := g.isStrong.isInvertible x
  rw [hinv.self_apply_inverse]
  rfl

variable [RiemannianBundle (TangentSpace I : M → Type _)]

/-- When the metric agrees with the tangent inner product, its raised Ricci tensor agrees with
the Riesz index raising of Ricci. -/
theorem ricciEndomorphism_toLinearMap_eq_bilinFormToEnd
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (hg : ∀ a c : TangentSpace I x, g x a c = ⟪a, c⟫_ℝ) :
    (cov.ricciEndomorphism g x).toLinearMap = bilinFormToEnd (cov.ricciTensor x) := by
  rw [ricciEndomorphism_def, ContinuousLinearMap.toLinearMap_inverse_comp_eq_bilinFormToEnd
    (g x) hg, LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap]

/-- Lowering the square of the Ricci endomorphism gives its orthonormal coefficient product. -/
theorem inner_ricciEndomorphism_sq_eq_sum
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (hg : ∀ a c : TangentSpace I x, g x a c = ⟪a, c⟫_ℝ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ⟪((cov.ricciEndomorphism g x).toLinearMap ^ 2) u, v⟫_ℝ =
      ∑ i, cov.ricciTensor x u (b i) * cov.ricciTensor x (b i) v := by
  rw [cov.ricciEndomorphism_toLinearMap_eq_bilinFormToEnd g x hg, pow_two,
    mul_apply_eq_comp, LinearMap.BilinForm.inner_bilinFormToEnd_left]
  simpa only [LinearMap.flip_apply, mul_comm,
    LinearMap.BilinForm.inner_bilinFormToEnd_right] using
    (b.sum_apply_mul_inner ((cov.ricciTensor x).flip v)
      (bilinFormToEnd (cov.ricciTensor x) u)).symm

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M

/-- Lowering the index of the Ricci endomorphism of the tangent metric recovers Ricci. -/
@[simp]
theorem inner_ricciEndomorphism_ofRiemannianBundle (x : M) (u v : TangentSpace I x) :
    ⟪cov.ricciEndomorphism g x u, v⟫_ℝ = cov.ricciTensor x u v := by
  simpa only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
    cov.inner_ricciEndomorphism g x u v

/-- The Ricci endomorphism raised by the tangent metric is self-adjoint when the connection
is metric-compatible and torsion-free. -/
theorem IsMetricCompatible.inner_ricciEndomorphism_eq_inner
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) (u v : TangentSpace I x) :
    ⟪cov.ricciEndomorphism g x u, v⟫_ℝ = ⟪u, cov.ricciEndomorphism g x v⟫_ℝ := by
  rw [← real_inner_comm u, cov.inner_ricciEndomorphism_ofRiemannianBundle,
    cov.inner_ricciEndomorphism_ofRiemannianBundle, hcov.ricciTensor_comm (cov := cov) ht x u v]

/-- Raising one index of Ricci curvature gives a smooth endomorphism field. -/
theorem contMDiff_ricciEndomorphism_ofRiemannianBundle :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (cov.ricciEndomorphism g x)) := by
  have hInv := (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).isStrong.contMDiff_inverse
  simpa only [ricciEndomorphism_def] using hInv.clm_bundle_comp cov.contMDiff_ricciTensor

end CovariantDerivative
