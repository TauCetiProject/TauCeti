/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Schur

/-!
# Schur's theorem

Let `∇` be a smooth metric-compatible torsion-free connection on the tangent bundle of a
Riemannian manifold `M` of dimension `n ≥ 3`, such as its Levi-Civita connection. Suppose that
at every point `x` all tangent two-planes have the same sectional curvature `κ x`, so that the
curvature tensor is `R(w, u)v = κ(x) (⟨u, v⟩ w - ⟨w, v⟩ u)`. Schur's theorem states that the
function `κ` is then locally constant, hence constant when `M` is connected.

This is the positive-definite case of Schur's theorem for nondegenerate metrics of any signature,
`IsMetricCompatible.eq_of_forall_hasSectionalCurvatureAt` in the namespace
`TauCeti.Manifold.ContMDiffNondegenerateMetric`. In dimension two every tangent space has a single
two-plane, so the curvature is pointwise isotropic for every metric, and the conclusion fails for
any surface whose Gaussian curvature is not constant.

## Main results

* `CovariantDerivative.mfderiv_eq_zero_of_curvatureTensor_eq_smul_inner_sub`: the local form of
  Schur's theorem, `dκ(x) = 0` in dimension at least three when the curvature has
  constant-curvature form near `x`.
* `CovariantDerivative.eq_of_forall_hasSectionalCurvatureAt` and
  `CovariantDerivative.hasConstantSectionalCurvature_of_forall_hasSectionalCurvatureAt`:
  **Schur's theorem** on a preconnected manifold.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience
  (1963), Chapter V, Section 2 (Schur's theorem).
-/

public section

open Bundle TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff InnerProductSpace Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E)
  (V := TangentSpace I)

/-- **Schur's theorem**, local form. Let a metric-compatible torsion-free connection have
curvature tensor of the pointwise constant-curvature form `R(w, u)v = κ(y) (⟨u, v⟩ w - ⟨w, v⟩ u)`
at every point `y` near `x`, in dimension at least three. Then `dκ` vanishes at `x`. No
differentiability of `κ` is assumed: near `x`, `κ` is the smooth scalar curvature divided by
`n (n - 1)`. -/
theorem mfderiv_eq_zero_of_curvatureTensor_eq_smul_inner_sub
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : 3 ≤ Module.finrank ℝ E) {κ : M → ℝ} {x : M}
    (hκ : ∀ᶠ y in 𝓝 x, ∀ (w u v : TangentSpace I y),
      curvature y w u v = κ y • (⟪u, v⟫_ℝ • w - ⟪w, v⟫_ℝ • u)) :
    mfderiv I 𝓘(ℝ) κ x = 0 :=
  (isMetricCompatible_ofRiemannianBundle_iff.2 hcov
    |>.hasMFDerivAt_zero_of_hasSectionalCurvatureAt (by simp) ht hdim <| hκ.mono fun y hy ↦
      hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_apply_sub <| by simpa using hy).mfderiv

/-- **Schur's theorem.** Let a metric-compatible torsion-free connection on a preconnected
manifold of dimension at least three have, at every point `x`, the same sectional curvature `κ x`
on all tangent two-planes at `x`. Then `κ` is constant. -/
theorem eq_of_forall_hasSectionalCurvatureAt [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : 3 ≤ Module.finrank ℝ E) {κ : M → ℝ}
    (hκ : ∀ x, cov.HasSectionalCurvatureAt hcov x (κ x)) (x y : M) : κ x = κ y :=
  (isMetricCompatible_ofRiemannianBundle_iff.2 hcov).eq_of_forall_hasSectionalCurvatureAt
    (by simp) ht hdim (fun z ↦ (hasSectionalCurvatureAt_iff_of_apply_eq_inner hcov
      (ofRiemannianBundle_apply I M z) _).2 (hκ z)) x y

/-- **Schur's theorem**, global form. If a metric-compatible torsion-free connection on a
preconnected manifold of dimension at least three has, at every point `x`, the same sectional
curvature `κ x` on all tangent two-planes at `x`, then it has constant sectional curvature
`κ x₀` for any point `x₀`. -/
theorem hasConstantSectionalCurvature_of_forall_hasSectionalCurvatureAt [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : 3 ≤ Module.finrank ℝ E) {κ : M → ℝ}
    (hκ : ∀ x, cov.HasSectionalCurvatureAt hcov x (κ x)) (x₀ : M) :
    cov.HasConstantSectionalCurvature hcov (κ x₀) :=
  (cov.hasConstantSectionalCurvature_iff hcov _).2 fun x ↦
    eq_of_forall_hasSectionalCurvatureAt hcov ht hdim hκ x x₀ ▸ hκ x

end CovariantDerivative
