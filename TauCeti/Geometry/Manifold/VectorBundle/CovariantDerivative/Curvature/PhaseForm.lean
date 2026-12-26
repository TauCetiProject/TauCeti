/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The exterior derivative of the phase form of a section

Let `∇` be a metric connection on a real vector bundle `V` and `J` a parallel field of
skew-adjoint endomorphisms of `V`, such as the multiplication by `i` of a Hermitian bundle with a
unitary connection. The phase form of a section `α` is the one-form `θ = ⟪J α, ∇α⟫`
(`CovariantDerivative.phaseForm`); in the Hermitian case it is the imaginary part of `⟨α, ∇α⟩`,
the current of `α` in gauge theory. This file computes its exterior derivative,

`dθ(a, b) = 2 ⟪J ∇_a α, ∇_b α⟫ + ⟪J α, R(a, b) α⟫`,

with `R` the curvature of `∇`. The formula involves the first derivative of `α` only: the second
derivatives combine into the curvature.

The rank of `V` is arbitrary and `J² = -1` is not assumed. On a Hermitian line the curvature term is
`f(a, b) |α|²` with `f` the curvature form, which is the case used for the Kähler identity
(`CovariantDerivative.IsHermitianLine.mextDeriv_apply_eq_two_mul_inner_add_lineCurvatureForm_mul`).
On a spinor bundle, the phase form of a solution of the Dirac equation is, up to a factor, the
codifferential of its Clifford two-form.

## Main results

* `CovariantDerivative.IsMetricCompatible.mextDeriv_apply_eq_two_mul_inner_add_inner_curvature`:
  the formula for `dθ`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle FiberBundle TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

/-- **The exterior derivative of the phase form of a section.** Let `∇` be a metric connection and
`J` a smooth parallel field of skew-adjoint endomorphisms. If the smooth one-form `θ` is the phase
form `⟪J α, ∇α⟫` of a smooth section `α`, then
`dθ(a, b) = 2 ⟪J ∇_a α, ∇_b α⟫ + ⟪J α, R(a, b) α⟫`, with `R` the curvature of `∇`. -/
theorem mextDeriv_apply_eq_two_mul_inner_add_inner_curvature (hcov : cov.IsMetricCompatible)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫) (hJp : ∀ x, cov.hom cov J x = 0)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J α x v)
    (x : M) (a b : TangentSpace I x) :
    mextDeriv θ.val x ![a, b] =
      2 * ⟪J x (cov α x a), cov α x b⟫ + ⟪J x (α x), cov.curvatureTensor x a b (α x)⟫ := by
  -- Extend `a` and `b` to smooth vector fields and use `dθ(X, Y) = X θ(Y) - Y θ(X) - θ([X, Y])`.
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
  rw [SmoothForm.mextDeriv_apply_one (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp))]
  simp only [hθ, phaseForm_apply]
  have hαd (y : M) : MDiffAt (T% α) y := hα.mdifferentiableAt (by simp)
  have hJd (y : M) := (hJs y).mdifferentiableAt (n := ∞) (by simp)
  have hJα (y : M) : MDiffAt (T% fun y ↦ J y (α y)) y := (hJd y).clm_bundle_apply (hαd y)
  have hcomm (v : TangentSpace I x) :
      cov (fun y ↦ J y (α y)) x v = J x (cov α x v) := by
    have h := hom_apply cov cov (hJd x) (hαd x) v
    rw [hJp x] at h
    exact sub_eq_zero.1 h.symm
  have hXα : CMDiff ∞ (T% fun y ↦ cov α y (X y)) := cov.contMDiff_apply hX hα
  have hYα : CMDiff ∞ (T% fun y ↦ cov α y (Y y)) := cov.contMDiff_apply hY hα
  -- Differentiate `⟪J α, ∇_Y α⟫` along `X` and `⟪J α, ∇_X α⟫` along `Y`.
  have h₁ := hcov.mvfderiv_inner_eq X (hJα x) (hYα.mdifferentiableAt (by simp))
  have h₂ := hcov.mvfderiv_inner_eq Y (hJα x) (hXα.mdifferentiableAt (by simp))
  simp only at h₁ h₂
  rw [h₁, h₂, hcomm, hcomm]
  -- The second derivatives combine into `⟪J α, R(X, Y) α⟫`.
  have hR := cov.curvatureTensor_apply x hX hY hα
  rw [curvatureOperator_apply] at hR
  have hcurv := congrArg (inner ℝ (J x (α x))) hR
  rw [inner_sub_right, inner_sub_right] at hcurv
  have hskew : ⟪J x (cov α x (Y x)), cov α x (X x)⟫ = -⟪J x (cov α x (X x)), cov α x (Y x)⟫ := by
    rw [hJskew, real_inner_comm]
  rw [hskew, hcurv]
  ring

end CovariantDerivative.IsMetricCompatible
