/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Laplacian

/-!
# The divergence of a product of covectors

Let `∇` be a connection compatible with a nondegenerate metric `g` of any signature. For vector
fields `X` and `Y` with metric duals `X♭ = g(X, ·)` and `Y♭ = g(Y, ·)`,

`div (X♭ ⊗ Y♭) = (div X) Y♭ + (∇_X Y)♭`,

where `div X = tr (v ↦ ∇_v X)`. For a function `u` and the Levi-Civita connection this gives
`div (du ⊗ du) = (∇^μ ∇_μ u) du + ½ d(g(grad u, grad u))`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.derivBilinearTensor_smulRight_apply`: the covariant derivative of `X♭ ⊗ Y♭`.
* `IsMetricCompatible.divergenceBilinearTensor_smulRight`: its divergence.
* `IsLeviCivitaConnection.divergenceBilinearTensor_mvfderiv_smulRight`: the divergence of
  `du ⊗ du`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3.
-/

public section

open Bundle FiberBundle Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {X Y : Π x : M, TangentSpace I x} {u : M → ℝ} {x : M}

omit [FiniteDimensional ℝ E] in
/-- The field of bilinear forms `X♭ ⊗ Y♭` pairs differentiable vector fields to a differentiable
function, for differentiable vector fields `X` and `Y`. -/
theorem mdifferentiableAt_smulRight_apply (hk : k ≠ 0) (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x)
    (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ (g y (X y)).smulRight (g y (Y y)) (σ y) (τ y)) x := by
  simpa only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Pi.mul_def] using (g.mdifferentiableAt_apply hk hX hσ).mul
      (g.mdifferentiableAt_apply hk hY hτ)

/-- For a connection compatible with `g`, the covariant derivative of `X♭ ⊗ Y♭` is
`∇_v (X♭ ⊗ Y♭) = (∇_v X)♭ ⊗ Y♭ + X♭ ⊗ (∇_v Y)♭`. -/
theorem IsMetricCompatible.derivBilinearTensor_smulRight_apply (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (v w z : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ (g y (X y)).smulRight (g y (Y y))) x v w z =
      g x (cov X x z) v * g x (Y x) w + g x (X x) v * g x (cov Y x z) w := by
  have hv := mdifferentiableAt_extend I E v
  have hw := mdifferentiableAt_extend I E w
  rw [cov.derivBilinearTensor_apply_eq_extend (mdifferentiableAt_smulRight_apply hk hX hY)]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [mvfderiv_fun_mul (g.mdifferentiableAt_apply hk hX hv) (g.mdifferentiableAt_apply hk hY hw)]
  simp only [add_apply, smul_apply, smul_eq_mul, hcov.mvfderiv_eq hX hv, hcov.mvfderiv_eq hY hw,
    extend_apply_self]
  ring

/-- For a connection compatible with `g` and differentiable vector fields `X` and `Y`,
`div (X♭ ⊗ Y♭) = (div X) Y♭ + (∇_X Y)♭` with `div X = tr (v ↦ ∇_v X)`. -/
theorem IsMetricCompatible.divergenceBilinearTensor_smulRight (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    g.divergenceBilinearTensor cov (fun y ↦ (g y (X y)).smulRight (g y (Y y))) x =
      LinearMap.trace ℝ (TangentSpace I x) (cov X x).toLinearMap • g x (Y x) +
        g x (cov Y x (X x)) := by
  classical
  let e := finBasis ℝ (TangentSpace I x)
  let B := (g x).toBilinForm
  ext w
  have h₁ := B.sum_apply_dualBasis_eq_trace (g.nondegenerate x) e (cov X x).toLinearMap
  have h₂ := LinearMap.sum_apply_dualBasis_smul_apply
    (B ∘ₗ (cov Y x).toLinearMap) (g.nondegenerate x) e (X x) w
  simp only [B, ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    LinearMap.comp_apply] at h₁ h₂
  rw [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov _ e]
  simp only [hcov.derivBilinearTensor_smulRight_apply hk hX hY, Finset.sum_add_distrib,
    ← Finset.sum_mul, add_apply, smul_apply, smul_eq_mul, ← h₁, ← h₂]
  simp only [g.apply_comm x (cov X x _), g.apply_comm x (X x)]

/-- For the Levi-Civita connection and a function `u` which is `C²` at the point,
`div (du ⊗ du) = (∇^μ ∇_μ u) du + d(½ g(grad u, grad u))`. -/
theorem IsLeviCivitaConnection.divergenceBilinearTensor_mvfderiv_smulRight
    (h : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    g.divergenceBilinearTensor cov
        (fun y ↦ (mvfderiv I u y).smulRight (mvfderiv I u y)) x =
      g.laplacian cov u x • mvfderiv I u x +
        mvfderiv I (fun y ↦ (1 / 2 : ℝ) * g y (g.gradient u y) (g.gradient u y)) x := by
  have hG := g.mdifferentiableAt_gradient hk hu
  have hflat (y : M) : mvfderiv I u y = g y (g.gradient u y) := by
    ext w
    rw [apply_gradient_left]
  have hdiv := h.isMetricCompatible.divergenceBilinearTensor_smulRight
    (one_pos.trans_le hk).ne' hG hG
  simp only [← hflat] at hdiv
  rw [hdiv, laplacian_def, h.cov_gradient_gradient hk hu, ← gradient_const_mul]
  congr 1
  ext w
  rw [apply_gradient_left]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
