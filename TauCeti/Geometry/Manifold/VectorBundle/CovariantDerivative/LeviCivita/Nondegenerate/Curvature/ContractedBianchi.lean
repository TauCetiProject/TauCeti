/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Derivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Symmetry
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The contracted Bianchi identity for nondegenerate metrics

Let `∇` be a smooth torsion-free connection compatible with a nondegenerate metric `g` of any
signature. Contracting the second Bianchi identity twice gives

`2 div Ric = dS`,

and hence the Einstein tensor `G = Ric - (S / 2) g` is divergence free, `div G = 0`.

The first contraction needs no metric: `tr (z ↦ (∇_z R)(u, v)w) = (∇_u Ric)(v, w) - (∇_v Ric)(u, w)`
(`CovariantDerivative.trace_derivCurvatureTensor_eq_sub`). The second one is taken in `v` and `w`
over a basis and its `g`-dual basis. The right side becomes `dS(u) - (div Ric)(u)`, and since
`(∇_z R)(u, v)` is skew-adjoint for `g`, the left side becomes `(div Ric)(u)`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `contMDiff_scalarCurvature`: the regularity of the scalar curvature.
* `IsMetricCompatible.apply_derivCurvatureTensor_eq_neg`: `(∇_d R)(u, v)` is skew-adjoint.
* `IsMetricCompatible.mvfderiv_scalarCurvature`: `dS = tr_g (∇Ric)`.
* `IsMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor`: the contracted Bianchi
  identity `2 div Ric = dS`.
* `IsMetricCompatible.divergenceBilinearTensor_einsteinTensor`: `div G = 0`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3.
-/

public section

open Bundle FiberBundle Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

variable (g cov) in
/-- The scalar curvature of a smooth connection with respect to a `C^k` nondegenerate metric is
`C^n` for every `n ≤ k` that is at most `∞`. -/
theorem contMDiff_scalarCurvature {n : ℕ∞ω} (hn : n ≤ k) (hn' : n ≤ ∞) :
    ContMDiff I 𝓘(ℝ) n (g.scalarCurvature cov) := by
  simpa only [← scalarCurvature_def, LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap] using
    g.contMDiff_traceOf hn (cov.contMDiff_ricciTensor.of_le hn')

/-- For a connection compatible with a nondegenerate metric, the covariant derivative of the
curvature is skew-adjoint in its last argument: `g((∇_d R)(u, v)s, t) = -g(s, (∇_d R)(u, v)t)`. The
connection `covT` that differentiates the two arguments `u`, `v` is arbitrary. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor_eq_neg (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (covT : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (d u v s t : TangentSpace I x) :
    g x (cov.derivCurvatureTensor covT x d u v s) t =
      -g x s (cov.derivCurvatureTensor covT x d u v t) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ s
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ t
  have hfun : (fun y ↦ g y (cov.curvatureOperator U W σ y) (τ y)) =
      fun y ↦ -(g y (σ y) (cov.curvatureOperator U W τ y)) := by
    funext y
    rw [← cov.curvatureTensor_apply y hU hW hσ, ← cov.curvatureTensor_apply y hU hW hτ]
    exact hcov.apply_curvatureTensor_eq_neg hk y _ _ _ _
  have hd := congrArg (fun f ↦ mvfderiv I f x d) hfun
  rw [hcov.mvfderiv_eq
      ((cov.contMDiff_curvatureOperator hU hW hσ).mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp)),
    mvfderiv_fun_neg, _root_.neg_apply (f := mvfderiv I _ x),
    hcov.mvfderiv_eq (hσ.mdifferentiableAt (by simp))
      ((cov.contMDiff_curvatureOperator hU hW hτ).mdifferentiableAt (by simp))] at hd
  rw [← cov.curvatureTensor_apply x hU hW hσ, ← cov.curvatureTensor_apply x hU hW hτ] at hd
  rw [cov.derivCurvatureTensor_apply covT x d hU hW hσ,
    cov.derivCurvatureTensor_apply covT x d hU hW hτ]
  simp only [map_sub, _root_.sub_apply, hcov.apply_curvatureTensor_eq_neg hk] at hd ⊢
  linarith

/-- For a torsion-free connection compatible with a nondegenerate metric, the covariant derivative
of the Ricci tensor is symmetric in the two arguments of the Ricci tensor. -/
theorem IsMetricCompatible.derivRicciTensor_comm (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.derivRicciTensor x u v = cov.derivRicciTensor x v u := by
  simp only [CovariantDerivative.derivRicciTensor_def]
  exact cov.derivBilinearTensor_apply_comm (fun y a b ↦ hcov.ricciTensor_comm hk ht y a b) u v

/-- For a connection compatible with a nondegenerate metric, the derivative of the scalar curvature
is the trace of the covariant derivative of the Ricci tensor, `dS = tr_g (∇Ric)`. -/
theorem IsMetricCompatible.mvfderiv_scalarCurvature (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (x : M) :
    mvfderiv I (g.scalarCurvature cov) x = (g x).toBilinForm.traceOf (g.nondegenerate x)
      (ContinuousLinearMap.toLinearMap₁₂ (cov.derivRicciTensor x)) := by
  have h := hcov.mvfderiv_traceOf hk (cov.contMDiff_ricciTensor.mdifferentiableAt (x := x)
    (by simp))
  simpa only [← scalarCurvature_def, LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap,
    ← CovariantDerivative.derivRicciTensor_def] using h

/-- **The contracted Bianchi identity** `2 div Ric = dS`, for a torsion-free connection compatible
with a nondegenerate metric of any signature. -/
theorem IsMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) :
    (2 : ℝ) • g.divergenceBilinearTensor cov
        (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x =
      mvfderiv I (g.scalarCurvature cov) x := by
  classical
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  let e := finBasis ℝ (TangentSpace I x)
  let f := (g x).toBilinForm.dualBasis (g.nondegenerate x) e
  have htr (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) A = ∑ i, g x (f i) (A (e i)) :=
    ((g x).toBilinForm.sum_apply_dualBasis_eq_trace (g.nondegenerate x) e A).symm
  ext v
  have hdiv : g.divergenceBilinearTensor cov
      (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
        ∑ i, cov.derivRicciTensor x (f i) v (e i) := by
    rw [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov _ e,
      ← CovariantDerivative.derivRicciTensor_def]
  have hS : mvfderiv I (g.scalarCurvature cov) x v =
      ∑ j, cov.derivRicciTensor x (f j) (e j) v := by
    rw [hcov.mvfderiv_scalarCurvature hk0, LinearMap.BilinForm.traceOf_eq_sum_dualBasis _ _ _ e,
      _root_.sum_apply]
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, f]
  -- The contraction over `j` of the metric-free identity for `u = v`, `v = e j`, `w = f j`.
  have h₁ : ∑ j, ∑ i, g x (f i) (cov.derivCurvatureTensor cov x (e i) v (e j) (f j)) =
      ∑ j, cov.derivRicciTensor x (f j) (e j) v - ∑ j, cov.derivRicciTensor x (f j) v (e j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := cov.trace_derivCurvatureTensor_eq_sub ht x v (e j) (f j)
    rw [htr] at h
    simp only [LinearMap.flip_apply] at h
    rw [h, hcov.derivRicciTensor_comm hk ht x (e j), hcov.derivRicciTensor_comm hk ht x v]
  -- By skew-adjointness the left side is the divergence of the Ricci tensor.
  have h₂ : ∑ j, ∑ i, g x (f i) (cov.derivCurvatureTensor cov x (e i) v (e j) (f j)) =
      ∑ i, cov.derivRicciTensor x (f i) v (e i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := cov.derivRicciTensor_eq_trace x v (f i) (e i)
    rw [htr] at h
    simp only [LinearMap.flip_apply] at h
    rw [hcov.derivRicciTensor_comm hk ht x (f i), h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cov.derivCurvatureTensor_antisymm cov x (e i) (e j) v, LinearMap.neg_apply, map_neg,
      ← hcov.apply_derivCurvatureTensor_eq_neg hk, g.apply_comm]
  rw [_root_.smul_apply, smul_eq_mul, hdiv, hS]
  linarith

/-- **The Einstein tensor is divergence free**, `div G = 0`, for a torsion-free connection
compatible with a nondegenerate metric of any signature. -/
theorem IsMetricCompatible.divergenceBilinearTensor_einsteinTensor
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) :
    g.divergenceBilinearTensor cov
      (fun y ↦ (g.einsteinTensor cov y).toContinuousBilinearMap) x = 0 := by
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  have hS : MDiffAt (g.scalarCurvature cov) x :=
    (g.contMDiff_scalarCurvature cov (n := 1) (one_le_two.trans hk) (by simp)).mdifferentiableAt
      one_ne_zero
  have hG : (fun y ↦ (g.einsteinTensor cov y).toContinuousBilinearMap) =
      fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap -
        ((2⁻¹ : ℝ) • g.scalarCurvature cov) y • g y := by
    funext y
    ext u v
    simp [div_eq_inv_mul]
  rw [hG, hcov.divergenceBilinearTensor_sub_smul hk0 (hS.const_smul (2⁻¹ : ℝ))
    (fun σ τ hσ hτ ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using
        cov.mdifferentiableAt_ricciTensor_apply hσ hτ), _root_.mvfderiv_const_smul,
    ← hcov.two_smul_divergenceBilinearTensor_ricciTensor hk ht, smul_smul]
  norm_num

end TauCeti.Manifold.ContMDiffNondegenerateMetric
