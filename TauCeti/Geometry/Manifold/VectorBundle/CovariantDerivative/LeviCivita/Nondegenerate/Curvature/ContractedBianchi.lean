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
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.DifferentiatedSymmetries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Symmetry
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

If `Ric = a g` for a function `a` on a manifold of dimension `d`, then `div Ric = da` and
`S = d a`, so the identity reads `(d - 2) da = 0`. Hence `a` is constant on a preconnected manifold
of dimension `d ≠ 2`. In dimension two every Riemannian metric has `Ric = K g` for its Gaussian
curvature `K`, which need not be constant.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.apply_derivCurvatureTensor_eq_neg`: `(∇_d R)(u, v)` is skew-adjoint.
* `IsMetricCompatible.mvfderiv_scalarCurvature`: `dS = tr_g (∇Ric)`.
* `IsMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature`:
  the contracted Bianchi identity `2 div Ric = dS`.
* `IsMetricCompatible.divergenceBilinearTensor_einsteinTensor`: `div G = 0`.
* `IsMetricCompatible.hasMFDerivAt_zero_of_ricciTensor_eq_smul` and
  `IsMetricCompatible.eq_of_ricciTensor_eq_smul`: constancy of the Einstein factor, at a point and
  on a preconnected manifold.
* `IsMetricCompatible.isVacuumEinstein_of_ricciTensor_eq_smul`: `Ric = a g` implies the vacuum
  Einstein equations with a cosmological constant, on a preconnected manifold.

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
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- For a connection compatible with a nondegenerate metric, the covariant derivative of the
curvature is skew-adjoint in its last argument: `g((∇_d R)(u, v)s, t) = -g(s, (∇_d R)(u, v)t)`. The
connection `covT` that differentiates the two arguments `u`, `v` is arbitrary. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor_eq_neg (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (covT : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (d u v s t : TangentSpace I x) :
    g x (cov.derivCurvatureTensor covT x d u v s) t =
      -g x s (cov.derivCurvatureTensor covT x d u v t) := by
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (hcov.preservesPairing hk0).apply_derivCurvatureTensor_eq_neg
      (fun σ τ hσ hτ y ↦ by
        simpa only [ContinuousLinearMap.toBilinForm_apply] using
          g.contMDiffAt_apply hk ((hσ y).of_le (by simp)) ((hτ y).of_le (by simp)))
      covT x d u v s t

/-- For a torsion-free connection compatible with a nondegenerate metric, the covariant derivative
of the Ricci tensor is symmetric in the two arguments of the Ricci tensor. -/
theorem IsMetricCompatible.derivRicciTensor_comm (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.derivRicciTensor x u v = cov.derivRicciTensor x v u := by
  simp only [CovariantDerivative.derivRicciTensor_def]
  refine cov.derivBilinearTensor_apply_comm (fun y a b ↦ ?_) u v
  simpa only [LinearMap.toContinuousBilinearMap_apply] using hcov.ricciTensor_comm hk ht y a b

/-- For a connection compatible with a nondegenerate metric, the derivative of the scalar curvature
is the trace of the covariant derivative of the Ricci tensor, `dS = tr_g (∇Ric)`. -/
theorem IsMetricCompatible.mvfderiv_scalarCurvature (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (x : M) :
    mvfderiv I (g.scalarCurvature cov) x = (g x).toBilinForm.traceOf (g.nondegenerate x)
      (ContinuousLinearMap.toLinearMap₁₂ (cov.derivRicciTensor x)) := by
  have h := hcov.mvfderiv_traceOf hk (b := fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap)
    (x := x) fun σ τ hσ hτ ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using
        cov.mdifferentiableAt_ricciTensor_apply hσ hτ
  simpa only [← scalarCurvature_def, LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap,
    ← CovariantDerivative.derivRicciTensor_def] using h

/-- **The contracted Bianchi identity** `2 div Ric = dS`, for a torsion-free connection compatible
with a nondegenerate metric of any signature. -/
theorem IsMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) :
    (2 : ℝ) • g.divergenceBilinearTensor cov
        (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x =
      mvfderiv I (g.scalarCurvature cov) x := by
  classical
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  let e := finBasis ℝ (TangentSpace I x)
  let f := (g x).toBilinForm.dualBasis (g.nondegenerate x) e
  have htr (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) A = ∑ i, g x (f i) (A (e i)) := by
    simpa only [f, ContinuousLinearMap.toBilinForm_apply] using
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
    ← hcov.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature hk ht,
    smul_smul]
  norm_num

/-! ### Constancy of the Einstein factor -/

variable {a : M → ℝ} {x : M}

/-- If `Ric = a g` near `x`, then `(∇_v Ric)(u, w) = da(v) g(u, w)` at `x`. -/
private theorem IsMetricCompatible.derivRicciTensor_eq_mvfderiv_mul
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0) (hax : MDiffAt a x)
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • (g y).toBilinForm) (u w v : TangentSpace I x) :
    cov.derivRicciTensor x u w v = mvfderiv I a x v * g x u w := by
  have hu := mdifferentiableAt_extend I E u
  have hw := mdifferentiableAt_extend I E w
  have hfun : (fun y ↦ cov.ricciTensor y (extend E u y) (extend E w y)) =ᶠ[𝓝 x]
      fun y ↦ a y * g y (extend E u y) (extend E w y) := by
    filter_upwards [ha] with y hy
    simp [hy]
  have h := cov.derivRicciTensor_apply hu hw v
  have hg := hcov.mvfderiv_eq hu hw v
  rw [hfun.mvfderiv_eq, mvfderiv_fun_mul hax (g.mdifferentiableAt_apply hk hu hw)] at h
  simp only [extend_apply_self, ha.self_of_nhds, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, hg] at h
  rw [h]
  ring

/-- **Constancy of the Einstein factor**, at a point. Let a torsion-free connection compatible with
a nondegenerate metric `g` have Ricci tensor `Ric = a g` near `x`, in dimension other than two. Then
`a` has derivative `0` at `x`. -/
theorem IsMetricCompatible.hasMFDerivAt_zero_of_ricciTensor_eq_smul
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0)
    (hd : finrank ℝ E ≠ 2)
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • (g y).toBilinForm) :
    HasMFDerivAt I 𝓘(ℝ) a x 0 := by
  classical
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  have hax : MDiffAt a x :=
    (g.contMDiffAt_of_eventually_ricciTensor_eq_smul cov (n := 1) (one_le_two.trans hk) (by simp)
      ha).mdifferentiableAt one_ne_zero
  have hS : g.scalarCurvature cov =ᶠ[𝓝 x] fun y ↦ (finrank ℝ E : ℝ) • a y :=
    ha.mono fun y hy ↦ g.scalarCurvature_eq_of_ricciTensor_eq_smul cov hy
  have hd' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  have hzero (w : TangentSpace I x) : mvfderiv I a x w = 0 := by
    let e := finBasis ℝ (TangentSpace I x)
    -- The divergence of `Ric = a g` is `da`.
    have hdiv : g.divergenceBilinearTensor cov
        (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x w = mvfderiv I a x w := by
      rw [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov _ e,
        ← CovariantDerivative.derivRicciTensor_def]
      conv_rhs => rw [← LinearMap.BilinForm.sum_apply_dualBasis_smul (g.nondegenerate x) e w]
      simp [hcov.derivRicciTensor_eq_mvfderiv_mul hk0 hax ha, mul_comm]
    have h := congr($(hcov
      |>.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature hk ht x) w)
    rw [_root_.smul_apply, hdiv, hS.mvfderiv_eq, mvfderiv_fun_const_smul, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul] at h
    have h' : ((finrank ℝ E : ℝ) - 2) * mvfderiv I a x w = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_left hd'
  have h0 : mfderiv I 𝓘(ℝ) a x = 0 := by
    ext v
    simpa [mvfderiv] using hzero v
  simpa [h0] using hax.hasMFDerivAt

/-- **Constancy of the Einstein factor.** Let a torsion-free connection compatible with a
nondegenerate metric `g`, on a preconnected manifold of dimension other than two, have Ricci tensor
`Ric = a g` for a function `a`. Then `a` is constant. -/
theorem IsMetricCompatible.eq_of_ricciTensor_eq_smul [PreconnectedSpace M]
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0)
    (hd : finrank ℝ E ≠ 2) (ha : ∀ y, cov.ricciTensor y = a y • (g y).toBilinForm) (x y : M) :
    a x = a y :=
  have h (z : M) : HasMFDerivAt I 𝓘(ℝ) a z 0 :=
    hcov.hasMFDerivAt_zero_of_ricciTensor_eq_smul hk ht hd (.of_forall ha)
  MDifferentiable.apply_eq_of_mfderiv_eq_zero (fun z ↦ (h z).mdifferentiableAt)
    (fun z ↦ (h z).mfderiv) x y

/-- Let a torsion-free connection compatible with a nondegenerate metric `g`, on a preconnected
manifold of dimension `d`, have Ricci tensor `Ric = a g` for a function `a`. Then it satisfies the
vacuum Einstein equations with cosmological constant `(d - 2) a(x₀) / 2`, for every point `x₀`. In
dimension two this constant is `0`, although `a` need not be constant. -/
theorem IsMetricCompatible.isVacuumEinstein_of_ricciTensor_eq_smul [PreconnectedSpace M]
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0)
    (ha : ∀ y, cov.ricciTensor y = a y • (g y).toBilinForm) (x₀ : M) :
    g.IsVacuumEinstein cov ((finrank ℝ E - 2) * a x₀ / 2) := by
  refine (g.isVacuumEinstein_def cov _).2 fun x ↦ ?_
  have h : ((finrank ℝ E : ℝ) - 2) * a x₀ = (finrank ℝ E - 2) * a x := by
    by_cases hd : finrank ℝ E = 2
    · simp [hd]
    · rw [hcov.eq_of_ricciTensor_eq_smul hk ht hd ha x₀ x]
  ext u v
  simp [h, ha x, g.scalarCurvature_eq_of_ricciTensor_eq_smul cov (ha x)]
  ring

end TauCeti.Manifold.ContMDiffNondegenerateMetric
