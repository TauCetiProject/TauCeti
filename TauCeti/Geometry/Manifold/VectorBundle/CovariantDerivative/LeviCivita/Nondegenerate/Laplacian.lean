/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The Laplacian of a nondegenerate metric

Let `g` be a nondegenerate metric of any signature and let `∇` be a connection on the tangent
bundle. The *Laplacian* of a function `u` is the trace of the endomorphism `v ↦ ∇_v (grad u)`, that
is `∇^μ ∇_μ u`. In a `g`-orthogonal basis it is `∑ i, g(∇_{e_i} (grad u), e_i) / g(e_i, e_i)`.

For the Levi-Civita connection of a Riemannian metric it is the Laplace–Beltrami operator. For a
Lorentzian metric of signature `(-, +, …, +)` it is the wave operator with the sign of
`-∂ₜ² + ∑ ∂ᵢ²`, so it is minus the d'Alembertian `□ = ∂ₜ² - ∑ ∂ᵢ²`.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `laplacian`: the Laplacian of a function with respect to a metric and a connection.
* `laplacian_eq_traceOf`, `laplacian_eq_sum_div`: the Laplacian as the metric trace of the Hessian,
  and in an orthogonal basis.
* `laplacian_const`, `laplacian_zero`, `laplacian_add_const`, `laplacian_const_smul`,
  `laplacian_neg`, `laplacian_add`, `laplacian_sub`: linearity.
* `laplacian_congr_of_eventuallyEq`: locality.
* `contMDiff_laplacian`, `contMDiffOn_laplacian`: the regularity of the Laplacian, on the manifold
  and on an open set.
* `IsLeviCivitaConnection.laplacian_eq`: independence of the choice of the Levi-Civita connection.
* `laplacian_ofRiemannianBundle`: agreement with `TauCeti.Manifold.laplaceBeltrami`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3.
-/

public section

open Bundle Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {u w : M → ℝ} {x : M}

/-- The **Laplacian** `∇^μ ∇_μ u = tr (v ↦ ∇_v (grad u))` of a function `u`, for a nondegenerate
metric `g` of any signature and a connection `∇` on the tangent bundle. For the Levi-Civita
connection of a Lorentzian metric of signature `(-, +, …, +)` this is the wave operator, with the
sign of `-∂ₜ² + ∑ ∂ᵢ²`. -/
def laplacian (u : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (cov (g.gradient u) x).toLinearMap

/-- The defining formula of the Laplacian. -/
theorem laplacian_def (u : M → ℝ) (x : M) :
    g.laplacian cov u x =
      LinearMap.trace ℝ (TangentSpace I x) (cov (g.gradient u) x).toLinearMap := (rfl)

/-- The Laplacian is the metric trace of the Hessian `(v, w) ↦ g(∇_v (grad u), w)`. -/
theorem laplacian_eq_traceOf (u : M → ℝ) (x : M) :
    g.laplacian cov u x = (g x).toBilinForm.traceOf (g.nondegenerate x)
      (g x ∘L cov (g.gradient u) x).toBilinForm :=
  ((g x).toBilinForm.traceOf_eq_trace (g.nondegenerate x) fun _ _ ↦ by simp).symm

/-- In a `g`-orthogonal basis, `∇^μ ∇_μ u = ∑ i, g(∇_{e_i} (grad u), e_i) / g(e_i, e_i)`. -/
theorem laplacian_eq_sum_div {ι : Type*} [Fintype ι] (u : M → ℝ)
    (e : Basis ι ℝ (TangentSpace I x)) (he : (g x).toBilinForm.IsOrthoᵢ e) :
    g.laplacian cov u x =
      ∑ i, g x (cov (g.gradient u) x (e i)) (e i) / g x (e i) (e i) := by
  rw [laplacian_eq_traceOf, LinearMap.BilinForm.traceOf_eq_sum_inv_smul _ _ _ e he]
  simp [inv_mul_eq_div]

/-- The Laplacian of a constant function vanishes. -/
@[simp]
theorem laplacian_const (c : ℝ) (x : M) : g.laplacian cov (fun _ ↦ c) x = 0 := by
  have h : g.gradient (fun _ : M ↦ c) = 0 := funext (g.gradient_const c)
  rw [laplacian_def, h, cov.zero]
  simp

/-- The Laplacian of the zero function vanishes. -/
@[simp]
theorem laplacian_zero (x : M) : g.laplacian cov (0 : M → ℝ) x = 0 :=
  g.laplacian_const cov 0 x

/-- Adding a constant does not change the Laplacian. -/
@[simp]
theorem laplacian_add_const (u : M → ℝ) (c : ℝ) (x : M) :
    g.laplacian cov (fun y ↦ u y + c) x = g.laplacian cov u x := by
  rw [laplacian_def, laplacian_def, funext (g.gradient_add_const u c)]

/-- The Laplacian of `c • u` is `c • ∇^μ ∇_μ u`, for a function `u` which is `C²` at the point. -/
theorem laplacian_const_smul (hk : 1 ≤ k) (c : ℝ) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    g.laplacian cov (c • u) x = c * g.laplacian cov u x := by
  have h : g.gradient (c • u) = c • g.gradient u := funext (g.gradient_const_smul c u)
  rw [laplacian_def, h,
    cov.isCovariantDerivativeOnUniv.smul_const c (g.mdifferentiableAt_gradient hk hu),
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, laplacian_def]

/-- The Laplacian of `-u` is `-∇^μ ∇_μ u`, for a function `u` which is `C²` at the point. -/
theorem laplacian_neg (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    g.laplacian cov (-u) x = -g.laplacian cov u x := by
  rw [← neg_one_smul ℝ u, g.laplacian_const_smul cov hk _ hu, neg_one_mul]

/-- The Laplacian is additive on functions which are `C²` at the point. -/
theorem laplacian_add (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) :
    g.laplacian cov (u + w) x = g.laplacian cov u x + g.laplacian cov w x := by
  have hu' := g.mdifferentiableAt_gradient hk hu
  have hw' := g.mdifferentiableAt_gradient hk hw
  have h : ∀ᶠ y in 𝓝 x, g.gradient (u + w) y = (g.gradient u + g.gradient w) y := by
    filter_upwards [hu.eventually_mdifferentiableAt two_ne_zero,
      hw.eventually_mdifferentiableAt two_ne_zero] with y hy hy'
    exact g.gradient_add_apply hy hy'
  rw [laplacian_def,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (g.mdifferentiableAt_gradient hk (hu.add hw)) (mdifferentiableAt_add_section hu' hw')
      Filter.univ_mem h,
    cov.isCovariantDerivativeOnUniv.add hu' hw', ContinuousLinearMap.toLinearMap_add, map_add,
    laplacian_def, laplacian_def]

/-- The Laplacian of a difference of functions which are `C²` at the point. -/
theorem laplacian_sub (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) :
    g.laplacian cov (u - w) x = g.laplacian cov u x - g.laplacian cov w x := by
  have hw' : ContMDiffAt I 𝓘(ℝ) 2 (-w) x := hw.neg
  rw [sub_eq_add_neg, g.laplacian_add cov hk hu hw', g.laplacian_neg cov hk hw, sub_eq_add_neg]

/-- The Laplacian at `x` of a function which is `C²` at `x` depends only on the function
near `x`. -/
theorem laplacian_congr_of_eventuallyEq (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (h : u =ᶠ[𝓝 x] w) : g.laplacian cov u x = g.laplacian cov w x := by
  rw [laplacian_def, laplacian_def, cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (g.mdifferentiableAt_gradient hk hu)
    (g.mdifferentiableAt_gradient hk (hu.congr_of_eventuallyEq h.symm)) Filter.univ_mem
    (h.eventuallyEq_nhds.mono fun _ hy ↦ g.gradient_eq_of_eventuallyEq hy)]

/-- The Laplacian of a `C^(n+2)` function is `C^n`, for a connection of class `C^n` and a metric of
class `C^(n+1)`. -/
theorem contMDiff_laplacian {n : ℕ∞ω} [CovariantDerivative.ContMDiffCovariantDerivative cov n]
    (hk : n + 1 ≤ k) (hu : ContMDiff I 𝓘(ℝ) (n + 2) u) :
    ContMDiff I 𝓘(ℝ) n (g.laplacian cov u) := by
  have hu' : ContMDiff I 𝓘(ℝ) (n + 1 + 1) u := by
    rwa [add_assoc, one_add_one_eq_two]
  exact (cov.contMDiff_covariantDerivative fun x ↦ g.contMDiffAt_gradient hk (hu' x))
    |>.trace_clm_bundle

/-- On an open set, the Laplacian of a `C^(n+2)` function is `C^n`, for a connection of class `C^n`
and a metric of class `C^(n+1)`. -/
theorem contMDiffOn_laplacian [T2Space M] {n : ℕ∞ω} [ENat.LEInfty n]
    [CovariantDerivative.ContMDiffCovariantDerivative cov n] (hk : n + 1 ≤ k) {s : Set M}
    (hs : IsOpen s) (hu : ContMDiffOn I 𝓘(ℝ) (n + 2) u s) :
    ContMDiffOn I 𝓘(ℝ) n (g.laplacian cov u) s := by
  have hu' : ContMDiffOn I 𝓘(ℝ) (n + 1 + 1) u s := by
    rwa [add_assoc, one_add_one_eq_two]
  exact ((cov.contMDiffCovariantDerivativeOn_of_isOpen hs).contMDiff fun x hx ↦
    (g.contMDiffAt_gradient hk (hu'.contMDiffAt (hs.mem_nhds hx))).contMDiffWithinAt)
    |>.trace_clm_bundle (b := id)

/-- The Laplacian of a function which is `C²` at the point is the same for all Levi-Civita
connections of `g`. -/
theorem IsLeviCivitaConnection.laplacian_eq {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsLeviCivitaConnection cov) (h' : g.IsLeviCivitaConnection cov') (hk : 1 ≤ k)
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) : g.laplacian cov u x = g.laplacian cov' u x := by
  rw [laplacian_def, laplacian_def,
    ContinuousLinearMap.ext (h.uniqueness h' (g.mdifferentiableAt_gradient hk hu))]

/-- For the metric of a Riemannian bundle, regarded as a nondegenerate metric, and its Levi-Civita
connection, the Laplacian is the Laplace–Beltrami operator. -/
@[simp]
theorem laplacian_ofRiemannianBundle [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (u : M → ℝ) :
    (ofRiemannianBundle I M).laplacian (CovariantDerivative.leviCivitaConnection I M) u =
      laplaceBeltrami I u := by
  ext x
  rw [laplacian_def, gradient_ofRiemannianBundle, laplaceBeltrami_def, divergence_def]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
