/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The metric gradient of a nondegenerate metric

Let `g` be a nondegenerate metric of any signature and any class `C^k`, continuous metrics
included, on a manifold `M` modelled on a finite-dimensional space. The *metric gradient* of a
function `u : M → ℝ` is the vector `grad u = (du)^♯` with `g(grad u, v) = du(v)`. In terms of it the
inverse metric on differentials reads `g⁻¹(du, dw) = g(grad u, grad w)`. For a Riemannian metric
on a Riemannian bundle the same vector is `TauCeti.Manifold.mgradient`, defined through the Riesz
dual (`TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient_ofRiemannianBundle`).

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient`: the metric gradient of a function.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.eq_gradient_iff`: the gradient is the only vector
  whose pairing is the differential.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient_eq_of_forall_apply_eq`: the gradient
  depends only on the values of the metric, not on its regularity class.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient_ofRiemannianBundle`: for the metric of a
  Riemannian bundle the gradient is `TauCeti.Manifold.mgradient`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiffAt_gradient`: the gradient of a
  `C^(n+1)` function is `C^n` when the metric is.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.continuousAt_gradient`: the gradient of a `C¹`
  function is continuous, whatever the regularity of the metric.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.dualForm_mvfderiv`: the inverse metric on
  differentials is the metric on gradients.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.orthogonal_span_gradient_pair`: the orthogonal
  complement of two gradients is the common kernel of the differentials.
-/

public section

noncomputable section

open Bundle Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- The *metric gradient* of a function `u` for a nondegenerate metric `g`: the vector
`grad u = (du)^♯` with `g(grad u, v) = du(v)`. In terms of it, `g⁻¹(du, dw) = g(grad u, grad w)`. -/
def gradient (u : M → ℝ) (x : M) : TangentSpace I x :=
  g.sharp x (mvfderiv I u x : TangentSpace I x →ₗ[ℝ] ℝ)

/-- The metric gradient is the sharp of the differential. -/
theorem gradient_def (u : M → ℝ) (x : M) :
    g.gradient u x = g.sharp x (mvfderiv I u x : TangentSpace I x →ₗ[ℝ] ℝ) :=
  (rfl)

/-- Pairing with the metric gradient is the differential. -/
@[simp]
theorem apply_gradient_left (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x (g.gradient u x) v = mvfderiv I u x v :=
  g.apply_sharp_apply x _ v

/-- Pairing with the metric gradient is the differential. -/
@[simp]
theorem apply_gradient_right (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x v (g.gradient u x) = mvfderiv I u x v :=
  g.apply_apply_sharp x _ v

/-- The metric gradient is the only vector whose pairing is the differential. -/
theorem eq_gradient_iff {u : M → ℝ} {x : M} {v : TangentSpace I x} :
    v = g.gradient u x ↔ ∀ w, g x v w = mvfderiv I u x w :=
  g.eq_sharp_iff x v _

variable {g} in
/-- Two nondegenerate metrics with the same values, possibly of different regularity classes, have
the same metric gradients. -/
theorem gradient_eq_of_forall_apply_eq {l : ℕ∞ω}
    {g' : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    (h : ∀ x (v w : TangentSpace I x), g x v w = g' x v w) (u : M → ℝ) :
    g.gradient u = g'.gradient u :=
  funext fun x ↦ g'.eq_gradient_iff.mpr fun w ↦ by rw [← h, apply_gradient_left]

/-- For the metric of a Riemannian bundle structure, the metric gradient is
`TauCeti.Manifold.mgradient`. -/
@[simp]
theorem gradient_ofRiemannianBundle [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (u : M → ℝ) :
    (ofRiemannianBundle I M).gradient u = mgradient I u :=
  funext fun x ↦ eq_mgradient_iff.mpr fun v ↦ by
    rw [← ofRiemannianBundle_apply, apply_gradient_left]

/-- The metric gradient vanishes exactly where the differential does. -/
@[simp]
theorem gradient_eq_zero_iff {u : M → ℝ} {x : M} : g.gradient u x = 0 ↔ mvfderiv I u x = 0 := by
  rw [gradient, map_eq_zero_iff _ (g.sharp x).injective, ← ContinuousLinearMap.toLinearMap_zero,
    ContinuousLinearMap.coe_inj]

/-- The metric gradient of a constant function vanishes. -/
@[simp]
theorem gradient_const (c : ℝ) (x : M) : g.gradient (fun _ : M ↦ c) x = 0 :=
  g.gradient_eq_zero_iff.mpr (mvfderiv_const c)

/-- Functions equal near a point have the same metric gradient there. -/
theorem gradient_eq_of_eventuallyEq {u w : M → ℝ} {x : M} (h : u =ᶠ[𝓝 x] w) :
    g.gradient u x = g.gradient w x := by
  rw [gradient_def, h.mvfderiv_eq, ← gradient_def]

/-- Adding a constant does not change the metric gradient, without a differentiability
assumption. -/
@[simp]
theorem gradient_add_const (u : M → ℝ) (a : ℝ) (x : M) :
    g.gradient (fun y ↦ u y + a) x = g.gradient u x := by
  rw [gradient_def, gradient_def, mvfderiv_add_const]

/-- The metric gradient of `-u` is `-grad u`. -/
@[simp, to_fun gradient_fun_neg]
theorem gradient_neg (u : M → ℝ) (x : M) : g.gradient (-u) x = -g.gradient u x := by
  rw [gradient_def, gradient_def, mvfderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]

/-- The metric gradient of `c • u` is `c • grad u`. -/
@[simp]
theorem gradient_const_smul (c : ℝ) (u : M → ℝ) (x : M) :
    g.gradient (c • u) x = c • g.gradient u x := by
  rw [gradient_def, gradient_def, _root_.mvfderiv_const_smul, ContinuousLinearMap.toLinearMap_smul,
    map_smul]

/-- The metric gradient of `c * u` is `c • grad u`. This is `gradient_const_smul` for a function
written pointwise, in the form in which `simp` writes a real scalar multiple. -/
@[simp]
theorem gradient_const_mul (c : ℝ) (u : M → ℝ) (x : M) :
    g.gradient (fun y ↦ c * u y) x = c • g.gradient u x :=
  g.gradient_const_smul c u x

/-- The metric gradient is additive at a point where both functions are differentiable. -/
@[to_fun gradient_fun_add_apply]
theorem gradient_add_apply {u w : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x)
    (hw : MDifferentiableAt I 𝓘(ℝ) w x) :
    g.gradient (u + w) x = g.gradient u x + g.gradient w x := by
  rw [gradient_def, gradient_def, gradient_def, mvfderiv_add hu hw,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- The metric gradient of a `C^(n+1)` function is `C^n`, for a metric of class `C^k` with
`n ≤ k`. -/
theorem contMDiffAt_gradient {n : ℕ∞ω} (hn : n ≤ k) {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) (n + 1) u x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (g.gradient u x)) x :=
  g.contMDiffAt_sharp hn hu.contMDiffAt_totalSpaceMk_mvfderiv

/-- The metric gradient of a function which is `C²` at `x` is differentiable at `x`, for a metric of
class `C^k` with `1 ≤ k`. -/
theorem mdifferentiableAt_gradient (hk : 1 ≤ k) {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (g.gradient u x)) x :=
  have h : ContMDiffAt I 𝓘(ℝ) (1 + 1) u x := by rwa [one_add_one_eq_two]
  (g.contMDiffAt_gradient hk h).mdifferentiableAt one_ne_zero

/-- The metric gradient of a `C¹` function is continuous, whatever the regularity of the metric. -/
theorem continuousAt_gradient {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 1 u x) :
    ContinuousAt (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (g.gradient u x)) x :=
  (g.contMDiffAt_gradient (n := 0) bot_le (by simpa using hu)).continuousAt

/-- The inverse metric on two differentials is the metric on the two gradients:
`g⁻¹(du, dw) = g(grad u, grad w)`. -/
theorem dualForm_mvfderiv (u w : M → ℝ) (x : M) :
    (g x).toBilinForm.dualForm (g.nondegenerate x) (mvfderiv I u x : TangentSpace I x →ₗ[ℝ] ℝ)
      (mvfderiv I w x : TangentSpace I x →ₗ[ℝ] ℝ) = g x (g.gradient u x) (g.gradient w x) := by
  rw [LinearMap.BilinForm.dualForm_apply, ← flat_eq_toDual, flat_symm, ← gradient_def,
    ← gradient_def, ContinuousLinearMap.toBilinForm_apply]

/-- The orthogonal complement of two gradients is the common kernel of the differentials. -/
theorem orthogonal_span_gradient_pair (u w : M → ℝ) (x : M) :
    (g x).toBilinForm.orthogonal (Submodule.span ℝ {g.gradient u x, g.gradient w x}) =
      (mvfderiv I u x).ker ⊓ (mvfderiv I w x).ker := by
  ext v
  rw [LinearMap.BilinForm.mem_orthogonal_span_pair_iff]
  simp

end TauCeti.Manifold.ContMDiffNondegenerateMetric
