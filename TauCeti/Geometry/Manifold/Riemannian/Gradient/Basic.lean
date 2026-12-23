/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The gradient of a function on a Riemannian manifold

On a manifold `M` whose tangent spaces carry a Riemannian metric, the **gradient** of a function
`f : M → ℝ` at `x` is the tangent vector `grad f x` dual to the differential `df_x` through the
metric: `⟪grad f x, v⟫ = df_x v` for every tangent vector `v`. It is the fibrewise Riesz dual
`Riemannian.Tensor.rieszDual` of `df_x`.

The gradient within a subset is similarly the fibrewise Riesz dual of `mvfderivWithin`.
Its characteristic equations, uniqueness, vanishing, and neighbourhood-restriction laws require
only the pointwise Riemannian bundle structure.

For a `C^{n+1}` function and a `C^n` metric, the gradient is a `C^n` vector field: the evaluations
of `df` on a chart-local frame are `C^n`, and so is the Riesz dual of such a field of covectors
(`Riemannian.Tensor.contMDiffAt_rieszDual`).

## Main declarations

* `TauCeti.Manifold.mgradient`: the gradient of a function.
* `TauCeti.Manifold.mgradientWithin`: the gradient within a subset.
* `TauCeti.Manifold.inner_mgradient`: its characteristic property
  `⟪grad f x, v⟫ = df_x v`, and `TauCeti.Manifold.eq_mgradient_iff`, which identifies the
  gradient from it.
* `TauCeti.Manifold.toLinearMap_mvfderiv_eq_innerₗ_mgradient`: the same property for the bundled
  linear form, `df_x = ⟪grad f x, ·⟫`.
* `TauCeti.Manifold.exists_contMDiffMap_mgradient_eq`: every tangent vector is the gradient of a
  smooth function.
* `IsMIntegralCurve.comp_neg_neg_mgradient`: reversing time turns a negative gradient
  trajectory of `f` into one of `-f`.
* `TauCeti.Manifold.sum_norm_mgradient_mul_sq_le`: localizing the energy density along a partition
  of unity by squares, `∑ᵢ |∇(gᵢ u)|² ≤ (1 + δ) |∇u|² + (1 + δ⁻¹) u² ∑ᵢ |∇gᵢ|²` when
  `∑ᵢ gᵢ² = 1`.
* `TauCeti.Manifold.mgradient_eq_zero_iff`: the gradient vanishes exactly where the
  differential does, and `TauCeti.Manifold.norm_mgradient_eq_norm_mvfderiv`: it has the same
  length as the differential.
* `TauCeti.Manifold.mdifferentiableAt_and_mvfderiv_neg_of_smul_neg_mgradient`: whenever a
  nonnegative multiple of the negative gradient is nonzero, `f` is differentiable and has
  strictly negative derivative in that direction.
* `TauCeti.Manifold.contMDiffAt_mgradient`: the gradient of a function that is `C^{n+1}` at a
  point for a `C^n` metric is `C^n` at that point.
* `TauCeti.Manifold.contMDiff_mgradient`: the gradient of a `C^{n+1}` function for a `C^n`
  metric is a `C^n` vector field.
* `TauCeti.Manifold.contMDiff_mgradient_infty`: the gradient of a `C^∞` function for a `C^∞`
  metric is a `C^∞` vector field.
* `TauCeti.Manifold.continuous_inner_mgradient`: the inner product of the gradients of two `C¹`
  functions is continuous, and so are the length `TauCeti.Manifold.continuous_norm_mgradient` and
  squared length `TauCeti.Manifold.continuous_norm_sq_mgradient` of the gradient.
* `TauCeti.Manifold.mdifferentiableAt_mgradient` and
  `TauCeti.Manifold.mdifferentiable_mgradient`: a `C²` germ or function has a differentiable
  Riemannian gradient section.
* `TauCeti.Manifold.mgradient_add_eventuallyEq`: the gradient is additive near a point near which
  both functions are differentiable.
* `TauCeti.Manifold.contMDiff_neg_mgradient`: the negative gradient of a `C^{n+1}` function
  for a `C^n` metric is `C^n`. For `C²` functions, `ContMDiffAt.neg_mgradient_one`
  and `TauCeti.Manifold.contMDiff_neg_mgradient_one` give the pointwise and global `C¹` results.
* `TauCeti.Manifold.eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient`: for a
  continuous metric, the differential of `f` read in a chart is locally bounded by a multiple of
  the length of the gradient. This is how coordinate estimates for `df` become metric estimates.
* `TauCeti.Manifold.eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm`: the
  sharp converse, comparing the length of the gradient near `p` with the length, for the metric
  at `p`, of the coordinate differential, up to a factor arbitrarily close to `1`, and
  `TauCeti.Manifold.exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm`, its
  coarser form bounding the gradient by a fixed multiple of the plain coordinate differential.
* `TauCeti.Manifold.eventually_norm_fderiv_comp_extChartAt_symm_comp_le_mul_norm_mgradient`: the
  sharp form of the first comparison, bounding the length of the coordinate differential, for the
  metric at `p`, by the length of the gradient up to a factor arbitrarily close to `1`.
-/

public section

open Bundle Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open Riemannian.Tensor

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **gradient** of a function `f : M → ℝ` at `x` for the Riemannian metric: the tangent
vector dual to the differential `df_x`, so that `⟪grad f x, v⟫ = df_x v`. -/
noncomputable def mgradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  rieszDual x (mvfderiv I f x)

/-- The gradient is the fibrewise Riesz dual of the manifold derivative. -/
theorem mgradient_def (f : M → ℝ) (x : M) :
    mgradient I f x = rieszDual x (mvfderiv I f x) := by
  rw [mgradient]

variable {f : M → ℝ} {x : M}

/-- The characteristic property of the gradient: `⟪grad f x, v⟫ = df_x v`. -/
@[simp]
theorem inner_mgradient (v : TangentSpace I x) :
    inner ℝ (mgradient I f x) v = mvfderiv I f x v :=
  inner_rieszDual _ v

/-- The characteristic property of the gradient: `⟪v, grad f x⟫ = df_x v`. -/
@[simp]
theorem inner_mgradient_right (v : TangentSpace I x) :
    inner ℝ v (mgradient I f x) = mvfderiv I f x v := by
  rw [real_inner_comm, inner_mgradient]

/-- The differential of `f` at `x`, as a linear form, is the metric lowering `⟪grad f x, ·⟫` of
the gradient. -/
theorem toLinearMap_mvfderiv_eq_innerₗ_mgradient :
    ((mvfderiv I f x : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x →ₗ[ℝ] ℝ) =
      innerₗ (TangentSpace I x) (mgradient I f x) :=
  LinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.coe_coe, innerₗ_apply_apply, inner_mgradient]

/-- A tangent vector is the gradient exactly when its inner product with every vector `v` is
`df_x v`. -/
theorem eq_mgradient_iff {w : TangentSpace I x} :
    w = mgradient I f x ↔ ∀ v, inner ℝ w v = mvfderiv I f x v :=
  eq_rieszDual_iff_inner_eq

/-- The differential of `f` in the direction of its gradient is the squared length of the
gradient. -/
theorem mvfderiv_apply_mgradient :
    mvfderiv I f x (mgradient I f x) =
      inner ℝ (mgradient I f x) (mgradient I f x) :=
  (inner_mgradient _).symm

/-- The differential of `f` in the direction of its negative gradient is minus the squared norm of
the gradient. -/
theorem mvfderiv_apply_neg_mgradient :
    mvfderiv I f x (-mgradient I f x) = -‖mgradient I f x‖ ^ 2 := by
  rw [map_neg, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]

/-- The gradient vanishes exactly where the differential does. -/
@[simp]
theorem mgradient_eq_zero_iff : mgradient I f x = 0 ↔ mvfderiv I f x = 0 := by
  rw [mgradient, LinearIsometryEquiv.map_eq_zero_iff]

/-- The differential of `f` in the direction of its gradient is positive exactly where the
differential does not vanish. -/
theorem mvfderiv_apply_mgradient_pos_iff :
    0 < mvfderiv I f x (mgradient I f x) ↔ mvfderiv I f x ≠ 0 := by
  rw [mvfderiv_apply_mgradient, real_inner_self_pos, Ne, mgradient_eq_zero_iff]

/-- A nonzero, nonnegative multiple `v` of the negative gradient gives strict descent.
In particular `f` is differentiable at the point, since otherwise its differential would
vanish there. -/
theorem mdifferentiableAt_and_mvfderiv_neg_of_smul_neg_mgradient {v : TangentSpace I x}
    (h : ∃ c : ℝ, 0 ≤ c ∧ v = c • -mgradient I f x) (hv : v ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ) f x ∧ mvfderiv I f x v < 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [smul_ne_zero_iff, neg_ne_zero] at hv
  have hpos := mvfderiv_apply_mgradient_pos_iff.2 (mgradient_eq_zero_iff.not.mp hv.2)
  refine ⟨mdifferentiableAt_of_mvfderiv_apply_ne_zero hpos.ne', ?_⟩
  rw [map_smul, map_neg, smul_eq_mul, mul_neg, neg_lt_zero]
  exact mul_pos (lt_of_le_of_ne hc hv.1.symm) hpos

section Comp

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {ι : N → M} {y : N}
  {u : TangentSpace J y}

/-- If a map `ι` sends a tangent vector `u` to the gradient of `f` at a point where `df` does not
vanish, then `f ∘ ι` increases in the direction `u`. -/
theorem mvfderiv_comp_apply_pos_of_mfderiv_eq_mgradient (hf : MDifferentiableAt I 𝓘(ℝ) f (ι y))
    (hι : MDifferentiableAt J I ι y) (hu : mfderiv J I ι y u = mgradient I f (ι y))
    (hdf : mvfderiv I f (ι y) ≠ 0) : 0 < mvfderiv J (f ∘ ι) y u := by
  rw [mvfderiv_comp_apply y hf hι, hu]
  exact mvfderiv_apply_mgradient_pos_iff.2 hdf

/-- If a map `ι` sends a tangent vector `u` to minus the gradient of `f` at a point where `df` does
not vanish, then `f ∘ ι` decreases in the direction `u`. -/
theorem mvfderiv_comp_apply_neg_of_mfderiv_eq_neg_mgradient
    (hf : MDifferentiableAt I 𝓘(ℝ) f (ι y)) (hι : MDifferentiableAt J I ι y)
    (hu : mfderiv J I ι y u = -mgradient I f (ι y)) (hdf : mvfderiv I f (ι y) ≠ 0) :
    mvfderiv J (f ∘ ι) y u < 0 := by
  rw [mvfderiv_comp_apply y hf hι, hu, map_neg, neg_lt_zero]
  exact mvfderiv_apply_mgradient_pos_iff.2 hdf

end Comp

/-- The gradient vanishes outside the topological support of the function. -/
theorem mgradient_eq_zero_of_notMem_tsupport (hx : x ∉ tsupport f) :
    mgradient I f x = 0 :=
  mgradient_eq_zero_iff.2
    ((notMem_tsupport_iff_eventuallyEq.1 hx).mvfderiv_eq.trans mvfderiv_zero)

variable (I) in
/-- The gradient's topological support lies in the topological support of the scalar function. -/
theorem tsupport_mgradient_subset : tsupport (α := E) (mgradient I f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (mgradient_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport f)

variable (I) in
/-- The gradient of a compactly supported function is compactly supported, since it vanishes off
the support of the function. -/
protected theorem _root_.HasCompactSupport.mgradient (hf : HasCompactSupport f) :
    HasCompactSupport (β := E) (mgradient I f) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_mgradient_subset I)

/-- Pairing the gradient of a compactly supported function with any vector field gives a
compactly supported scalar function. No differentiability assumption is needed. -/
protected theorem _root_.HasCompactSupport.inner_mgradient (hf : HasCompactSupport f)
    (X : Π x : M, TangentSpace I x) :
    HasCompactSupport (fun x ↦ inner ℝ (mgradient I f x) (X x)) := by
  refine (hf.mgradient I).mono' fun x hx ↦ subset_tsupport _ ?_
  exact fun h ↦ hx ((congrArg (fun v ↦ inner ℝ v (X x)) h).trans (inner_zero_left _))

/-- The gradient has the same length as the differential it represents: the Riesz equivalence is
an isometry. -/
theorem norm_mgradient_eq_norm_mvfderiv (f : M → ℝ) (x : M) :
    ‖mgradient I f x‖ = ‖mvfderiv I f x‖ :=
  (rieszDual x).norm_map _

/-- The gradient of a constant function is zero. -/
@[simp]
theorem mgradient_const (c : ℝ) : mgradient I (fun _ : M ↦ c) = 0 := by
  funext x
  simp only [mgradient, mvfderiv_const, LinearIsometryEquiv.map_zero, Pi.zero_apply]

/-- Functions equal near a point have the same gradient there. -/
theorem _root_.Filter.EventuallyEq.mgradient_eq {g : M → ℝ} (h : f =ᶠ[𝓝 x] g) :
    mgradient I f x = mgradient I g x := by
  rw [mgradient_def, h.mvfderiv_eq, ← mgradient_def]

/-- Adding a constant does not change the gradient, without a differentiability assumption. -/
@[simp]
theorem mgradient_add_const (f : M → ℝ) (a : ℝ) :
    mgradient I (fun x ↦ f x + a) = mgradient I f := by
  funext x
  rw [mgradient_def, mgradient_def, mvfderiv_add_const]

/-- Subtracting a constant does not change the gradient, without a differentiability
assumption. -/
@[simp]
theorem mgradient_sub_const (f : M → ℝ) (a : ℝ) :
    mgradient I (fun x ↦ f x - a) = mgradient I f := by
  funext x
  rw [mgradient_def, mgradient_def, mvfderiv_sub_const]

/-- The gradient is additive at a point where both functions are differentiable. -/
theorem mgradient_add_apply {g : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (f + g) x = mgradient I f x + mgradient I g x := by
  simp [mgradient, mvfderiv_add hf hg]

/-- The gradient is additive on differentiable functions. -/
theorem mgradient_add {g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ) g) :
    mgradient I (f + g) = mgradient I f + mgradient I g :=
  funext fun x ↦ mgradient_add_apply (hf x) (hg x)

/-- The gradient is additive near a point where both functions are differentiable nearby. -/
theorem mgradient_add_eventuallyEq {g : M → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) f y)
    (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) g y) :
    ∀ᶠ y in 𝓝 x, mgradient I (f + g) y = (mgradient I f + mgradient I g) y := by
  filter_upwards [hf, hg] with y hfy hgy
  exact mgradient_add_apply hfy hgy

/-- The gradient satisfies the scalar product rule at a point where both factors are
differentiable. -/
theorem mgradient_mul_apply {g : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (f * g) x = f x • mgradient I g x + g x • mgradient I f x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, mvfderiv_mul hf hg]
  simp only [inner_add_left, real_inner_smul_left, inner_mgradient, add_apply, smul_apply,
    smul_eq_mul]

/-- The gradient of a square is twice the value times the gradient of the function. -/
theorem _root_.MDifferentiableAt.mgradient_sq_apply (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    mgradient I (fun y ↦ f y ^ 2) x = (2 * f x) • mgradient I f x := by
  have hsq : (fun y ↦ f y ^ 2) = f * f := funext fun y ↦ pow_two _
  rw [hsq, mgradient_mul_apply hf hf, ← add_smul, two_mul]

/-- The squared gradient norm of a square is four times the squared value times the
original squared gradient norm. -/
theorem _root_.MDifferentiableAt.norm_sq_mgradient_sq (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    ‖mgradient I (fun y ↦ f y ^ 2) x‖ ^ 2 = 4 * ‖mgradient I f x‖ ^ 2 * f x ^ 2 := by
  rw [hf.mgradient_sq_apply]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The gradient satisfies the scalar product rule for differentiable functions. -/
theorem mgradient_mul {g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ) g) :
    mgradient I (f * g) = fun x ↦ f x • mgradient I g x + g x • mgradient I f x :=
  funext fun x ↦ mgradient_mul_apply (hf x) (hg x)

/-- **Localizing the energy density along a partition of unity by squares.** If `∑ᵢ gᵢ² = 1`
at a point `x` where the `gᵢ` and `u` are differentiable, then for every `δ > 0`,
`∑ᵢ |∇(gᵢ u)|² ≤ (1 + δ) |∇u|² + (1 + δ⁻¹) u² ∑ᵢ |∇gᵢ|²` at `x`. -/
theorem sum_norm_mgradient_mul_sq_le {ι : Type*} [Fintype ι] {g : ι → M → ℝ}
    (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ) (g i) x) (hsum : ∑ i, g i x ^ 2 = 1) {u : M → ℝ}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i, ‖mgradient I (g i * u) x‖ ^ 2 ≤
      (1 + δ) * ‖mgradient I u x‖ ^ 2 +
        (1 + δ⁻¹) * u x ^ 2 * ∑ i, ‖mgradient I (g i) x‖ ^ 2 := by
  -- Young's inequality `2 s t ≤ δ s² + δ⁻¹ t²` for the cross term.
  have hyoung (a b : TangentSpace I x) :
      ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 := by
    nlinarith [two_mul_le_add_mul_sq (a := ‖a‖) (b := ‖b‖) hδ, norm_add_le a b, norm_nonneg a,
      norm_nonneg b, norm_nonneg (a + b)]
  calc ∑ i, ‖mgradient I (g i * u) x‖ ^ 2
      ≤ ∑ i, ((1 + δ) * (g i x ^ 2 * ‖mgradient I u x‖ ^ 2) +
          (1 + δ⁻¹) * (u x ^ 2 * ‖mgradient I (g i) x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mgradient_mul_apply (hg i) hu]
        refine (hyoung _ _).trans_eq ?_
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
        ring

/-- The gradient commutes with multiplication by a real constant. -/
@[simp]
theorem mgradient_smul (c : ℝ) :
    mgradient I (c • f) = c • mgradient I f := by
  funext x
  simp [mgradient]

/-- Along the line `f + t g`, the squared length of the gradient is the quadratic polynomial
`‖grad f‖² + 2 t ⟪grad g, grad f⟫ + t² ‖grad g‖²` in `t`. -/
theorem norm_sq_mgradient_add_smul {g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ) g) (t : ℝ) (x : M) :
    ‖mgradient I (f + t • g) x‖ ^ 2 =
      ‖mgradient I f x‖ ^ 2 + 2 * t * inner ℝ (mgradient I g x) (mgradient I f x) +
        t ^ 2 * ‖mgradient I g x‖ ^ 2 := by
  rw [mgradient_add hf (hg.const_smul t), mgradient_smul t]
  simp only [Pi.add_apply, Pi.smul_apply, norm_add_sq_real, norm_smul, inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
  ring

/-- The gradient of `-f` is the opposite of the gradient of `f`. -/
@[simp]
theorem mgradient_neg : mgradient I (-f) x = -mgradient I f x := by
  rw [mgradient, mgradient, mvfderiv_neg]
  exact (rieszDual (I := I) x).toLinearEquiv.map_neg _

/-- The gradient of `a - f` is the opposite of the gradient of `f`. -/
@[simp]
theorem mgradient_const_sub (a : ℝ) : mgradient I (fun y ↦ a - f y) x = -mgradient I f x := by
  rw [← mgradient_neg, mgradient, mgradient, mvfderiv_neg]
  congr 1
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · rw [mvfderiv_fun_sub mdifferentiableAt_const hf, mvfderiv_const, zero_sub]
  · have hf' : ¬MDifferentiableAt I 𝓘(ℝ) (fun y ↦ a - f y) x := fun h ↦
      hf (by simpa [Pi.sub_def] using (mdifferentiableAt_const (c := a)).sub h)
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt hf']

/-- The gradient is subtractive at a point where both functions are differentiable. -/
theorem _root_.MDifferentiableAt.mgradient_sub_apply {g : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (f - g) x = mgradient I f x - mgradient I g x := by
  rw [sub_eq_add_neg f g, mgradient_add_apply hf hg.neg, mgradient_neg, sub_eq_add_neg]

/-- The gradient is subtractive on differentiable functions. -/
theorem _root_.MDifferentiable.mgradient_sub {g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ) g) :
    mgradient I (f - g) = mgradient I f - mgradient I g :=
  funext fun x ↦ (hf x).mgradient_sub_apply (hg x)

/-- The gradient of a finite sum of functions differentiable at `x` is the sum of their
gradients. -/
theorem _root_.Finset.mgradient_sum {ι : Type*} (s : Finset ι) {u : ι → M → ℝ}
    (hu : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (u i) x) :
    mgradient I (fun y ↦ ∑ i ∈ s, u i y) x = ∑ i ∈ s, mgradient I (u i) x := by
  simp only [mgradient, TauCeti.mvfderiv_fun_sum hu]
  exact map_sum (rieszDual (I := I) x).toLinearEquiv _ _

/-- **Reversing time in a negative gradient trajectory.** If `γ` is an integral curve of `-grad f`,
then `t ↦ γ (-t)` is an integral curve of `-grad (-f)`. -/
theorem _root_.IsMIntegralCurve.comp_neg_neg_mgradient {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (-mgradient I f)) :
    IsMIntegralCurve (fun t ↦ γ (-t)) (-mgradient I (-f)) := by
  convert hγ.comp_neg using 1
  funext y
  simp only [Pi.neg_apply, mgradient_neg, neg_neg]

variable {s : Set M}

variable (I) in
/-- The Riemannian gradient within a set, obtained by taking the fibrewise Riesz dual of the
manifold derivative within that set. Like the derivative, it is total. -/
noncomputable def mgradientWithin (f : M → ℝ) (s : Set M)
    (x : M) : TangentSpace I x :=
  rieszDual x (mvfderivWithin I f s x)

/-- The gradient within a set is the Riesz dual of the relative differential. -/
theorem mgradientWithin_def (f : M → ℝ) (s : Set M) (x : M) :
    mgradientWithin I f s x = rieszDual x (mvfderivWithin I f s x) := (rfl)

/-- Pairing the relative gradient with a tangent vector evaluates the relative differential. -/
@[simp]
theorem inner_mgradientWithin_left (v : TangentSpace I x) :
    inner ℝ (mgradientWithin I f s x) v = mvfderivWithin I f s x v := by
  rw [mgradientWithin_def, inner_rieszDual]

/-- The symmetric form of the relative gradient's characteristic equation. -/
@[simp]
theorem inner_mgradientWithin_right (v : TangentSpace I x) :
    inner ℝ v (mgradientWithin I f s x) = mvfderivWithin I f s x v := by
  rw [real_inner_comm, inner_mgradientWithin_left]

/-- On the whole manifold the relative gradient is the gradient. -/
@[simp]
theorem mgradientWithin_univ (f : M → ℝ) :
    mgradientWithin I f univ = mgradient I f := by
  funext x
  apply ext_inner_right ℝ
  intro v
  simp only [inner_mgradientWithin_left, inner_mgradient,
    mvfderivWithin_univ]

/-- The relative gradient is uniquely characterized by its inner products. -/
theorem eq_mgradientWithin_iff {w : TangentSpace I x} :
    w = mgradientWithin I f s x ↔
      ∀ v, inner ℝ w v = mvfderivWithin I f s x v := by
  rw [mgradientWithin_def]
  exact eq_rieszDual_iff_inner_eq

/-- The relative gradient vanishes exactly where the relative differential vanishes. -/
@[simp]
theorem mgradientWithin_eq_zero_iff :
    mgradientWithin I f s x = 0 ↔ mvfderivWithin I f s x = 0 := by
  rw [mgradientWithin_def, LinearIsometryEquiv.map_eq_zero_iff]

/-- Restriction to a neighbourhood does not change the gradient. -/
theorem mgradientWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    mgradientWithin I f s x = mgradient I f x := by
  apply ext_inner_right ℝ
  intro v
  simp only [inner_mgradientWithin_left, inner_mgradient,
    mvfderivWithin, mvfderiv, mfderivWithin_of_mem_nhds hs]

/-- **The gradient is smooth.** For a `C^n` Riemannian metric, the gradient of a `C^{n+1}`
function is a `C^n` vector field at a point. -/
theorem contMDiffAt_mgradient {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) :
    ContMDiffAt I I.tangent n (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
  rw [contMDiffAt_iff_le_ne_infty]
  intro m hmn hm
  have hmn' : m + 1 ≤ n + 1 := by gcongr
  let _ : IsManifold I (m + 1) M := IsManifold.of_le hmn'
  let _ : IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hmn
  have hfm : ContMDiffAt I 𝓘(ℝ) (m + 1) f x := hf.of_le hmn'
  have hm' : m + 1 ≠ ∞ := by simpa using hm
  rcases (contMDiffWithinAt_univ.2 hfm).contMDiffOn'
      (m := m + 1) le_rfl (fun h ↦ (hm' h).elim) with ⟨u, hu, hxu, hfu⟩
  simp only [Set.insert_eq_of_mem, Set.mem_univ, Set.univ_inter] at hfu
  have hopen : IsOpen (chartAt H x).source := (chartAt H x).open_source
  refine contMDiffAt_rieszDual x (mem_chart_source H x) fun j ↦ ?_
  have hframe := contMDiffOn_chartLocalFrame (I := I) (n := m) x j
  rw [TangentBundle.trivializationAt_baseSet] at hframe
  let s := u ∩ (chartAt H x).source
  have hs : IsOpen s := hu.inter hopen
  have hfs : ContMDiffOn I 𝓘(ℝ) (m + 1) f s := hfu.mono Set.inter_subset_left
  have hframes : ContMDiffOn I (I.prod 𝓘(ℝ, E)) m
      (fun y : M ↦ TotalSpace.mk' E y
        (Riemannian.Tensor.chartLocalFrame (I := I) x j y)) s :=
    hframe.mono Set.inter_subset_right
  exact (hfs.contMDiffOn_mvfderiv_apply hs hframes le_rfl).contMDiffAt
    (hs.mem_nhds ⟨hxu, mem_chart_source H x⟩)

/-- **The gradient is smooth.** For a `C^n` Riemannian metric, the gradient of a `C^{n+1}`
function is a `C^n` vector field. -/
theorem contMDiff_mgradient {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) :=
  fun x ↦ contMDiffAt_mgradient (I := I) (f := f) (x := x) (hf x)

/-- A function that is `C²` at a point has a differentiable Riemannian gradient section
there. -/
theorem mdifferentiableAt_mgradient [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  exact (contMDiffAt_mgradient (I := I) (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt (by simp)

/-- **The gradient of a smooth function is smooth.** For a smooth Riemannian metric, the gradient
of a `C^∞` function is a `C^∞` vector field. -/
theorem contMDiff_mgradient_infty [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) :=
  -- `∞ + 1 = ∞` holds by `rfl`, but instance search does not see it.
  have : IsManifold I (∞ + 1) M := ‹IsManifold I ∞ M›
  contMDiff_mgradient (n := ∞) hf

/-- A `C²` function has a differentiable Riemannian gradient section. -/
theorem mdifferentiable_mgradient {f : M → ℝ} [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    MDifferentiable I I.tangent
      (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) :=
  fun x ↦ mdifferentiableAt_mgradient (hf x)

/-- **The negative gradient is smooth.** For a `C^n` Riemannian metric, the negative gradient of a
`C^{n+1}` function is a `C^n` vector field. -/
theorem contMDiff_neg_mgradient {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, -mgradient I f x⟩ : TangentBundle I M)) := by
  simpa only [mgradient_neg] using contMDiff_mgradient (f := -f) hf.neg

/-- At a point where `f` is `C²`, its negative gradient for a `C¹` metric is `C¹`. -/
theorem _root_.ContMDiffAt.neg_mgradient_one [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    ContMDiffAt I I.tangent 1 (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)) x := by
  have : IsManifold I (1 + 1) M := by rwa [one_add_one_eq_two]
  exact ContMDiffAt.neg_section (contMDiffAt_mgradient (n := 1) (by rwa [one_add_one_eq_two]))

/-- `TauCeti.Manifold.contMDiff_neg_mgradient` at `n = 1`, with the smoothness order `1 + 1`
written as `2`, in the form taken by the integral-curve API. -/
theorem contMDiff_neg_mgradient_one [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)) :=
  fun x ↦ (hf x).neg_mgradient_one

/-- For a `C^n` Riemannian metric, the inner product of the gradients of two `C^{n+1}`
functions is `C^n`. -/
theorem contMDiff_inner_mgradient {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] {g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hg : ContMDiff I 𝓘(ℝ) (n + 1) g) :
    ContMDiff I 𝓘(ℝ) n (fun x ↦ inner ℝ (mgradient I f x) (mgradient I g x)) := by
  -- The bundle argument of `ContMDiff.inner_bundle` is not inferred through `TangentSpace`.
  exact ContMDiff.inner_bundle (IB := I) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (b := id)
    (contMDiff_mgradient hf) (contMDiff_mgradient hg)

/-- For a `C^n` Riemannian metric, the squared norm of the gradient of a `C^{n+1}`
function is `C^n`. -/
theorem contMDiff_norm_sq_mgradient {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I 𝓘(ℝ) n (fun x ↦ ‖mgradient I f x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient hf hf

/-- **The inner product of two gradients is continuous.** For a continuous Riemannian metric, the
pointwise inner product `⟪grad f, grad g⟫` of two `C¹` functions is a continuous function. -/
theorem continuous_inner_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ) 1 g) :
    Continuous fun x ↦ inner ℝ (mgradient I f x) (mgradient I g x) := by
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  exact (contMDiff_inner_mgradient (n := 0) (by rwa [zero_add])
    (by rwa [zero_add])).continuous

/-- For a continuous Riemannian metric, the squared length `‖grad f‖²` of the gradient of a `C¹`
function is continuous. -/
theorem continuous_norm_sq_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) 1 f) : Continuous fun x ↦ ‖mgradient I f x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using continuous_inner_mgradient hf hf

/-- For a continuous Riemannian metric, the length `‖grad f‖` of the gradient of a `C¹` function
is continuous. -/
theorem continuous_norm_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) 1 f) : Continuous fun x ↦ ‖mgradient I f x‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using (continuous_norm_sq_mgradient hf).sqrt

/-! ### Comparison with the differential in a chart -/

/-- **The differential in a chart is controlled by the gradient.** Near `p`, the Fréchet
derivative of the coordinate expression of a function `f` in the extended chart at `p` is bounded
by a fixed multiple of the Riemannian length of the gradient of `f`. The constant and the
neighbourhood depend only on the metric, not on `f`: the constant bounds the operator norm of the
inverse of the tangent chart, measured with the metric on its target, which is locally bounded
for a continuous metric. -/
theorem eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ∃ C > 0, ∀ᶠ y in 𝓝 p, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)‖ ≤ C * ‖mgradient I f y‖ := by
  obtain ⟨C, hC, hsymm⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) p
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsymm, chart_source_mem_nhds H p] with y hy hys f
  by_cases hd : DifferentiableAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    positivity
  set e := trivializationAt E (TangentSpace I) p
  -- The tangent chart at `y` is `e` read at `y`, and `e.symmL ℝ y` is its inverse.
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
    (by rwa [extChartAt_source]) hd
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hys] at hmf
  have hw : ∀ w : E, fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) w =
      mvfderiv I f y (e.symmL ℝ y w) := by
    intro w
    have h2 : e.continuousLinearMapAt ℝ y (e.symmL ℝ y w) = w :=
      e.continuousLinearMapAt_symmL (by simpa [e] using hys) w
    calc fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) w
        = fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)
            (e.continuousLinearMapAt ℝ y (e.symmL ℝ y w)) := by rw [h2]
      _ = mvfderiv I f y (e.symmL ℝ y w) := by
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
        exact (DFunLike.congr_fun hmf (e.symmL ℝ y w)).symm
  rw [norm_mgradient_eq_norm_mvfderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [hw]
  calc ‖mvfderiv I f y (e.symmL ℝ y w)‖ ≤ ‖mvfderiv I f y‖ * ‖e.symmL ℝ y w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖mvfderiv I f y‖ * (C * ‖w‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ = C * ‖mvfderiv I f y‖ * ‖w‖ := by ring

/-- **The gradient is sharply controlled by the differential in a chart.** For a continuous
metric and any `r > 1`, near `p` the Riemannian length of the gradient of `f` is at most `r` times
the length of the coordinate differential of `f` in the extended chart at `p`, transported to the
tangent space at `p` by the tangent chart and measured with the metric at `p`. The constant `r`
can be taken arbitrarily close to `1` because the metric read in the chart is continuous. -/
theorem eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (p : M) {r : ℝ}
    (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, ∀ f : M → ℝ,
      DifferentiableAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) →
      ‖mgradient I f y‖ ≤ r * ‖(fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
          TangentSpace I p →L[ℝ] ℝ)‖ := by
  set e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt E
    (fun x : M ↦ TangentSpace I x) p hr, chart_source_mem_nhds H p] with y hy hys f hd
  set ℓ := fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
    (by rwa [extChartAt_source]) hd
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hys] at hmf
  -- `df_y` factors through the tangent space at `p` by `e.symmL p ∘ e_y`, whose norm is `< r`.
  have hfac : mvfderiv I f y = (ℓ ∘L e.continuousLinearMapAt ℝ p) ∘L
      (e.symmL ℝ p ∘L e.continuousLinearMapAt ℝ y) := by
    ext v
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hmf]
    simp only [ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hp, ℓ]
    -- The two sides write the tangent bundle as `TangentSpace I` and as its eta-expansion.
    rfl
  rw [norm_mgradient_eq_norm_mvfderiv, hfac, mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)

/-- **The differential in a chart is sharply controlled by the gradient.** For a continuous metric
and any `r > 1`, near `p` the length of the coordinate differential of `f` in the extended chart
at `p`, transported to the tangent space at `p` by the tangent chart and measured with the metric
at `p`, is at most `r` times the Riemannian length of the gradient of `f`. This is the converse of
`TauCeti.Manifold.eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm`. -/
theorem eventually_norm_fderiv_comp_extChartAt_symm_comp_le_mul_norm_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (p : M) {r : ℝ}
    (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, ∀ f : M → ℝ,
      ‖(fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
          TangentSpace I p →L[ℝ] ℝ)‖ ≤ r * ‖mgradient I f y‖ := by
  set e := trivializationAt E (TangentSpace I) p
  filter_upwards [eventually_norm_symmL_trivializationAt_comp_self_lt E
    (fun x : M ↦ TangentSpace I x) p hr, chart_source_mem_nhds H p] with y hy hys f
  by_cases hd : DifferentiableAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)
  swap
  · refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, fderiv_zero_of_not_differentiableAt hd,
      zero_apply, norm_zero]
    positivity
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
    (by rwa [extChartAt_source]) hd
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hys] at hmf
  -- The coordinate differential read at `p` factors through `df_y` by `e.symmL y ∘ e_p`, whose
  -- norm is `< r`.
  have hfac : (fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) ∘L
      e.continuousLinearMapAt ℝ p : TangentSpace I p →L[ℝ] ℝ) =
      mvfderiv I f y ∘L (e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ p) := by
    ext v
    have h2 : e.continuousLinearMapAt ℝ y (e.symmL ℝ y (e.continuousLinearMapAt ℝ p v)) =
        e.continuousLinearMapAt ℝ p v :=
      e.continuousLinearMapAt_symmL (by simpa [e] using hys) _
    calc fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) (e.continuousLinearMapAt ℝ p v)
        = fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)
            (e.continuousLinearMapAt ℝ y (e.symmL ℝ y (e.continuousLinearMapAt ℝ p v))) := by
          rw [h2]
      _ = mvfderiv I f y (e.symmL ℝ y (e.continuousLinearMapAt ℝ p v)) := by
          rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            NormedSpace.fromTangentSpace_apply]
          exact (DFunLike.congr_fun hmf _).symm
  rw [hfac, norm_mgradient_eq_norm_mvfderiv, mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)

/-- **The gradient is controlled by the plain differential in a chart.** For a continuous metric,
near `p` the Riemannian length of the gradient of `f` is at most a fixed multiple, independent of
`f`, of the operator norm of the coordinate differential of `f` in the extended chart at `p`. -/
theorem exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ∃ C > 0, ∀ᶠ y in 𝓝 p, ∀ f : M → ℝ,
      DifferentiableAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) →
      ‖mgradient I f y‖ ≤ C * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)‖ := by
  set e := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
  refine ⟨2 * (‖e‖ + 1), by positivity, ?_⟩
  filter_upwards [eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) p
    one_lt_two] with y hy f hf
  refine (hy f hf).trans ?_
  rw [mul_assoc]
  gcongr
  rw [mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; linarith)

/-- **Every tangent vector is a gradient.** On a finite-dimensional Hausdorff smooth manifold with a
Riemannian metric, every tangent vector `w` at `x` is the gradient at `x` of a smooth function. -/
theorem exists_contMDiffMap_mgradient_eq [IsManifold I ∞ M] [T2Space M] (x : M)
    (w : TangentSpace I x) : ∃ f : C^∞⟮I, M; ℝ⟯, mgradient I f x = w := by
  obtain ⟨f, -, hfx⟩ := TauCeti.exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (innerSL ℝ w)
  exact ⟨f, (eq_mgradient_iff.2 fun v ↦ by rw [hfx, innerSL_apply_apply]).symm⟩

section ChartComparison

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- Every point has a chart neighbourhood on which the gradient of a function differentiable in
the chart is bounded by a fixed multiple of its chart derivative. -/
theorem exists_norm_mgradient_le_mul_norm_fderiv_chart (p : N) :
    ∃ C > 0, ∃ V : Set N, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt G p).source ∧
      ∀ y ∈ V, ∀ f : N → ℝ,
        DifferentiableAt ℝ (f ∘ (extChartAt J p).symm) (extChartAt J p y) →
        ‖mgradient J f y‖ ≤ C * ‖fderiv ℝ (f ∘ (extChartAt J p).symm) (extChartAt J p y)‖ := by
  obtain ⟨C, hC, hev⟩ :=
    exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := J) p
  obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 (hev.and (chart_source_mem_nhds G p))
  exact ⟨C, hC, V, hVo, hpV, fun y hy ↦ (hVsub hy).2, fun y hy ↦ (hVsub hy).1⟩

omit [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- On a chart neighbourhood where the gradient is controlled by the chart derivative, a uniform
bound on the difference of chart derivatives of two `C¹` functions supported there bounds the
difference of their gradients. -/
theorem norm_mgradient_sub_le_of_chart [J.Boundaryless] {c : N} {C ε : ℝ} (hC : 0 < C)
    {V : Set N} (hVs : V ⊆ (chartAt G c).source)
    (hVb : ∀ y ∈ V, ∀ f : N → ℝ,
      DifferentiableAt ℝ (f ∘ (extChartAt J c).symm) (extChartAt J c y) →
      ‖mgradient J f y‖ ≤ C * ‖fderiv ℝ (f ∘ (extChartAt J c).symm) (extChartAt J c y)‖)
    {u w : N → ℝ} (hu : ContMDiff J 𝓘(ℝ) 1 u) (hw : ContMDiff J 𝓘(ℝ) 1 w)
    (huV : tsupport u ⊆ V) (hwV : tsupport w ⊆ V)
    (h : ∀ y ∈ (chartAt G c).source,
      ‖fderiv ℝ (u ∘ (extChartAt J c).symm) (extChartAt J c y) -
        fderiv ℝ (w ∘ (extChartAt J c).symm) (extChartAt J c y)‖ ≤ ε) (y : N) :
    ‖mgradient J u y - mgradient J w y‖ ≤ C * ε := by
  by_cases hy : y ∈ V
  · have hd1 := differentiableAt_comp_extChartAt_symm_of_mem_source hu c y (hVs hy)
    have hd2 := differentiableAt_comp_extChartAt_symm_of_mem_source hw c y (hVs hy)
    rw [← (hu.mdifferentiableAt one_ne_zero).mgradient_sub_apply
      (hw.mdifferentiableAt one_ne_zero)]
    have hb := hVb y hy (u - w) (hd1.sub hd2)
    rw [Pi.sub_comp, fderiv_sub hd1 hd2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (h y (hVs hy)) hC.le)
  · rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (huV h),
      mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (hwV h), sub_zero, norm_zero]
    exact mul_nonneg hC.le ((norm_nonneg _).trans (h c (mem_chart_source G c)))

end ChartComparison

end TauCeti.Manifold
