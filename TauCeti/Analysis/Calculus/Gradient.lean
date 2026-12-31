/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.Topology.MetricSpace.Holder
-- Private: the derivative sum and scalar rules, the symmetry of second derivatives, the norm of
-- iterated gradients, the local Lipschitz property of `C¹` maps, the `PiLp` projection norm
-- bounds and the `Lᵖ` postcomposition bounds are used only inside the proofs below.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Complex.Inner
-- Private: the inner product of a projection with a vector of the subspace is used in one proof.
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The gradient is an isometric conjugate-linear image of the Fréchet derivative

Mathlib defines `gradient f x`, written `∇ f x`, as the Riesz representative
`(InnerProductSpace.toDual 𝕜 F).symm (fderiv 𝕜 f x)` of the Fréchet derivative of a scalar
function on an inner product space, and develops its differential calculus. This file records the
three consequences of the defining formula that come from `toDual` being a *conjugate-linear
isometric equivalence*: the gradient has the same norm as the derivative, it is additive, and it
is conjugate-homogeneous. Since `toDual` is moreover continuous, the gradient of an arbitrary
function is Borel measurable, as the Fréchet derivative is.

These are exactly what is needed to see a family of gradients as a conjugate-linear,
norm-preserving image of the corresponding family of derivatives. Over `ℝ` it is linear; for
instance, `φ ↦ ∇ φ` is linear on real-valued test functions, and `‖∇ φ‖` may be estimated by any
theorem about `‖Dφ‖`.

The file also computes the gradient of the squared distance `y ↦ ‖y - x₀‖ ^ 2` and records the
chain rule for the gradient of a real profile composed with a real function.

## Main declarations

* `TauCeti.norm_gradient_eq_norm_fderiv`: `‖∇ f x‖ = ‖fderiv 𝕜 f x‖`.
* `Submodule.norm_fderiv_apply_le_of_mem`: the absolute derivative along a projected
  vector is bounded by the product of its length and the norm of the projected gradient.
* `TauCeti.gradient_eq_of_iteratedFDeriv_one`: equal first iterated derivatives give equal
  gradients, including at different points.
* `TauCeti.gradient_add`: additivity of the gradient at a point of differentiability.
* `TauCeti.gradient_sum`: the gradient of a finite sum is the sum of the gradients at a point where
  all summands are differentiable.
* `TauCeti.gradient_add_const` and `TauCeti.gradient_const_add`: adding a constant does not change
  the gradient.
* `TauCeti.hasGradientAt_inner_const_left` and `TauCeti.gradient_inner_const_left`: the functional
  `y ↦ ⟪v, y⟫_𝕜` has gradient `v`.
* `TauCeti.eq_smul_of_hasGradientAt_of_lt_norm`: over `ℝ`, a function equal to `v ↦ t ⟪a, v⟫_ℝ`
  wherever `‖v‖ ≥ C` has gradient `t a` at every `w` with `‖w‖ > C`.
* `TauCeti.hasGradientAt_euclideanSpace_apply` and `TauCeti.gradient_euclideanSpace_apply`: on
  `EuclideanSpace 𝕜 ι`, the coordinate `y ↦ y i` has gradient `eᵢ`.
* `TauCeti.gradient_const_smul` and `TauCeti.gradient_const_mul`: `∇ (c • f) x = conj c • ∇ f x`
  and `∇ (fun y ↦ c * f y) x = conj c • ∇ f x`.
* `TauCeti.gradient_neg` and `TauCeti.gradient_sub`: the gradient of a negative and of a
  difference.
* `TauCeti.gradient_fun_mul`: the Leibniz rule `∇ (f g) = conj f ∇ g + conj g ∇ f`.
* `TauCeti.gradient_comp_linearIsometryEquiv_right`: `∇ (f ∘ l) x = l⁻¹ (∇ f (l x))` for a
  linear isometry equivalence `l`.
* `TauCeti.gradient_comp_neg`: `∇ (fun y ↦ f (-y)) x = -∇ f (-x)`, and
  `TauCeti.gradient_neg_of_even`: the gradient of an even function is odd.
* `TauCeti.gradient_of_notMem_tsupport`: the gradient vanishes off the topological support.
* `TauCeti.gradient_eq_zero_iff`: `∇ f x = 0 ↔ fderiv 𝕜 f x = 0`.
* `OrthonormalBasis.sum_fderiv_mul_inner`: the expansion
  `∑ i, fderiv 𝕜 f x (b i) * ⟪b i, v⟫_𝕜 = ⟪∇ f x, v⟫_𝕜` in an orthonormal basis `b`.
* `HasCompactSupport.gradient`: the gradient of a compactly supported function is compactly
  supported; `HasCompactSupport.mono_of_forall_gradient`: so is any function vanishing where both
  the function and its gradient vanish.
* `TauCeti.measurable_gradient`: the gradient of any function is measurable.
* `TauCeti.gradient_apply_eq_fderiv_apply_single`: on `EuclideanSpace ℝ ι`, the `i`-th coordinate
  of the gradient `∇ f` is the partial derivative `∂ᵢ f`.
* `TauCeti.gradient_comp_ofLp_apply`: for a function `f` on the sup-normed `ι → ℝ` read on
  `EuclideanSpace ℝ ι` through `WithLp.ofLp`, the `i`-th coordinate of the gradient is `∂ᵢ f`.
* `ContDiff.gradient_right`: over `ℝ`, where `toDual` is linear, the gradient of a `C^{m+1}`
  function is `Cᵐ`, and `ContDiff.continuous_gradient`: that of a `Cⁿ` function with `n ≠ 0` is
  continuous; `ContDiff.locallyLipschitz_neg_gradient`: the negative gradient field of a `C²`
  function is locally Lipschitz; `HasCompactSupport.memLp_gradient`: the gradient of a compactly
  supported `C¹` function is in `Lᵖ(μ)` for every measure `μ` finite on compact sets;
  `ContDiffAt.continuousAt_fderiv_gradient` and
  `ContDiffAt.eventually_differentiableAt_gradient`: the Hessian of a function `C²` at `x` is
  continuous at `x`, and its gradient is differentiable near `x`; `ContDiffAt.gradient`: the
  parametric form, for `x ↦ ∇ (f x) (g x)`;
  `ContDiff.continuous_fderiv_gradient`: the Hessian of a `C²` function is continuous.
* `TauCeti.hasGradientAt_mul_norm_sq_add` and `TauCeti.gradient_mul_norm_sq_add`: over `ℝ`, the
  quadratic `y ↦ (a / 2) ‖y‖² + c` has gradient `a • y` at `y`.
* `TauCeti.gradient_sq_div_two`: the gradient of the half square `x ↦ x ^ 2 / 2` on `ℝ` is the
  identity.
* `TauCeti.hasGradientAt_norm_sq_sub` and `TauCeti.gradient_norm_sq_sub`: over `ℝ`, the function
  `y ↦ ‖y - x₀‖ ^ 2` has gradient `2 • (x - x₀)` at `x`.
* `HasDerivAt.comp_hasGradientAt`: over `ℝ`, the chain rule for the gradient of `f ∘ g`, namely
  `f' • g'` when `f` has derivative `f'` at `g x` and `g` has gradient `g'` at `x`.
* `TauCeti.inner_fderiv_gradient`: over `ℝ`,
  `⟪fderiv ℝ (∇ f) x v, w⟫ = iteratedFDeriv ℝ 2 f x ![v, w]`.
* `TauCeti.norm_fderiv_gradient`: over `ℝ`, `‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖`.
* `ContDiff.exists_norm_gradient_le_and_norm_fderiv_gradient_le`: over `ℝ`, a polynomial bound
  on the second derivative of a `C²` function bounds its gradient and its Hessian polynomially,
  with a common constant and exponent.
* `TauCeti.fderiv_apply_neg_gradient`: over `ℝ`, `fderiv ℝ f x (-∇ f x) = -‖∇ f x‖ ^ 2`, with
  `TauCeti.fderiv_apply_neg_gradient_nonpos` and `TauCeti.mul_norm_neg_gradient_le_neg_fderiv`:
  `f` is nonincreasing along `-∇ f`, and decreases at a rate at least `c ‖-∇ f x‖` where
  `‖∇ f x‖ ≥ c`.
* `HasDerivAt.hasGradientAt_comp_apply`: on `EuclideanSpace ℝ ι`, if `f` has derivative `f'` at
  `x i`, then `y ↦ f (y i)` has gradient `f' • eᵢ` at `x`.
* `TauCeti.norm_smul_gradient_add_smul_gradient_le`: over `ℝ`, the product-rule gradient
  `ζ ∇φ + φ ∇ζ` is bounded by `2 N P` when `ζ`, `∇ζ` are bounded by `N` and `φ`, `∇φ` by `P`.
* `TauCeti.isSymmetric_of_hasFDerivAt_gradient`: over `ℝ`, the derivative of the gradient (the
  Hessian as an endomorphism of `E`) is a symmetric operator wherever it exists, provided the
  function is differentiable nearby.
* `DifferentiableAt.inner_gradient_inner_gradient_eq`: over `ℝ`, wherever `∇ u` is differentiable
  at `x`, `⟪∇ u x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ = ‖∇ u x‖ ^ 2 +`
  `⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2`.
* `IsOpen.exists_gradient_eq_and_eq_of_fderiv_gradient_eq_smul_id`: over `ℝ`, a function whose
  Hessian is `σ id` on a connected open set is `(σ / 2) ‖x‖² + ⟪c, x⟫ + β` there.
* `TauCeti.isLocalMax_sub_inner_of_forall_le` and `TauCeti.eq_gradient_of_forall_le`: over `ℝ`,
  if the affine function `u y + ⟪p, · - y⟫` lies above `u` on a neighbourhood of `y`, then
  `u - ⟪p, ·⟫` has a local maximum at `y`, and `p = ∇ u y` when `u` is differentiable at `y`.
* `TauCeti.norm_gradient_fderiv_apply_le`: `‖∇ (∂ᵥ f) x‖ ≤ ‖v‖ ‖D²f x‖`.
* `TauCeti.norm_iteratedFDeriv_two_sub_le_sum`: the operator norm of `D²f x - D²f y` is at most
  the sum, over an orthonormal basis `(bᵢ)`, of `‖∇ (∂_{bᵢ} f) x - ∇ (∂_{bᵢ} f) y‖`.
* `OrthonormalBasis.holderOnWith_iteratedFDeriv_two_of_dist_gradient_le`: if the gradients of the
  directional derivatives along an orthonormal basis are `α`-Hölder, so is `D²f`.
* `ContinuousLinearMap.norm_gradient_comp_left_le` and
  `ContinuousLinearMap.eLpNorm_gradient_comp_left_le`: composing a map `u` with
  a continuous linear functional `L` gives `‖∇ (L ∘ u) x‖ ≤ ‖L‖ * ‖fderiv 𝕜 u x‖` when `u` is
  differentiable at `x`, and `eLpNorm (∇ (L ∘ u)) p μ ≤ ‖L‖ₑ * eLpNorm (fderiv 𝕜 u) p μ` when
  `u` is `μ`-a.e. differentiable.
* `TauCeti.norm_gradient_piLp_apply_le_norm_fderiv` and
  `TauCeti.eLpNorm_gradient_piLp_apply_le_eLpNorm_fderiv`: the coordinate specializations for a
  `PiLp`-valued (in particular, `EuclideanSpace`-valued) map `u`, giving
  `‖∇ (fun y => u y i) x‖ ≤ ‖fderiv 𝕜 u x‖` when `u` is differentiable at `x` and
  `eLpNorm (∇ (fun y => u y i)) p μ ≤ eLpNorm (fderiv 𝕜 u) p μ` when `u` is `μ`-a.e.
  differentiable.
-/

public section

namespace TauCeti

open InnerProductSpace

open Filter
open scoped ComplexConjugate Gradient Topology

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {f g : F → 𝕜} {x : F}

/-- The gradient has the same norm as the Fréchet derivative it represents: `toDual` is an
isometry. -/
theorem norm_gradient_eq_norm_fderiv (f : F → 𝕜) (x : F) : ‖∇ f x‖ = ‖fderiv 𝕜 f x‖ :=
  (toDual 𝕜 F).symm.norm_map _

/-- Differences of gradients have the same norm as differences of the corresponding Fréchet
derivatives, with no differentiability assumptions. -/
theorem norm_gradient_sub_gradient_eq_norm_fderiv_sub (f g : F → 𝕜) (x : F) :
    ‖∇ f x - ∇ g x‖ = ‖fderiv 𝕜 f x - fderiv 𝕜 g x‖ := by
  simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Equal first iterated derivatives give equal gradients, with no differentiability assumptions. -/
theorem gradient_eq_of_iteratedFDeriv_one {y : F}
    (h : iteratedFDeriv 𝕜 1 f x = iteratedFDeriv 𝕜 1 g y) : ∇ f x = ∇ g y := by
  apply (toDual 𝕜 F).injective
  rw [toDual_gradient, toDual_gradient]
  ext e
  simpa only [iteratedFDeriv_one_apply] using
    congrArg (fun A : F [×1]→L[𝕜] 𝕜 ↦ A (fun _ ↦ e)) h

/-- The gradient is additive wherever both summands are differentiable. -/
theorem gradient_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (f + g) x = ∇ f x + ∇ g x := by
  apply (toDual 𝕜 F).injective
  simp only [toDual_gradient, map_add, fderiv_add hf hg]

/-- The gradient of a finite sum is the sum of the gradients wherever all summands are
differentiable. -/
theorem gradient_sum {ι : Type*} {s : Finset ι} {f : ι → F → 𝕜}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    ∇ (∑ i ∈ s, f i) x = ∑ i ∈ s, ∇ (f i) x := by
  simp only [gradient, fderiv_sum hf, map_sum]

/-- Adding a constant to a function does not change its gradient. -/
@[simp]
theorem gradient_add_const (c : 𝕜) : ∇ (fun y => f y + c) x = ∇ f x := by
  simp only [gradient, fderiv_add_const]

/-- Adding a constant on the left to a function does not change its gradient. -/
@[simp]
theorem gradient_const_add (c : 𝕜) : ∇ (fun y => c + f y) x = ∇ f x := by
  simp only [gradient, fderiv_const_add]

/-- The continuous linear functional `y ↦ inner 𝕜 v y` has gradient `v` at every point `x`. -/
theorem hasGradientAt_inner_const_left (v x : F) :
    HasGradientAt (fun y : F => inner 𝕜 v y) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (innerSL 𝕜 v).hasFDerivAt.congr_fderiv ?_
  ext y
  simp

/-- The continuous linear functional `y ↦ inner 𝕜 v y` has gradient `v` at every point `x`. -/
@[simp]
theorem gradient_inner_const_left (v x : F) :
    ∇ (fun y : F => inner 𝕜 v y) x = v :=
  (hasGradientAt_inner_const_left v x).gradient

/-- **The gradient far out.** If a real function `H` on a real inner product space equals
`t ⟪a, v⟫_ℝ` wherever `‖v‖ ≥ C`, then at every `w` with `‖w‖ > C` its gradient is `t a`. -/
theorem eq_smul_of_hasGradientAt_of_lt_norm {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {H : F → ℝ} {a g w : F} {t C : ℝ}
    (hH : ∀ v, C ≤ ‖v‖ → H v = t * ⟪a, v⟫_ℝ) (hg : HasGradientAt H g w) (hw : C < ‖w‖) :
    g = t • a := by
  have hlin : HasGradientAt (fun v ↦ t * ⟪a, v⟫_ℝ) (t • a) w := by
    simpa only [real_inner_smul_left] using hasGradientAt_inner_const_left (𝕜 := ℝ) (t • a) w
  have heq : H =ᶠ[𝓝 w] fun v ↦ t * ⟪a, v⟫_ℝ :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)
      fun v hv ↦ hH v hv.le
  exact hg.unique (hlin.congr_of_eventuallyEq heq)
/-- On `EuclideanSpace 𝕜 ι`, the coordinate function `y ↦ y i` has gradient `eᵢ` at every point
`x`. -/
theorem hasGradientAt_euclideanSpace_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : EuclideanSpace 𝕜 ι) :
    HasGradientAt (fun y : EuclideanSpace 𝕜 ι => y i) (EuclideanSpace.single i 1) x := by
  have hcoord : (fun y : EuclideanSpace 𝕜 ι => y i) =
      fun y => inner 𝕜 (EuclideanSpace.single i (1 : 𝕜)) y := by
    funext y
    simp [EuclideanSpace.inner_single_left]
  rw [hcoord]
  exact hasGradientAt_inner_const_left _ x

/-- On `EuclideanSpace 𝕜 ι`, the coordinate function `y ↦ y i` has gradient `eᵢ` at every point
`x`. -/
@[simp]
theorem gradient_euclideanSpace_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : EuclideanSpace 𝕜 ι) :
    ∇ (fun y : EuclideanSpace 𝕜 ι => y i) x = EuclideanSpace.single i 1 :=
  (hasGradientAt_euclideanSpace_apply i x).gradient

/-- The gradient is conjugate-homogeneous: `toDual` is conjugate-linear, so scaling the function
by `c` scales the gradient by `conj c`. Over `ℝ` the conjugation is the identity. -/
theorem gradient_const_smul (c : 𝕜) :
    ∇ (c • f) x = conj c • ∇ f x := by
  apply (toDual 𝕜 F).injective
  simp only [toDual_gradient, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply,
    fderiv_const_smul_field, Pi.smul_apply]

/-- The gradient of `y ↦ c * f y` is `conj c • ∇ f x`. Over `ℝ` the conjugation is the
identity. No differentiability hypothesis is needed. -/
@[simp]
theorem gradient_const_mul (c : 𝕜) (f : F → 𝕜) (x : F) :
    ∇ (fun y ↦ c * f y) x = conj c • ∇ f x :=
  gradient_const_smul (f := f) (x := x) c

/-- The gradient of the negative of a function is the negative of its gradient. -/
@[simp]
theorem gradient_neg : ∇ (-f) x = -∇ f x := by
  simpa using gradient_const_smul (f := f) (x := x) (-1 : 𝕜)

/-- The gradient is subtractive wherever both terms are differentiable. -/
theorem gradient_sub (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (f - g) x = ∇ f x - ∇ g x := by
  rw [sub_eq_add_neg, gradient_add hf hg.neg, gradient_neg, sub_eq_add_neg]

/-- **The Leibniz rule for the gradient.** The gradient of a product of functions differentiable
at `x` is `conj (f x) • ∇ g x + conj (g x) • ∇ f x`: `toDual` is conjugate-linear. Over `ℝ` the
conjugation is the identity. -/
theorem gradient_fun_mul (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (fun y => f y * g y) x = conj (f x) • ∇ g x + conj (g x) • ∇ f x := by
  apply (toDual 𝕜 F).injective
  simp only [toDual_gradient, fderiv_fun_mul hf hg, map_add, map_smulₛₗ,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- The gradient transforms under right composition by a linear isometry equivalence `l` as
`∇ (f ∘ l) x = l⁻¹ (∇ f (l x))`. No differentiability hypothesis is needed. -/
theorem gradient_comp_linearIsometryEquiv_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (l : E ≃ₗᵢ[𝕜] F) (f : F → 𝕜) (x : E) :
    ∇ (f ∘ l) x = l.symm (∇ f (l x)) := by
  refine ext_inner_right 𝕜 fun a => ?_
  rw [gradient, gradient, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv l,
    ContinuousLinearEquiv.comp_right_fderiv]
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- The gradient of `y ↦ f (-y)` at `x` is `-∇ f (-x)`. No differentiability hypothesis is
needed. -/
theorem gradient_comp_neg (f : F → 𝕜) (x : F) : ∇ (fun y ↦ f (-y)) x = -∇ f (-x) := by
  simpa [Function.comp_def] using
    gradient_comp_linearIsometryEquiv_right (LinearIsometryEquiv.neg 𝕜 (E := F)) f x

/-- The gradient of an even function, `f (-y) = f y`, is odd: `∇ f (-x) = -∇ f x`. -/
theorem gradient_neg_of_even (hf : ∀ y, f (-y) = f y) (x : F) : ∇ f (-x) = -∇ f x := by
  simpa [hf, neg_eq_iff_eq_neg] using (gradient_comp_neg f x).symm

/-- The gradient vanishes off the topological support of the function, as the Fréchet derivative
does. -/
@[simp]
theorem gradient_of_notMem_tsupport (h : x ∉ tsupport f) : ∇ f x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport 𝕜 h, map_zero]

/-- A function vanishes, together with its gradient, off its topological support. -/
theorem eq_zero_and_gradient_eq_zero_of_notMem_tsupport (h : x ∉ tsupport f) :
    f x = 0 ∧ ∇ f x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport h, gradient_of_notMem_tsupport h⟩

/-- The gradient vanishes exactly where the Fréchet derivative does: `toDual` is injective. -/
theorem gradient_eq_zero_iff : ∇ f x = 0 ↔ fderiv 𝕜 f x = 0 := by
  rw [gradient, map_eq_zero_iff _ (toDual 𝕜 F).symm.injective]

/-- **The inner product with a gradient in an orthonormal basis** `b`: the derivatives of `f` along
`b`, paired with the coordinates of `v`, sum to `⟪∇ f x, v⟫`. No differentiability is needed. -/
theorem _root_.OrthonormalBasis.sum_fderiv_mul_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 F) (f : F → 𝕜) (x v : F) :
    ∑ i, fderiv 𝕜 f x (b i) * ⟪b i, v⟫_𝕜 = ⟪∇ f x, v⟫_𝕜 := by
  simp only [← inner_gradient_left, b.sum_inner_mul_inner]

/-- The gradient of a compactly supported function is compactly supported, as is its Fréchet
derivative (`HasCompactSupport.fderiv`). -/
theorem _root_.HasCompactSupport.gradient (hf : HasCompactSupport f) : HasCompactSupport (∇ f) :=
  hf.mono' fun _ hx ↦ by_contra fun h ↦ hx (gradient_of_notMem_tsupport h)

/-- A function vanishing wherever both `f` and its gradient vanish is compactly supported if `f`
is. -/
theorem _root_.HasCompactSupport.mono_of_forall_gradient {M : Type*} [Zero M] {g : F → M}
    (hf : HasCompactSupport f) (hg : ∀ x, f x = 0 → ∇ f x = 0 → g x = 0) :
    HasCompactSupport g :=
  hf.mono' fun y hy ↦ by_contra fun h ↦
    hy (hg y (image_eq_zero_of_notMem_tsupport h) (gradient_of_notMem_tsupport h))

/-- The gradient is the Riesz representative of the Fréchet derivative, pointwise: `∇ f` is
`(toDual 𝕜 F).symm ∘ fderiv 𝕜 f`. -/
theorem gradient_eq_toDual_symm_comp_fderiv (f : F → 𝕜) :
    ∇ f = (toDual 𝕜 F).symm ∘ fderiv 𝕜 f :=
  rfl

/-- The gradient of an arbitrary function is Borel measurable, as is its Fréchet derivative
(`measurable_fderiv`); no differentiability is assumed, the gradient being `0` where `f` is not
differentiable. -/
@[fun_prop]
theorem measurable_gradient [MeasurableSpace F] [BorelSpace F] (f : F → 𝕜) : Measurable (∇ f) := by
  rw [gradient_eq_toDual_symm_comp_fderiv]
  exact (toDual 𝕜 F).symm.continuous.measurable.comp (measurable_fderiv 𝕜 f)

/-- Over `ℝ` the Riesz isomorphism is a linear isometry, so the gradient of a `C^{m+1}` function
is `Cᵐ`, just as its Fréchet derivative is. -/
theorem _root_.ContDiff.gradient_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (∇ f) :=
  (toDual ℝ E).symm.contDiff.comp (hf.fderiv_right hmn)

/-- The version of `ContDiff.gradient_right` on an open set: over `ℝ`, the gradient of a function
that is `C^{m+1}` on an open set is `Cᵐ` there. -/
theorem _root_.ContDiffOn.gradient_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m n : WithTop ℕ∞} {f : E → ℝ} {s : Set E}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (∇ f) s :=
  (toDual ℝ E).symm.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hs hmn)

/-- Over `ℝ`, the gradient of a `Cⁿ` function with `n ≠ 0` is continuous, as is its Fréchet
derivative (`ContDiff.continuous_fderiv`). -/
theorem _root_.ContDiff.continuous_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f)
    (hn : n ≠ 0) : Continuous (∇ f) :=
  (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv hn)

/-- Over `ℝ`, the negative gradient field `-∇f` of a `C²` function is `C¹`, hence locally
Lipschitz. -/
theorem _root_.ContDiff.locallyLipschitz_neg_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f)
    (hn : 2 ≤ n) : LocallyLipschitz (-∇ f) :=
  (hf.gradient_right (m := 1) (by rwa [one_add_one_eq_two])).neg.locallyLipschitz

/-- Over `ℝ`, the gradient of a compactly supported `C¹` function is in `Lᵖ(μ)` for every
measure `μ` finite on compact sets, being continuous with compact support. -/
theorem _root_.HasCompactSupport.memLp_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {p : ENNReal} {μ : MeasureTheory.Measure E} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    MeasureTheory.MemLp (∇ f) p μ :=
  (hf.gradient_right (m := 0) (by simp)).continuous.memLp_of_hasCompactSupport hfc.gradient

/-- The pointwise form of `ContDiff.gradient_right`: over `ℝ`, the gradient of a function that is
`C^{m+1}` at `x` is `Cᵐ` at `x`. -/
theorem _root_.ContDiffAt.gradient_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m n : WithTop ℕ∞} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (∇ f) x :=
  (toDual ℝ E).symm.contDiff.contDiffAt.comp x (hf.fderiv_right hmn)

/-- The parametric form of `ContDiffAt.gradient_right`, as `ContDiffAt.fderiv` is for the Fréchet
derivative: over `ℝ`, if `f` is jointly `Cⁿ` at `(x₀, g x₀)` and `g` is `Cᵐ` at `x₀` with
`m + 1 ≤ n`, then `x ↦ ∇ (f x) (g x)` is `Cᵐ` at `x₀`. -/
protected theorem _root_.ContDiffAt.gradient {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m n : WithTop ℕ∞} {f : P → E → ℝ} {g : P → E} {x₀ : P}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x₀, g x₀)) (hg : ContDiffAt ℝ m g x₀)
    (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (fun x ↦ ∇ (f x) (g x)) x₀ :=
  (toDual ℝ E).symm.contDiff.contDiffAt.comp x₀ (hf.fderiv hg hmn)

/-- Over `ℝ`, a function that is `C²` at `x` has a Hessian `fderiv ℝ (∇ f)` continuous at `x`. -/
theorem _root_.ContDiffAt.continuousAt_fderiv_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) : ContinuousAt (fderiv ℝ (∇ f)) x :=
  (hf.gradient_right (m := 1) hn).continuousAt_fderiv one_ne_zero

/-- Over `ℝ`, the Hessian `fderiv ℝ (∇ f)` of a `Cⁿ` function with `2 ≤ n` is continuous. -/
theorem _root_.ContDiff.continuous_fderiv_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f)
    (hn : 2 ≤ n) : Continuous (fderiv ℝ (∇ f)) :=
  (hf.gradient_right (m := 1) hn).continuous_fderiv one_ne_zero

/-- Over `ℝ`, the gradient of a function that is `C²` at `x` is differentiable near `x`. -/
theorem _root_.ContDiffAt.eventually_differentiableAt_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (∇ f) y :=
  ((hf.gradient_right (m := 1) hn).eventually (by simp)).mono fun _ hy =>
    hy.differentiableAt one_ne_zero

/-- Over `ℝ`, the quadratic `y ↦ (a / 2) ‖y‖² + c` has gradient `a • y` at `y`. -/
theorem hasGradientAt_mul_norm_sq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a c : ℝ) (y : E) :
    HasGradientAt (fun y : E => a / 2 * ‖y‖ ^ 2 + c) (a • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((HasFDerivAt.norm_sq (hasFDerivAt_id y)).const_mul (a / 2)).add_const
    c).congr_fderiv ?_
  ext z
  simp only [toDual_apply_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, id_eq,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left]
  ring

/-- Over `ℝ`, the gradient of the quadratic `y ↦ (a / 2) ‖y‖² + c` at `y` is `a • y`. -/
theorem gradient_mul_norm_sq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a c : ℝ) (y : E) : ∇ (fun y : E => a / 2 * ‖y‖ ^ 2 + c) y = a • y :=
  (hasGradientAt_mul_norm_sq_add a c y).gradient

/-- The gradient of the half square `x ↦ x ^ 2 / 2` on `ℝ` is the identity. -/
@[simp]
theorem gradient_sq_div_two : ∇ (fun x : ℝ ↦ x ^ 2 / 2) = id := by
  funext y
  have hf : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ 1 / 2 * ‖x‖ ^ 2 + 0 := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [hf, gradient_mul_norm_sq_add, one_smul, id]

/-- **The Hessian is symmetric.** If a real function `f` is differentiable near `x` and its
gradient has derivative `H` at `x`, then `H` is a symmetric operator:
`⟪H v, w⟫ = ⟪v, H w⟫`. This is Schwarz's theorem for the second derivative, read through the
Riesz isomorphism. -/
theorem isSymmetric_of_hasFDerivAt_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} {H : E →L[ℝ] E}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hH : HasFDerivAt (∇ f) H x) :
    (H : E →ₗ[ℝ] E).IsSymmetric := by
  set L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ : ∀ᶠ y in 𝓝 x, HasFDerivAt f (L (∇ f y)) y := hf.mono fun y hy => by
    simpa [L, toDual_gradient] using hy.hasFDerivAt
  intro v w
  simpa [L, real_inner_comm] using
    second_derivative_symmetric_of_eventually h₁ (L.hasFDerivAt.comp x hH) v w

/-- **A function whose Hessian is a constant multiple of the identity is quadratic.** If `ρ` and
its gradient are differentiable on a connected open set `U`, and `D(∇ρ) = σ id` on `U`, then
`∇ρ x = σ x + c` and `ρ x = (σ / 2) ‖x‖² + ⟪c, x⟫ + β` on `U`, for a vector `c` and a real `β`. -/
theorem _root_.IsOpen.exists_gradient_eq_and_eq_of_fderiv_gradient_eq_smul_id {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ρ : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hU' : IsPreconnected U) (hρ : DifferentiableOn ℝ ρ U)
    (hρ' : DifferentiableOn ℝ (∇ ρ) U) {σ : ℝ}
    (hσ : ∀ x ∈ U, fderiv ℝ (∇ ρ) x = σ • ContinuousLinearMap.id ℝ E) :
    ∃ (c : E) (β : ℝ), ∀ x ∈ U, ∇ ρ x = σ • x + c ∧ ρ x = σ / 2 * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ + β := by
  -- Integrate twice: `∇ρ` has the derivative of `x ↦ σ x`, and then `ρ` has the derivative of
  -- `x ↦ σ / 2 ‖x‖² + ⟪c, x⟫`.
  obtain ⟨c, hc⟩ := hU.exists_eq_add_of_fderiv_eq hU' hρ'
    (g := fun x ↦ σ • x) (by fun_prop) fun x hx ↦ by
      rw [hσ x hx]
      exact ((hasFDerivAt_id x).const_smul σ).fderiv.symm
  have hq : ∀ x, HasFDerivAt (fun y : E ↦ σ / 2 * ‖y‖ ^ 2 + ⟪c, y⟫_ℝ)
      (toDual ℝ E (σ • x + c)) x := fun x ↦ by
    refine (((hasFDerivAt_id x).norm_sq.const_mul (σ / 2)).add
      (innerSL ℝ c).hasFDerivAt).congr_fderiv ?_
    ext w
    simp
    ring
  obtain ⟨β, hβ⟩ := hU.exists_eq_add_of_fderiv_eq hU' hρ
    (fun x _ ↦ (hq x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [(hq x).fderiv, ← toDual_gradient, hc hx]
  exact ⟨c, β, fun x hx ↦ ⟨hc hx, hβ hx⟩⟩

/-- If the affine function `u y + ⟪p, · - y⟫` lies above `u` on a neighbourhood `s` of `y`, then
`u - ⟪p, ·⟫` has a local maximum at `y`. -/
theorem isLocalMax_sub_inner_of_forall_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E → ℝ} {s : Set E} {y p : E} (hs : s ∈ 𝓝 y)
    (hp : ∀ x ∈ s, u x ≤ u y + ⟪p, x - y⟫_ℝ) : IsLocalMax (fun x => u x - ⟪p, x⟫_ℝ) y := by
  filter_upwards [hs] with x hx
  have := hp x hx
  rw [inner_sub_right] at this
  linarith

/-- A slope `p` whose affine function `u y + ⟪p, · - y⟫` lies above `u` on a neighbourhood of a
point `y` of differentiability is the gradient: `p = ∇ u y`. -/
theorem eq_gradient_of_forall_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} {s : Set E} {y p : E} (hs : s ∈ 𝓝 y)
    (hu : DifferentiableAt ℝ u y) (hp : ∀ x ∈ s, u x ≤ u y + ⟪p, x - y⟫_ℝ) : p = ∇ u y := by
  have hmax : IsLocalMax (u - ⇑(innerSL ℝ p)) y :=
    (isLocalMax_sub_inner_of_forall_le hs hp).congr
      (.of_forall fun x => by simp only [Pi.sub_apply, innerSL_apply_apply])
  have h0 := hmax.hasFDerivAt_eq_zero (hu.hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt)
  rw [sub_eq_zero] at h0
  rw [gradient, h0, eq_comm, LinearIsometryEquiv.symm_apply_eq]
  ext z
  simp

/-- The gradient of a directional derivative is controlled by the second derivative:
`‖∇ (∂ᵥ f) x‖ ≤ ‖v‖ ‖D²f x‖`, wherever `fderiv ℝ f` is differentiable. -/
theorem norm_gradient_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hx : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) :
    ‖∇ (fun y => fderiv ℝ f y v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [norm_gradient_eq_norm_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [fderiv_clm_apply_const_apply hx v w]
  have h := (iteratedFDeriv ℝ 2 f x).le_opNorm ![w, v]
  rw [iteratedFDeriv_two_apply] at h
  simpa [Fin.prod_univ_two, mul_comm, mul_left_comm, mul_assoc] using h

/-- **The second derivative through the gradients of directional derivatives.** For an
orthonormal basis `(bᵢ)`, the operator norm of `D²f x - D²f y` is at most
`∑ᵢ ‖∇ (∂_{bᵢ} f) x - ∇ (∂_{bᵢ} f) y‖`, wherever `fderiv ℝ f` is differentiable at `x` and `y`.
So a Hölder or Lipschitz bound on the gradients of the directional derivatives of `f` along a basis
is one on `D²f`. -/
theorem norm_iteratedFDeriv_two_sub_le_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} {x y : E} (hx : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hy : DifferentiableAt ℝ (fderiv ℝ f) y) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤
      ∑ i, ‖∇ (fun z => fderiv ℝ f z (b i)) x - ∇ (fun z => fderiv ℝ f z (b i)) y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  -- Expand the second slot in the basis `b`.
  have hB : ∀ z, DifferentiableAt ℝ (fderiv ℝ f) z → iteratedFDeriv ℝ 2 f z m =
      ∑ i, b.repr (m 1) i * ⟪∇ (fun w => fderiv ℝ f w (b i)) z, m 0⟫_ℝ := by
    intro z hz
    rw [iteratedFDeriv_two_apply]
    conv_lhs => rw [← b.sum_repr (m 1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, inner_gradient_left, fderiv_clm_apply_const_apply hz]
  rw [sub_apply, hB x hx, hB y hy, ← Finset.sum_sub_distrib, Fin.prod_univ_two, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, ← inner_sub_left, norm_mul]
  calc ‖b.repr (m 1) i‖ * ‖⟪_, m 0⟫_ℝ‖ ≤ ‖m 1‖ * (‖_‖ * ‖m 0‖) := by
        gcongr
        · exact (PiLp.norm_apply_le (b.repr (m 1)) i).trans_eq (b.repr.norm_map (m 1))
        · exact norm_inner_le_norm _ _
    _ = _ := by ring

/-- If the gradients of the directional derivatives `∂_{bᵢ} u` of a function `u`, along an
orthonormal basis `b`, are `α`-Hölder on `S` with constant `D`, then `D²u` is `α`-Hölder on `S` with
constant `(card ι) D`, wherever `fderiv ℝ u` is differentiable on `S`. -/
theorem _root_.OrthonormalBasis.holderOnWith_iteratedFDeriv_two_of_dist_gradient_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    {α : NNReal} {S : Set E} {u : E → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ (fderiv ℝ u) x)
    (hdir : ∀ i, ∀ x ∈ S, ∀ y ∈ S,
      dist (∇ (fun z => fderiv ℝ u z (b i)) x) (∇ (fun z => fderiv ℝ u z (b i)) y) ≤
        D * dist x y ^ (α : ℝ)) :
    HolderOnWith ((Fintype.card ι : ℝ) * D).toNNReal α (iteratedFDeriv ℝ 2 u) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  calc ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖
      ≤ ∑ i, ‖∇ (fun z => fderiv ℝ u z (b i)) x - ∇ (fun z => fderiv ℝ u z (b i)) y‖ :=
        norm_iteratedFDeriv_two_sub_le_sum b (hdiff x hx) (hdiff y hy)
    _ ≤ ∑ _i : ι, D * dist x y ^ (α : ℝ) :=
        Finset.sum_le_sum fun i _ => by simpa only [dist_eq_norm] using hdir i x hx y hy
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The gradient of `y ↦ ‖y - x₀‖ ^ 2` at `x` is `2 • (x - x₀)`. -/
theorem hasGradientAt_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x₀ x : E) :
    HasGradientAt (fun y : E => ‖y - x₀‖ ^ 2) ((2 : ℝ) • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_norm_sq_sub x₀ x).congr_fderiv ?_
  ext v
  simp

/-- The gradient of `y ↦ ‖y - x₀‖ ^ 2` at `x` is `2 • (x - x₀)`. -/
@[simp]
theorem gradient_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x₀ x : E) : ∇ (fun y : E => ‖y - x₀‖ ^ 2) x = (2 : ℝ) • (x - x₀) :=
  (hasGradientAt_norm_sq_sub x₀ x).gradient

/-- The chain rule for the gradient of a real function composed with a real profile. -/
theorem _root_.HasDerivAt.comp_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℝ → ℝ} {f' : ℝ} {g : E → ℝ} {g' x : E}
    (hf : HasDerivAt f f' (g x)) (hg : HasGradientAt g g' x) :
    HasGradientAt (f ∘ g) (f' • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hf.comp_hasFDerivAt x hg).congr_fderiv ?_
  ext v
  simp

/-- Over `ℝ`, the inner product of the derivative of the gradient with a vector equals the second
Fréchet derivative: `⟪fderiv ℝ (∇ f) x v, w⟫ = iteratedFDeriv ℝ 2 f x ![v, w]`. No
differentiability assumption is needed. -/
theorem inner_fderiv_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x v w : E) :
    ⟪fderiv ℝ (∇ f) x v, w⟫_ℝ = iteratedFDeriv ℝ 2 f x ![v, w] := by
  rw [iteratedFDeriv_two_apply, ← toDual_comp_gradient, LinearIsometryEquiv.comp_fderiv]
  simpa using (toDual_apply_apply (𝕜 := ℝ)).symm

/-- Over `ℝ`, the derivative of the gradient has the norm of the second Fréchet derivative:
`‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖`. No differentiability assumption is needed. -/
theorem norm_fderiv_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  simpa only [iteratedGradientChain_succ, iteratedGradientChain_zero] using
    norm_iteratedGradientChain f 1 x

/-- Over `ℝ`, if the second derivative of a `Cⁿ` function `f` with `2 ≤ n` satisfies
`‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m`, then its gradient and its Hessian `fderiv ℝ (∇ f)` are bounded by
`K (1 + ‖x‖) ^ k`, with a common constant `K` and exponent `k`. -/
theorem _root_.ContDiff.exists_norm_gradient_le_and_norm_fderiv_gradient_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞}
    {f : E → ℝ} (hf : ContDiff ℝ n f) (hn : 2 ≤ n) {C : ℝ} {m : ℕ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ∃ (K : ℝ) (k : ℕ), (∀ x, ‖∇ f x‖ ≤ K * (1 + ‖x‖) ^ k) ∧
      ∀ x, ‖fderiv ℝ (∇ f) x‖ ≤ K * (1 + ‖x‖) ^ k := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) hn).differentiable one_ne_zero
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨‖fderiv ℝ f 0‖ + C, m + 1, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [norm_gradient_eq_norm_fderiv]
    exact hd.norm_fderiv_le_mul_one_add_norm_pow_succ hC x
  · rw [norm_fderiv_gradient]
    exact (hC x).trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _))
      (pow_le_pow_right₀ (by simp) (by omega)) (by positivity) (by positivity))

/-- For a C² real function, differentiating its gradient in a fixed direction gives the
gradient of the derivative in that direction. -/
theorem _root_.ContDiffAt.fderiv_gradient_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (e : E) :
    fderiv ℝ (∇ u) x e = ∇ (fun y ↦ fderiv ℝ u y e) x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_fderiv_gradient, iteratedFDeriv_two_apply, inner_gradient_left,
    fderiv_clm_apply_const_apply
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  exact hu.isSymmSndFDerivAt (by norm_num) e v

/-- **The pointwise Rellich identity.** Wherever `∇ u` is differentiable at `x`,
`⟪∇ u x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ = ‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2`,
by symmetry of the Hessian (`TauCeti.isSymmetric_of_hasFDerivAt_gradient`). -/
theorem _root_.DifferentiableAt.inner_gradient_inner_gradient_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} {x : E}
    (hd : DifferentiableAt ℝ (∇ u) x) :
    ⟪∇ u x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ =
      ‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ / 2 := by
  have hw : HasFDerivAt (fun y ↦ ‖∇ u y‖ ^ 2) _ x := hd.hasFDerivAt.norm_sq
  by_cases h0 : ∇ u x = 0
  · simp [h0, inner_gradient_right, hw.fderiv]
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
    filter_upwards [hd.continuousAt.eventually (eventually_ne_nhds h0)] with y hy
    exact by_contra fun h ↦ hy (gradient_eq_zero_iff.2 (fderiv_zero_of_not_differentiableAt h))
  have hP : HasFDerivAt (fun y ↦ ⟪y, ∇ u y⟫_ℝ) _ x :=
    (hasFDerivAt_id x).inner ℝ hd.hasFDerivAt
  have hsym : ⟪fderiv ℝ (∇ u) x (∇ u x), x⟫_ℝ = ⟪∇ u x, fderiv ℝ (∇ u) x x⟫_ℝ :=
    isSymmetric_of_hasFDerivAt_gradient hdiff hd.hasFDerivAt (∇ u x) x
  rw [inner_gradient_right, inner_gradient_right, hP.fderiv, hw.fderiv]
  simp [-inner_gradient_left, fderivInnerCLM_apply]
  linarith [hsym, real_inner_comm x (fderiv ℝ (∇ u) x (∇ u x))]

/-- Over `ℝ`, a function decreases along its negative gradient at the rate `‖∇ f x‖ ^ 2`:
`fderiv ℝ f x (-∇ f x) = -‖∇ f x‖ ^ 2`. No differentiability assumption is needed. -/
theorem fderiv_apply_neg_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) : fderiv ℝ f x (-∇ f x) = -‖∇ f x‖ ^ 2 := by
  rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq]

/-- Over `ℝ`, a function is nonincreasing along its negative gradient. -/
theorem fderiv_apply_neg_gradient_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) : fderiv ℝ f x (-∇ f x) ≤ 0 := by
  rw [fderiv_apply_neg_gradient]
  exact neg_nonpos.2 (sq_nonneg _)

/-- Over `ℝ`, where `‖∇ f x‖ ≥ c`, the function `f` decreases along `-∇ f x` at a rate at least
`c` times the speed `‖-∇ f x‖`. -/
theorem mul_norm_neg_gradient_le_neg_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} {c : ℝ} (h : c ≤ ‖∇ f x‖) :
    c * ‖-∇ f x‖ ≤ -fderiv ℝ f x (-∇ f x) := by
  rw [fderiv_apply_neg_gradient, neg_neg, norm_neg, sq]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- **The gradient in Euclidean coordinates**: the `i`-th coordinate of the gradient of a real
function on `ℝⁿ` is its derivative in the `i`-th coordinate direction. No differentiability is
needed. -/
theorem gradient_apply_eq_fderiv_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ∇ f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- **The gradient in the coordinates of `ι → ℝ`**: for a real function `f` on the sup-normed
space `ι → ℝ`, read on Euclidean space through `WithLp.ofLp`, the `i`-th coordinate of the
gradient is the partial derivative of `f` in the direction `Pi.single i 1`. No differentiability
is needed. -/
theorem gradient_comp_ofLp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    ∇ (fun y : EuclideanSpace ℝ ι => f y.ofLp) x i = fderiv ℝ f x.ofLp (Pi.single i 1) := by
  have h := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).comp_right_fderiv (f := f) (x := x)
  rw [PiLp.coe_continuousLinearEquiv, Function.comp_def] at h
  rw [gradient_apply_eq_fderiv_apply_single, h, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.coe_continuousLinearEquiv, PiLp.ofLp_single]

/-- The real coordinate of the gradient on the complex plane is the derivative in direction
`1`. -/
theorem re_gradient_eq_fderiv_apply_one (g : ℂ → ℝ) (z : ℂ) :
    (∇ g z).re = fderiv ℝ g z 1 := by
  calc
    _ = inner ℝ (∇ g z) (1 : ℂ) := by
      rw [real_inner_comm, Complex.real_inner_one_left]
    _ = _ := inner_gradient_left

/-- The imaginary coordinate of the gradient on the complex plane is the derivative in direction
`I`. -/
theorem im_gradient_eq_fderiv_apply_I (g : ℂ → ℝ) (z : ℂ) :
    (∇ g z).im = fderiv ℝ g z Complex.I := by
  calc
    _ = inner ℝ (∇ g z) Complex.I := (Complex.real_inner_I_right _).symm
    _ = _ := inner_gradient_left

/-- **The gradient of a function of one Euclidean coordinate.** If `f` has derivative `f'` at
`x i`, then `y ↦ f (y i)` has gradient `f' • eᵢ` at `x`. -/
theorem _root_.HasDerivAt.hasGradientAt_comp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} {f' : ℝ} {x : EuclideanSpace ℝ ι} {i : ι} (hf : HasDerivAt f f' (x i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι => f (y i)) (f' • EuclideanSpace.single i 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.comp_hasFDerivAt x
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun y => ?_)
  simp [EuclideanSpace.inner_single_left]

/-- The gradient `ζ ∇φ + φ ∇ζ` of a product is bounded by `2 N P` when `|ζ|, ‖∇ζ‖ ≤ N` and
`|φ|, ‖∇φ‖ ≤ P`. -/
theorem norm_smul_gradient_add_smul_gradient_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ζ φ : E → ℝ} {N P : ℝ} (hζN : ∀ x, |ζ x| ≤ N)
    (hgradN : ∀ x, ‖∇ ζ x‖ ≤ N) (hφP : ∀ x, |φ x| ≤ P) (hgradP : ∀ x, ‖∇ φ x‖ ≤ P) (x : E) :
    ‖ζ x • ∇ φ x + φ x • ∇ ζ x‖ ≤ 2 * N * P := by
  have hN : 0 ≤ N := (abs_nonneg _).trans (hζN x)
  calc ‖ζ x • ∇ φ x + φ x • ∇ ζ x‖ ≤ |ζ x| * ‖∇ φ x‖ + |φ x| * ‖∇ ζ x‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ N * P + P * N := by
        gcongr
        exacts [hζN x, hgradP x, (abs_nonneg _).trans (hφP x), hφP x, hgradN x]
    _ = 2 * N * P := by ring

/-- Composing a map `u` differentiable at `x` with a continuous linear functional `L` bounds the
norm of its gradient at `x` by `‖L‖ * ‖fderiv 𝕜 u x‖`. -/
theorem _root_.ContinuousLinearMap.norm_gradient_comp_left_le {G : Type*}
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] (L : G →L[𝕜] 𝕜) {u : F → G}
    (hu : DifferentiableAt 𝕜 u x) :
    ‖∇ (L ∘ u) x‖ ≤ ‖L‖ * ‖fderiv 𝕜 u x‖ := by
  rw [norm_gradient_eq_norm_fderiv, L.fderiv_comp_left hu]
  exact L.opNorm_comp_le _

/-- The gradient of any coordinate `y ↦ u y i` of a `PiLp`-valued (in particular,
`EuclideanSpace`-valued) map differentiable at `x` has norm at most `‖fderiv 𝕜 u x‖`. -/
theorem norm_gradient_piLp_apply_le_norm_fderiv {ι : Type*} [Fintype ι] {q : ENNReal} [Fact (1 ≤ q)]
    {u : F → PiLp q (fun _ : ι => 𝕜)} (hu : DifferentiableAt 𝕜 u x) (i : ι) :
    ‖∇ (fun y => u y i) x‖ ≤ ‖fderiv 𝕜 u x‖ := by
  let L : PiLp q (fun _ : ι => 𝕜) →L[𝕜] 𝕜 := PiLp.proj q (fun _ : ι => 𝕜) i
  rw [show (fun y => u y i) = L ∘ u from funext fun y => (PiLp.proj_apply q _ i (u y)).symm]
  calc ‖∇ (L ∘ u) x‖
      ≤ ‖L‖ * ‖fderiv 𝕜 u x‖ := L.norm_gradient_comp_left_le hu
    _ ≤ 1 * ‖fderiv 𝕜 u x‖ := by
        gcongr
        exact PiLp.norm_proj_le_one i
    _ = ‖fderiv 𝕜 u x‖ := one_mul _

/-- Composing a `μ`-a.e. differentiable map `u` with a continuous linear functional `L` bounds
the `Lᵖ` seminorm of `∇ (L ∘ u)` by `‖L‖ₑ * eLpNorm (fderiv 𝕜 u) p μ`. -/
theorem _root_.ContinuousLinearMap.eLpNorm_gradient_comp_left_le {G : Type*}
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [MeasurableSpace F] (L : G →L[𝕜] 𝕜)
    {μ : MeasureTheory.Measure F} {u : F → G} (hu : ∀ᵐ x ∂μ, DifferentiableAt 𝕜 u x)
    (p : ENNReal) :
    MeasureTheory.eLpNorm (∇ (L ∘ u)) p μ ≤ ‖L‖ₑ * MeasureTheory.eLpNorm (fderiv 𝕜 u) p μ := by
  let T : (F →L[𝕜] G) →L[𝕜] (F →L[𝕜] 𝕜) := L.postcomp F
  have hgrad_ae : ∇ (L ∘ u) =ᵐ[μ] fun x => (toDual 𝕜 F).symm (T (fderiv 𝕜 u x)) :=
    hu.mono fun x hx => by
      dsimp only [T]
      rw [gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply, L.fderiv_comp_left hx,
        ContinuousLinearMap.postcomp_apply]
  calc MeasureTheory.eLpNorm (∇ (L ∘ u)) p μ
      = MeasureTheory.eLpNorm (fun x => (toDual 𝕜 F).symm (T (fderiv 𝕜 u x))) p μ :=
          MeasureTheory.eLpNorm_congr_ae hgrad_ae
    _ = MeasureTheory.eLpNorm (fun x => T (fderiv 𝕜 u x)) p μ :=
          (toDual 𝕜 F).symm.eLpNorm_comp _ p μ
    _ ≤ ‖T‖ₑ * MeasureTheory.eLpNorm (fderiv 𝕜 u) p μ := T.eLpNorm_comp_le
    _ ≤ ‖L‖ₑ * MeasureTheory.eLpNorm (fderiv 𝕜 u) p μ := by
          gcongr
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal L.norm_postcomp_le

/-- The `Lᵖ` seminorm of the gradient of any coordinate `y ↦ u y i` of a `μ`-a.e.
differentiable `PiLp`-valued (in particular, `EuclideanSpace`-valued) map `u` is at most the
`Lᵖ` seminorm of `fderiv 𝕜 u`. -/
theorem eLpNorm_gradient_piLp_apply_le_eLpNorm_fderiv {ι : Type*} [Fintype ι] {q : ENNReal}
    [Fact (1 ≤ q)] [MeasurableSpace F] {μ : MeasureTheory.Measure F}
    {u : F → PiLp q (fun _ : ι => 𝕜)} (hu : ∀ᵐ x ∂μ, DifferentiableAt 𝕜 u x)
    (p : ENNReal) (i : ι) :
    MeasureTheory.eLpNorm (∇ (fun y => u y i)) p μ ≤ MeasureTheory.eLpNorm (fderiv 𝕜 u) p μ := by
  let L : PiLp q (fun _ : ι => 𝕜) →L[𝕜] 𝕜 := PiLp.proj q (fun _ : ι => 𝕜) i
  rw [show (fun y => u y i) = L ∘ u from funext fun y => (PiLp.proj_apply q _ i (u y)).symm]
  calc MeasureTheory.eLpNorm (∇ (L ∘ u)) p μ
      ≤ ‖L‖ₑ * MeasureTheory.eLpNorm (fderiv 𝕜 u) p μ :=
          L.eLpNorm_gradient_comp_left_le hu p
    _ ≤ 1 * MeasureTheory.eLpNorm (fderiv 𝕜 u) p μ := by
        gcongr
        exact PiLp.eNorm_proj_le_one i
    _ = MeasureTheory.eLpNorm (fderiv 𝕜 u) p μ := one_mul _

end TauCeti

namespace Submodule

open scoped Gradient InnerProductSpace

/-- The derivative in a direction belonging to a subspace is bounded by the norm of the
projected gradient times the norm of the direction. -/
theorem norm_fderiv_apply_le_of_mem {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (S : Submodule 𝕜 E) [S.HasOrthogonalProjection]
    (f : E → 𝕜) (x : E) {w : E} (hw : w ∈ S) :
    ‖fderiv 𝕜 f x w‖ ≤ ‖S.starProjection (∇ f x)‖ * ‖w‖ := by
  rw [← inner_gradient_left, ← inner_starProjection_left_of_mem hw (∇ f x)]
  exact norm_inner_le_norm _ _

end Submodule
