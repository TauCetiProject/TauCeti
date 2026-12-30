/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic
-- Private: symmetry of the second derivative, strict differentiability, and the
-- gradient/Fréchet-derivative norm comparison are used only in proofs below.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Linearization of the negative-gradient field at a Morse critical point

The stable-manifold theorem starts with the derivative of the vector field at an equilibrium. For
a gradient field on a real Hilbert space, the second derivative of the function naturally takes
values in the continuous dual. The Riesz equivalence turns it into an endomorphism of the original
space, which is the derivative of the gradient: `TauCeti.hessianOperator`, the order-one field of
`TauCeti.iteratedGradientChain`.

At a twice continuously differentiable point this operator is self-adjoint, by symmetry of the
second derivative. At a nondegenerate critical point it is invertible, and the negative-gradient
field has derivative `-hessianOperator f x`. Consequently the field is its invertible linear part
up to a remainder of order `o(‖y - x‖)`. The characterization
`TauCeti.isNondegenerateCriticalPoint_iff_neg_gradient_linearization` packages exactly the
equilibrium and invertible-linearization hypotheses needed for the stable-manifold theorem in the
gradient setting.

The definition uses Mathlib's totalized Fréchet derivative, just as
`TauCeti.IsNondegenerateCriticalPoint` and `TauCeti.hessianQuadraticForm` do. Regularity enters the
results that identify the operator as the derivative of the gradient and prove self-adjointness.

## Main declarations

* `TauCeti.hessianOperator`: the Riesz-represented Hessian as an endomorphism of the Hilbert space.
* `TauCeti.hessianOperator_eq_continuousLinearMapOfBilin`: its Riesz formula.
* `OrthonormalBasis.toMatrix_hessianOperator_apply` and `OrthonormalBasis.det_hessianOperator`:
  its entries and its determinant in an orthonormal basis.
* `OrthonormalBasis.isSymm_toMatrix_hessianOperator`: for a `C²` function its matrix in an
  orthonormal basis is symmetric.
* `TauCeti.hessianOperator_single_apply`: for a `C²` function on `ℝⁿ`, its entries in the
  standard basis are the second partial derivatives.
* `ContDiffAt.contDiffAt_hessianOperator`: pointwise regularity of the Hessian field.
* `ContDiffAt.exists_norm_hessianOperator_sub_le_of_norm_sub_le`: for `f` of class `C³` at `x`, a
  bound on the distance from a curve to `x` gives one, with a larger constant, on the Hessian.
* `ContDiffAt.fderiv_hessianOperator_apply`: its directional derivative is the Hessian of the
  directional derivative of the function.
* `TauCeti.norm_hessianOperator`: its operator norm is that of the second Fréchet derivative.
* `TauCeti.hessianOperator_congr_of_eventuallyEq`: the operator depends only on the germ of the
  function at the point.
* `TauCeti.hessianOperator_neg`: the Hessian operator of `-f` is the negative of that of `f`.
* `TauCeti.hessianOperator_const_smul`: the Hessian operator is homogeneous in the function, with
  no regularity assumption.
* `TauCeti.hessianOperator_add` and `TauCeti.hessianOperator_sum`: at a point near which the
  functions are differentiable and at which their gradients are differentiable, the Hessian
  operator of a sum is the sum of the Hessian operators.
* `ContDiff.contDiff_hessianOperator`: the Hessian operator of a `C^{m+2}` function is `Cᵐ`.
* `ContDiffAt.isSelfAdjoint_hessianOperator`: symmetry of the second derivative becomes
  self-adjointness of the Hessian operator.
* `ContDiffAt.gradient_fderiv_apply`: the gradient of the directional derivative `∂ᵥ f` is the
  Hessian operator applied to `v`.
* `ContDiffAt.hasFDerivAt_neg_gradient`: the derivative of `-∇ f` is the negative Hessian
  operator.
* `ContDiffAt.hasDerivAt_gradient_comp`: the derivative of the gradient along a curve is the
  Hessian operator applied to the velocity.
* `TauCeti.negativeGradientRemainder`: the nonlinear part of the negative-gradient field after
  subtracting its linearization at a chosen point.
* `ContDiffAt.exists_lipschitzOnWith_negativeGradientRemainder`: on a sufficiently small ball,
  the nonlinear remainder has any prescribed positive Lipschitz constant.
* `ContDiffAt.neg_gradient_sub_linearization_isLittleO`: at a `C²` critical point the nonlinear
  remainder after subtracting the linearization is little-o of the displacement.
* `ContDiffAt.exists_norm_gradient_le_mul_norm_sub`: the gradient form of the local upper
  estimate `ContDiffAt.exists_norm_fderiv_le_mul_norm_sub` near a critical point.
* `TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_gradient` and
  `TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_gradient_sq`: the gradient forms
  of the local lower and Łojasiewicz estimates
  `TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_fderiv` and
  `TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_fderiv_sq` near a nondegenerate
  critical point, which hold on any normed space and are proved in
  `TauCeti.Analysis.Calculus.Morse.Basic`.
* `TauCeti.exists_mul_abs_sub_le_norm_gradient_sq_neg`: Łojasiewicz's gradient inequality for
  `f` at a point gives the same inequality for `-f`.
* `TauCeti.isNondegenerateCriticalPoint_iff_neg_gradient_linearization`: nondegenerate critical
  points are exactly the equilibria with invertible negative-gradient linearization, under `C²`
  regularity.
* `LinearMap.IsSymmetric.hessianOperator_inner_apply_self_div_two` and
  `LinearMap.IsSymmetric.isNondegenerateCriticalPoint_inner_apply_self_div_two`: the quadratic
  function `y ↦ ⟪S y, y⟫ / 2` of a symmetric operator `S` has Hessian operator `S`, and `0` is a
  nondegenerate critical point of it when `S` is invertible.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f g : E → ℝ} {x : E}

/-- The Hessian of `f` at `x` as an endomorphism of the Hilbert space: the order-one field
`TauCeti.iteratedGradientChain f 1` of the iterated-gradient chain, that is, the Fréchet derivative
of the gradient. Its inner product with `w` is the second derivative of `f` evaluated on `v, w`.

The definition is meaningful without regularity because Mathlib's Fréchet derivative is
totalized by zero. Twice continuous differentiability is assumed when this operator is used as
the derivative of the gradient. -/
def hessianOperator (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  iteratedGradientChain f 1 x

/-- The Fréchet derivative of the gradient is the Hessian operator, with no regularity assumption:
both sides use Mathlib's totalized derivatives. -/
theorem fderiv_gradient (f : E → ℝ) (x : E) : fderiv ℝ (∇ f) x = hessianOperator f x := by
  rw [hessianOperator, iteratedGradientChain_succ, iteratedGradientChain_zero]

/-- The inner-product characterization of the Hessian operator. -/
@[simp]
theorem inner_hessianOperator_left (f : E → ℝ) (x v w : E) :
    ⟪hessianOperator f x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) x v w :=
  inner_iteratedGradientChain_one_apply f x v w

/-- The Riesz formula for the Hessian operator: it is the endomorphism that the inner product
associates with the second derivative of `f`, viewed as a bilinear form. -/
theorem hessianOperator_eq_continuousLinearMapOfBilin (f : E → ℝ) (x : E) :
    hessianOperator f x = continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x) :=
  ContinuousLinearMap.ext fun v =>
    unique_continuousLinearMapOfBilin _ (inner_hessianOperator_left f x v)

/-- In an orthonormal basis, the entry of the Hessian operator in row `i` and column `j`
is the second derivative with the input directions `b j` and `b i`. -/
theorem _root_.OrthonormalBasis.toMatrix_hessianOperator_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis (hessianOperator f x).toLinearMap i j =
      fderiv ℝ (fderiv ℝ f) x (b j) (b i) := by
  simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    ContinuousLinearMap.coe_coe, b.repr_apply_apply]
  rw [real_inner_comm, inner_hessianOperator_left]

/-- In an orthonormal basis, the determinant of the Hessian operator is the determinant of the
matrix whose entry in row `i` and column `j` is the second derivative with the input directions
`b j` and `b i`. -/
theorem _root_.OrthonormalBasis.det_hessianOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) :
    (hessianOperator f x).det = (Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) x (b j) (b i)).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  exact b.toMatrix_hessianOperator_apply f x i j

/-- In the standard basis of `ℝⁿ`, the entries `(D²u(y) eⱼ)ᵢ` of the Hessian operator of a function
`C²` at `y` are the second partial derivatives `∂ᵢ∂ⱼu(y)`. -/
theorem hessianOperator_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u y) (i j : ι) :
    hessianOperator u y (EuclideanSpace.single j 1) i =
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [← hu.isSymmSndFDerivAt (by simp), ← inner_hessianOperator_left]
  simp [EuclideanSpace.inner_single_right]

/-- Applying the Riesz map to the Hessian operator recovers the dual-valued second derivative. -/
@[simp]
theorem toDual_hessianOperator (f : E → ℝ) (x : E) :
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      hessianOperator f x = fderiv ℝ (fderiv ℝ f) x := by
  ext v w
  simp

/-- The operator norm of the Hessian operator is that of the second derivative, with no regularity
assumption. -/
theorem norm_hessianOperator (f : E → ℝ) (x : E) :
    ‖hessianOperator f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← toDual_hessianOperator]
  exact ((toDual ℝ E).toLinearIsometry.norm_toContinuousLinearMap_comp).symm

/-- The Hessian operator depends only on the germ of the function at the point. -/
theorem hessianOperator_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    hessianOperator f x = hessianOperator g x := by
  rw [hessianOperator_eq_continuousLinearMapOfBilin, hessianOperator_eq_continuousLinearMapOfBilin,
    hfg.fderiv.fderiv_eq]

/-- The Hessian operator of `-f` is the negative of the Hessian operator of `f`, with no regularity
assumption: both sides use Mathlib's totalized derivatives. -/
@[simp]
theorem hessianOperator_neg (f : E → ℝ) (x : E) :
    hessianOperator (-f) x = -hessianOperator f x := by
  have h : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [h, fderiv_neg]

/-- The Hessian operator of `c • f` is `c` times the Hessian operator of `f`, with no regularity
assumption: both sides use Mathlib's totalized derivatives. -/
@[simp]
theorem hessianOperator_const_smul (c : ℝ) (f : E → ℝ) (x : E) :
    hessianOperator (c • f) x = c • hessianOperator f x := by
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [fderiv_fderiv_const_smul, real_inner_smul_left]

/-- The Hessian operator is additive at a point near which both functions are differentiable and at
which both gradients are differentiable. -/
theorem hessianOperator_add (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf₂ : DifferentiableAt ℝ (∇ f) x) (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hg₂ : DifferentiableAt ℝ (∇ g) x) :
    hessianOperator (f + g) x = hessianOperator f x + hessianOperator g x := by
  have h : ∇ (f + g) =ᶠ[𝓝 x] ∇ f + ∇ g := by
    filter_upwards [hf, hg] with y hfy hgy using gradient_add hfy hgy
  simp only [← fderiv_gradient, h.fderiv_eq, fderiv_add hf₂ hg₂]

/-- The Hessian operator of a finite sum of functions that are differentiable near a point, with
gradients differentiable at that point, is the sum of their Hessian operators there. -/
theorem hessianOperator_sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hf₂ : ∀ i ∈ s, DifferentiableAt ℝ (∇ (f i)) x) :
    hessianOperator (∑ i ∈ s, f i) x = ∑ i ∈ s, hessianOperator (f i) x := by
  have h : ∇ (∑ i ∈ s, f i) =ᶠ[𝓝 x] ∑ i ∈ s, ∇ (f i) := by
    filter_upwards [(eventually_all_finset s).2 hf] with y hy
    rw [gradient_sum hy, Finset.sum_apply]
  simp only [← fderiv_gradient, h.fderiv_eq, fderiv_sum hf₂]

end TauCeti

namespace ContDiffAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x : E}

open TauCeti

/-- The Hessian operator field of a `C^{m+2}` function at `x` is `Cᵐ` at `x`. -/
theorem contDiffAt_hessianOperator {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hmn : m + 2 ≤ n) : ContDiffAt ℝ m (hessianOperator f) x := by
  rw [← funext (fderiv_gradient f)]
  exact (hf.gradient_right (m := m + 1) (by rwa [add_assoc, one_add_one_eq_two])).fderiv_right
    le_rfl

/-- **A bound on the distance to `x` gives one on the Hessian.** For `f` of class `C³` at `x`, the
Hessian operator is Lipschitz near `x`, so a bound `‖γ t - x‖ ≤ C * e t` along a curve converging
to `x` carries over, with a larger constant, to `Hess f (γ t) - Hess f (x)`. -/
theorem exists_norm_hessianOperator_sub_le_of_norm_sub_le {γ : ℝ → E} {l : Filter ℝ} {C : ℝ}
    {e : ℝ → ℝ} (hf : ContDiffAt ℝ 3 f x) (hconv : Tendsto γ l (𝓝 x))
    (h : ∀ᶠ t in l, ‖γ t - x‖ ≤ C * e t) :
    ∃ K > 0, ∀ᶠ t in l, ‖hessianOperator f (γ t) - hessianOperator f x‖ ≤ K * (C * e t) := by
  obtain ⟨K, U, hU, hK⟩ :=
    (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).exists_lipschitzOnWith
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [h, hconv.eventually hU] with t ht htU
  refine (hK.norm_sub_le_of_le htU (mem_of_mem_nhds hU) ht).trans ?_
  gcongr
  · exact (norm_nonneg _).trans ht
  · linarith

/-- For a `C³` function, differentiating the Hessian operator field in direction `v` gives the
Hessian operator of the directional derivative in direction `v`.

The use of third-derivative symmetry is adapted from the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/9cde7938fc09cd017519c7c8a498bee99c12f717/formalization/FunctionalInequalities/Analysis/BakryEmery/LinearizedEquation.lean). -/
theorem fderiv_hessianOperator_apply (hf : ContDiffAt ℝ 3 f x) (v : E) :
    fderiv ℝ (hessianOperator f) x v = hessianOperator (fun y ↦ fderiv ℝ f y v) x := by
  have hDf : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (hDf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hH := (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro w
  rw [inner_hessianOperator_left, fderiv_fderiv_fderiv_apply hf]
  calc
    _ = fderiv ℝ (fun y ↦ ⟪hessianOperator f y a, w⟫_ℝ) x v := by
      rw [fderiv_inner_apply ℝ (hH.clm_apply (differentiableAt_const a)) (differentiableAt_const w)]
      simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
        fderiv_clm_apply_const_apply hH]
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v a w := by
      simp only [inner_hessianOperator_left, fderiv_clm_apply_const_apply₂ hD2]
    -- Schwarz symmetry moves `v` from the first slot of the third derivative to the last.
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a v w :=
      congrArg (fun A : E →L[ℝ] ℝ ↦ A w) (hDf.isSymmSndFDerivAt (by norm_num) v a)
    _ = _ := fderiv_fderiv_fderiv_apply_comm hf (by norm_num) a v w

/-- Twice continuous differentiability makes the Hessian operator self-adjoint. This is the
operator form of symmetry of the second Fréchet derivative. -/
theorem isSelfAdjoint_hessianOperator (hf : ContDiffAt ℝ 2 f x) :
    IsSelfAdjoint (hessianOperator f x) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro v w
  calc
    ⟪(hessianOperator f x : E → E) v, w⟫_ℝ =
        fderiv ℝ (fderiv ℝ f) x v w := inner_hessianOperator_left f x v w
    _ = fderiv ℝ (fderiv ℝ f) x w v := hf.isSymmSndFDerivAt (by norm_num) v w
    _ = ⟪(hessianOperator f x : E → E) w, v⟫_ℝ :=
      (inner_hessianOperator_left f x w v).symm
    _ = ⟪v, (hessianOperator f x : E → E) w⟫_ℝ := real_inner_comm _ _

/-- For a function `C²` at `x`, the gradient of its directional derivative in direction `v` is the
Hessian operator applied to `v`. -/
theorem gradient_fderiv_apply (hf : ContDiffAt ℝ 2 f x) (v : E) :
    ∇ (fun y ↦ fderiv ℝ f y v) x = hessianOperator f x v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, inner_hessianOperator_left, fderiv_clm_apply_const_apply
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
  exact hf.isSymmSndFDerivAt (by simp) w v

/-- In an orthonormal basis, the matrix of the Hessian operator of a function `C²` at `x` is
symmetric, since the Hessian operator is self-adjoint. -/
theorem _root_.OrthonormalBasis.isSymm_toMatrix_hessianOperator {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (hf : ContDiffAt ℝ 2 f x) :
    (LinearMap.toMatrix b.toBasis b.toBasis (hessianOperator f x).toLinearMap).IsSymm :=
  Matrix.isHermitian_iff_isSymm.1
    ((LinearMap.isHermitian_toMatrix_iff b).2 hf.isSelfAdjoint_hessianOperator.isSymmetric)

/-- The gradient is differentiable at a twice continuously differentiable point, with derivative
the Hessian operator. -/
theorem hasFDerivAt_gradient (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (∇ f) (hessianOperator f x) x := by
  -- The derivative of the gradient is the Hessian operator by `fderiv_gradient`.
  rw [← fderiv_gradient]
  exact ((hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

/-- The negative-gradient vector field is differentiable at a twice continuously differentiable
point, with derivative minus the Hessian operator. -/
theorem hasFDerivAt_neg_gradient (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (-∇ f) (-hessianOperator f x) x :=
  (hasFDerivAt_gradient hf).neg

/-- **Chain rule for the gradient along a curve.** If `f` is `C²` at `γ s` and the curve `γ` has
velocity `v` at `s`, then `t ↦ ∇f(γ t)` has derivative `Hess f(γ s) v` at `s`. -/
theorem hasDerivAt_gradient_comp {γ : ℝ → E} {s : ℝ} {v : E} (hf : ContDiffAt ℝ 2 f (γ s))
    (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ ∇ f (γ t)) (hessianOperator f (γ s) v) s :=
  hf.hasFDerivAt_gradient.comp_hasDerivAt s hγ

end ContDiffAt

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ}

open TauCeti

/-- The Hessian operator field of a `C^{m+2}` function is `Cᵐ`. -/
theorem contDiff_hessianOperator {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 2 ≤ n) :
    ContDiff ℝ m (hessianOperator f) :=
  contDiff_iff_contDiffAt.2 fun x ↦ (hf.contDiffAt (x := x)).contDiffAt_hessianOperator hmn

end ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x : E}

/-- The nonlinear remainder of the negative-gradient field after removing its linear part at `x`:

`R_x(y) = -∇ f(y) + Hess_x(f)(y - x)`.

This convention does not subtract the constant value `-∇ f x`; at a critical point that value
vanishes, so `R_x` is exactly the first-order Taylor remainder. At a twice continuously
differentiable point its derivative at `x` is zero. The small local Lipschitz estimate for this
remainder is the nonlinear input to the Lyapunov--Perron construction of stable and unstable
manifolds. -/
def negativeGradientRemainder (f : E → ℝ) (x y : E) : E :=
  (-∇ f) y + hessianOperator f x (y - x)

/-- Evaluation of the negative-gradient remainder. -/
@[simp]
lemma negativeGradientRemainder_apply (f : E → ℝ) (x y : E) :
    negativeGradientRemainder f x y = (-∇ f) y + hessianOperator f x (y - x) :=
  (rfl)

/-- The negative-gradient field is its linearization plus its nonlinear remainder. -/
lemma neg_gradient_eq_neg_hessianOperator_add_negativeGradientRemainder (f : E → ℝ)
    (x y : E) :
    (-∇ f) y = -hessianOperator f x (y - x) + negativeGradientRemainder f x y := by
  rw [negativeGradientRemainder_apply]
  abel

/-- At a critical point, the nonlinear negative-gradient remainder vanishes at its base point. -/
lemma negativeGradientRemainder_self (hgrad : ∇ f x = 0) :
    negativeGradientRemainder f x x = 0 := by
  simp [negativeGradientRemainder_apply, hgrad]

end TauCeti

namespace ContDiffAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x : E}

open TauCeti

/-- The negative-gradient remainder `negativeGradientRemainder f x` is `C^m` at any point `y` where
`f` is `C^n`, provided `m + 1 ≤ n`. -/
theorem contDiffAt_negativeGradientRemainder {m n : WithTop ℕ∞} {y : E}
    (hf : ContDiffAt ℝ n f y) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (negativeGradientRemainder f x) y := by
  rw [funext (negativeGradientRemainder_apply f x)]
  exact (hf.gradient_right hmn).neg.add <|
    (hessianOperator f x).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)

/-- At a twice continuously differentiable point, the derivative of the nonlinear
negative-gradient remainder at its base point is zero. -/
theorem hasFDerivAt_negativeGradientRemainder (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (negativeGradientRemainder f x) (0 : E →L[ℝ] E) x := by
  have hlinear : HasFDerivAt (fun y ↦ hessianOperator f x (y - x)) (hessianOperator f x) x := by
    simpa only [map_sub] using
      (hessianOperator f x).hasFDerivAt.sub_const (hessianOperator f x x)
  have hfun : negativeGradientRemainder f x =
      fun y ↦ (-∇ f) y + hessianOperator f x (y - x) :=
    funext fun y ↦ negativeGradientRemainder_apply f x y
  rw [hfun]
  convert hf.hasFDerivAt_neg_gradient.add hlinear using 1
  simp

/-- At a twice continuously differentiable point, the nonlinear negative-gradient remainder is
strictly differentiable with zero derivative. This is the two-point estimate needed by the
contraction argument for the local stable-manifold theorem. -/
theorem hasStrictFDerivAt_negativeGradientRemainder (hf : ContDiffAt ℝ 2 f x) :
    HasStrictFDerivAt (negativeGradientRemainder f x) (0 : E →L[ℝ] E) x :=
  (hf.contDiffAt_negativeGradientRemainder (m := 1) (by norm_num)).hasStrictFDerivAt
    hf.hasFDerivAt_negativeGradientRemainder one_ne_zero

/-- On a sufficiently small closed ball about a twice continuously differentiable point, the
nonlinear negative-gradient remainder has any prescribed positive Lipschitz constant.

Unlike the one-point little-o estimate, this controls the difference of the remainder at two
nearby points. It is therefore the estimate that makes the Lyapunov--Perron operator a contraction
after its linear stable and unstable parts have been split. -/
theorem exists_lipschitzOnWith_negativeGradientRemainder (hf : ContDiffAt ℝ 2 f x)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r > 0, LipschitzOnWith ε (negativeGradientRemainder f x) (Metric.closedBall x r) := by
  obtain ⟨s, hs, hlip⟩ := hf.hasStrictFDerivAt_negativeGradientRemainder
    |>.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa using hε)
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  exact ⟨r, hr, hlip.mono hrs⟩

/-- At a critical point of a twice continuously differentiable function, the negative-gradient
field differs from its linearization by a term of order `o(‖y - x‖)`. This is the nonlinear
remainder controlled in the local stable-manifold argument. -/
theorem neg_gradient_sub_linearization_isLittleO (hf : ContDiffAt ℝ 2 f x) (hgrad : ∇ f x = 0) :
    (fun y ↦ (-∇ f) y + hessianOperator f x (y - x)) =o[𝓝 x]
      (fun y ↦ y - x) := by
  have hrem := hf.hasFDerivAt_negativeGradientRemainder.isLittleO
  rw [negativeGradientRemainder_self hgrad] at hrem
  simpa only [negativeGradientRemainder_apply, sub_zero, _root_.zero_apply] using hrem

/-- Near a critical point of a twice continuously differentiable function the gradient is bounded
above by a multiple of the distance to that point: it vanishes at the point and is differentiable
there. -/
theorem exists_norm_gradient_le_mul_norm_sub (hf : ContDiffAt ℝ 2 f x) (hgrad : ∇ f x = 0) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ‖∇ f y‖ ≤ C * ‖y - x‖ := by
  have hf' : fderiv ℝ f x = 0 := by
    rw [← norm_eq_zero, ← norm_gradient_eq_norm_fderiv, hgrad, norm_zero]
  simpa only [norm_gradient_eq_norm_fderiv] using hf.exists_norm_fderiv_le_mul_norm_sub hf'

end ContDiffAt

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x : E}

/-- The Hessian operator is invertible exactly when the dual-valued second derivative is. Thus
the Hilbert-space operator formulation is equivalent to the Banach-space formulation used in
`TauCeti.IsNondegenerateCriticalPoint`. -/
theorem isInvertible_hessianOperator_iff :
    (hessianOperator f x).IsInvertible ↔ (fderiv ℝ (fderiv ℝ f) x).IsInvertible := by
  rw [← ContinuousLinearMap.isInvertible_equiv_comp
    (e := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv)]
  rw [toDual_hessianOperator]

/-- The Hessian operator at a nondegenerate critical point is invertible. -/
theorem IsNondegenerateCriticalPoint.isInvertible_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) : (hessianOperator f x).IsInvertible :=
  isInvertible_hessianOperator_iff.2 h.isInvertible

/-- At a nondegenerate critical point the Hessian operator is bounded below: `α ‖v‖ ≤ ‖Hess f(x) v‖`
for some `α > 0` and every `v`. -/
theorem IsNondegenerateCriticalPoint.exists_pos_mul_norm_le_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) : ∃ α > 0, ∀ v, α * ‖v‖ ≤ ‖hessianOperator f x v‖ := by
  obtain ⟨e, he⟩ := h.isInvertible_hessianOperator
  obtain ⟨c, hc, hce⟩ := antilipschitzWith_iff_exists_mul_le_norm.1 ⟨_, e.antilipschitzWith⟩
  exact ⟨c, hc, fun v ↦ he ▸ hce v⟩

/-- The gradient vanishes at a nondegenerate critical point. This translates the dual-valued
criticality condition in `TauCeti.IsNondegenerateCriticalPoint` through the Riesz equivalence. -/
theorem IsNondegenerateCriticalPoint.gradient_eq_zero
    (h : IsNondegenerateCriticalPoint f x) : ∇ f x = 0 := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp [h.fderiv_eq_zero]

/-- The derivative of the negative-gradient field at a nondegenerate critical point is
invertible. -/
theorem IsNondegenerateCriticalPoint.isInvertible_neg_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) : (-hessianOperator f x).IsInvertible :=
  ContinuousLinearMap.isInvertible_neg_iff.2 h.isInvertible_hessianOperator

/-- The nonlinear-remainder estimate at a nondegenerate critical point. -/
theorem IsNondegenerateCriticalPoint.neg_gradient_sub_linearization_isLittleO
    (h : IsNondegenerateCriticalPoint f x) :
    (fun y ↦ (-∇ f) y + hessianOperator f x (y - x)) =o[𝓝 x]
      (fun y ↦ y - x) :=
  h.contDiffAt.neg_gradient_sub_linearization_isLittleO h.gradient_eq_zero

/-- Near a nondegenerate critical point the gradient is bounded below by a multiple of the
distance to that point. This is
`TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_fderiv` read through the Riesz
isometry. -/
theorem IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_gradient
    (h : IsNondegenerateCriticalPoint f x) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, c * ‖y - x‖ ≤ ‖∇ f y‖ := by
  simpa only [norm_gradient_eq_norm_fderiv] using h.exists_mul_norm_sub_le_norm_fderiv

/-- **The Morse form of Łojasiewicz's gradient inequality.** Near a nondegenerate critical point
the absolute energy difference is bounded by a multiple of the squared norm of the gradient;
equivalently the Łojasiewicz inequality holds there with exponent `1 / 2`.
Smoothness alone does not guarantee such an inequality, and a gradient trajectory can spiral
forever without converging. -/
theorem IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_gradient_sq
    (h : IsNondegenerateCriticalPoint f x) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 x, lam * |f y - f x| ≤ ‖∇ f y‖ ^ 2 := by
  simpa only [norm_gradient_eq_norm_fderiv] using h.exists_mul_abs_sub_le_norm_fderiv_sq

/-- Łojasiewicz's gradient inequality at `p` for `f` is the same inequality for `-f`, with the same
constant. This is what reversing time along a negative gradient trajectory needs. -/
theorem exists_mul_abs_sub_le_norm_gradient_sq_neg {p : E}
    (h : ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖∇ f y‖ ^ 2) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |(-f) y - (-f) p| ≤ ‖∇ (-f) y‖ ^ 2 := by
  obtain ⟨lam, hlam, h⟩ := h
  exact ⟨lam, hlam, h.mono fun y hy ↦ by simpa [neg_add_eq_sub, abs_sub_comm] using hy⟩

/-- On a real Hilbert space, nondegeneracy can be read entirely from the gradient and its Hessian
operator. -/
theorem isNondegenerateCriticalPoint_iff_gradient :
    IsNondegenerateCriticalPoint f x ↔
      ContDiffAt ℝ 2 f x ∧ ∇ f x = 0 ∧ (hessianOperator f x).IsInvertible := by
  constructor
  · intro h
    exact ⟨h.contDiffAt, h.gradient_eq_zero, h.isInvertible_hessianOperator⟩
  · rintro ⟨hf, hgrad, hinv⟩
    refine ⟨hf, ?_, isInvertible_hessianOperator_iff.1 hinv⟩
    rw [← toDual_gradient]
    simp [hgrad]

/-- A nondegenerate critical point is precisely an equilibrium of the negative-gradient field
whose derivative is invertible, under the stated `C²` regularity. This is the hyperbolicity input
to the stable-manifold theorem in the self-adjoint gradient setting. -/
theorem isNondegenerateCriticalPoint_iff_neg_gradient_linearization :
    IsNondegenerateCriticalPoint f x ↔
      ContDiffAt ℝ 2 f x ∧ (-∇ f) x = 0 ∧
        (fderiv ℝ (-∇ f) x).IsInvertible := by
  constructor
  · intro h
    refine ⟨h.contDiffAt, by simp [h.gradient_eq_zero], ?_⟩
    rw [fderiv_neg, fderiv_gradient]
    exact h.isInvertible_neg_hessianOperator
  · rintro ⟨hf, hzero, hinv⟩
    rw [fderiv_neg, fderiv_gradient,
      ContinuousLinearMap.isInvertible_neg_iff] at hinv
    rw [isNondegenerateCriticalPoint_iff_gradient]
    refine ⟨hf, ?_, hinv⟩
    simpa only [Pi.neg_apply, neg_eq_zero] using hzero

end TauCeti

/-! ### Quadratic functions -/

namespace LinearMap.IsSymmetric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {S : E →L[ℝ] E}

/-- The Hessian operator of the quadratic function `y ↦ ⟪S y, y⟫ / 2` of a symmetric operator `S` is
`S`, at every point. -/
theorem hessianOperator_inner_apply_self_div_two (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    hessianOperator (fun y : E ↦ ⟪S y, y⟫_ℝ / 2) x = S := by
  rw [← fderiv_gradient, funext hS.gradient_inner_apply_self_div_two, S.fderiv]

/-- The origin is a nondegenerate critical point of the quadratic function `y ↦ ⟪S y, y⟫ / 2` of an
invertible symmetric operator `S`. In finite dimensions, it is enough that `S` is injective, by
`ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`. -/
theorem isNondegenerateCriticalPoint_inner_apply_self_div_two (hS : (S : E →ₗ[ℝ] E).IsSymmetric)
    (hinv : S.IsInvertible) :
    IsNondegenerateCriticalPoint (fun y : E ↦ ⟪S y, y⟫_ℝ / 2) 0 := by
  refine isNondegenerateCriticalPoint_iff_gradient.2
    ⟨((S.contDiff.inner ℝ contDiff_id).div_const 2).contDiffAt, ?_, ?_⟩
  · rw [hS.gradient_inner_apply_self_div_two, map_zero]
  · rwa [hS.hessianOperator_inner_apply_self_div_two]

end LinearMap.IsSymmetric
