/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.PositiveDefinite.Kernel.Differentiable
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Stein kernels

Let `k` be a real kernel on a finite-dimensional inner product space `E`, and let `b : E → E` be a
vector field, in applications the score `∇p / p` of a probability density `p`. The *Stein kernel* is

`k_b(x, y) = ⟪b x, b y⟫ k(x, y) + ⟪b x, ∇_y k⟫ + ⟪b y, ∇_x k⟫ + ∑ᵢ ∂_{xᵢ} ∂_{yᵢ} k`

(`TauCeti.steinKernel`). The last term, the mixed divergence of `k`
(`TauCeti.kernelMixedDivergence`), is defined without a basis, as the divergence in `x` of the
gradient of `k` in `y`; `TauCeti.kernelMixedDivergence_eq_sum` is the sum over an orthonormal basis.

If `k` is positive semidefinite and `C²`, with feature map `Φ`, then `k_b` is the kernel of the
features `ξᵢ x = ⟪b x, eᵢ⟫ • Φ x + ∂ᵢ Φ x` (`Matrix.PosSemidef.steinKernel_eq_sum_inner`). So it is
positive semidefinite (`Matrix.PosSemidef.steinKernel`), and on the diagonal it is at most
`2 (‖b x‖² k(x, x) + m(x))`, where `m(x)` is the mixed divergence at `(x, x)`
(`Matrix.PosSemidef.steinKernel_self_le`).

## References

* Q. Liu, J. Lee and M. Jordan, *A kernelized Stein discrepancy for goodness-of-fit tests*,
  ICML 2016.
* K. Chwialkowski, H. Strathmann and A. Gretton, *A kernel test of goodness of fit*, ICML 2016.
-/

public section

noncomputable section

open Function Module
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : E → E → ℝ} {b : E → E}

/-- The mixed divergence `∑ᵢ ∂_{xᵢ} ∂_{yᵢ} k` of a kernel at `(x, y)`: the divergence at `x` of the
vector field `x' ↦ ∇ (k x') y`. -/
def kernelMixedDivergence (k : E → E → ℝ) (x y : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ (fun x' ↦ ∇ (k x') y) x : E →ₗ[ℝ] E)

/-- The defining formula of `kernelMixedDivergence`. -/
theorem kernelMixedDivergence_def (k : E → E → ℝ) (x y : E) : kernelMixedDivergence k x y =
    LinearMap.trace ℝ E (fderiv ℝ (fun x' ↦ ∇ (k x') y) x : E →ₗ[ℝ] E) := (rfl)

/-- The Stein kernel of a kernel `k` and a vector field `b`. -/
def steinKernel (k : E → E → ℝ) (b : E → E) (x y : E) : ℝ :=
  ⟪b x, b y⟫ * k x y + fderiv ℝ (k x) y (b x) + fderiv ℝ (fun x' ↦ k x' y) x (b y) +
    kernelMixedDivergence k x y

/-- The defining formula of `steinKernel`. -/
theorem steinKernel_def (k : E → E → ℝ) (b : E → E) (x y : E) :
    steinKernel k b x y = ⟪b x, b y⟫ * k x y + fderiv ℝ (k x) y (b x) +
      fderiv ℝ (fun x' ↦ k x' y) x (b y) + kernelMixedDivergence k x y := (rfl)

/-- The mixed divergence as a sum over an orthonormal basis, at a point `x` where the gradient
`x' ↦ ∇ (k x') y` is differentiable. -/
theorem kernelMixedDivergence_eq_sum {x y : E} (hk : DifferentiableAt ℝ (fun x' ↦ ∇ (k x') y) x)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    kernelMixedDivergence k x y =
      ∑ i, fderiv ℝ (fun x' ↦ fderiv ℝ (k x') y (e i)) x (e i) := by
  rw [kernelMixedDivergence_def, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (fun x' ↦ fderiv ℝ (k x') y (e i)) = fun x' ↦ ⟪∇ (k x') y, e i⟫ :=
    funext fun x' ↦ inner_gradient_left.symm
  rw [h, (hk.hasFDerivAt.inner ℝ (hasFDerivAt_const (e i) x)).fderiv]
  simp [real_inner_comm]

/-- The mixed divergence of a constant kernel is `0`. -/
@[simp]
theorem kernelMixedDivergence_const (c : ℝ) (x y : E) :
    kernelMixedDivergence (fun _ _ ↦ c) x y = 0 := by
  simp [kernelMixedDivergence_def]

/-- The Stein kernel of the constant kernel `c` is `c ⟪b x, b y⟫`. -/
@[simp]
theorem steinKernel_const (c : ℝ) (b : E → E) (x y : E) :
    steinKernel (fun _ _ ↦ c) b x y = ⟪b x, b y⟫ * c := by
  simp [steinKernel_def]

/-- For `b = 0` the Stein kernel is the mixed divergence. -/
@[simp]
theorem steinKernel_zero_right (k : E → E → ℝ) (x y : E) :
    steinKernel k 0 x y = kernelMixedDivergence k x y := by
  simp [steinKernel_def]

/-- The mixed divergence of a `C²` kernel is continuous. -/
theorem continuous_kernelMixedDivergence (hkc : ContDiff ℝ 2 (uncurry k)) :
    Continuous (uncurry (kernelMixedDivergence k)) := by
  have hG : ContDiff ℝ 1 fun p : E × E ↦ ∇ (k p.1) p.2 := hkc.gradient_slice_right le_rfl
  have := hG.continuous_fderiv one_ne_zero
  have h (x y : E) : fderiv ℝ (fun x' ↦ ∇ (k x') y) x =
      (fderiv ℝ (fun p : E × E ↦ ∇ (k p.1) p.2) (x, y)).comp (ContinuousLinearMap.inl ℝ E E) :=
    fderiv_slice_left (hG.differentiable one_ne_zero _)
  simp only [uncurry_def, kernelMixedDivergence_def, h]
  exact continuous_trace.comp (this.clm_comp continuous_const)

/-- The Stein kernel of a `C²` kernel and a continuous vector field is continuous. -/
theorem continuous_steinKernel (hkc : ContDiff ℝ 2 (uncurry k)) (hb : Continuous b) :
    Continuous (uncurry (steinKernel k b)) := by
  have h₁ := continuous_fderiv_slice_right (𝕜 := ℝ) (f := k) (hkc.of_le one_le_two)
  have h₂ := (continuous_fderiv_slice_right (𝕜 := ℝ) (f := fun y x ↦ k x y)
    ((hkc.comp (contDiff_snd.prodMk contDiff_fst)).of_le one_le_two)).comp continuous_swap
  have hk := hkc.continuous
  have hm := continuous_kernelMixedDivergence hkc
  simp only [uncurry_def, comp_def, Prod.fst_swap, Prod.snd_swap] at hk hm h₂ ⊢
  simp only [steinKernel_def]
  fun_prop

end TauCeti

namespace Matrix.PosSemidef

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : E → E → ℝ}

/-- **The Stein kernel as a sum of Gram kernels.** For a positive semidefinite `C²` kernel with the
feature map `Φ` and an orthonormal basis `e`, the Stein kernel is the sum over `i` of the kernels
with the features `⟪b x, e i⟫ • Φ x + ∂ᵢ Φ x`. -/
theorem steinKernel_eq_sum_inner (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (b : E → E) (x y : E) :
    TauCeti.steinKernel k b x y = ∑ i,
      ⟪⟪b x, e i⟫ • hk.kolmogorovFeature x + lineDeriv ℝ hk.kolmogorovFeature x (e i),
        ⟪b y, e i⟫ • hk.kolmogorovFeature y + lineDeriv ℝ hk.kolmogorovFeature y (e i)⟫ := by
  have hsymm (x y : E) : k x y = k y x := by simpa using hk.isHermitian.apply y x
  have hexp (L : E →L[ℝ] ℝ) (z : E) : L z = ∑ i, ⟪z, e i⟫ * L (e i) := by
    conv_lhs => rw [← e.sum_repr z]
    simp [e.repr_apply_apply, real_inner_comm]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Matrix.PosSemidef.inner_kolmogorovFeature, hk.inner_kolmogorovFeature_lineDeriv hkc,
    hk.inner_lineDeriv_kolmogorovFeature_lineDeriv hkc, Finset.sum_add_distrib]
  have h₁ (i : ι) : ⟪lineDeriv ℝ hk.kolmogorovFeature x (e i), hk.kolmogorovFeature y⟫ =
      fderiv ℝ (fun x' ↦ k x' y) x (e i) := by
    rw [real_inner_comm, hk.inner_kolmogorovFeature_lineDeriv hkc]
    simp only [hsymm _ y]
  simp only [h₁]
  rw [steinKernel_def, kernelMixedDivergence_eq_sum
      ((hkc.gradient_slice_right_left (m := 1) le_rfl y).differentiable one_ne_zero x) e,
    hexp _ (b x), hexp _ (b y), ← e.sum_inner_mul_inner (b x) (b y), Finset.sum_mul]
  have h₂ (i : ι) : ⟪b x, e i⟫ * ⟪e i, b y⟫ * k x y = ⟪b y, e i⟫ * (⟪b x, e i⟫ * k x y) := by
    rw [real_inner_comm (b y)]
    ring
  simp only [h₂]
  ring

/-- **The Stein kernel is positive semidefinite**, for a positive semidefinite `C²` kernel and any
vector field. -/
protected theorem steinKernel (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    (b : E → E) : Matrix.PosSemidef (TauCeti.steinKernel k b) := by
  set e := stdOrthonormalBasis ℝ E
  have h : TauCeti.steinKernel k b = ∑ i, Matrix.gram ℝ fun x ↦
      ⟪b x, e i⟫ • hk.kolmogorovFeature x + lineDeriv ℝ hk.kolmogorovFeature x (e i) := by
    ext x y
    simp [hk.steinKernel_eq_sum_inner hkc e, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_gram ℝ _

/-- The mixed divergence on the diagonal is the sum of the squared norms of the derivatives of the
feature map in the directions of an orthonormal basis. -/
theorem kernelMixedDivergence_self (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (x : E) :
    kernelMixedDivergence k x x = ∑ i, ‖lineDeriv ℝ hk.kolmogorovFeature x (e i)‖ ^ 2 := by
  simp only [kernelMixedDivergence_eq_sum
    ((hkc.gradient_slice_right_left (m := 1) le_rfl x).differentiable one_ne_zero x) e,
    ← hk.inner_lineDeriv_kolmogorovFeature_lineDeriv hkc, real_inner_self_eq_norm_sq]

/-- The mixed divergence of a positive semidefinite `C²` kernel is nonnegative on the diagonal. -/
theorem kernelMixedDivergence_self_nonneg (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (x : E) : 0 ≤ kernelMixedDivergence k x x := by
  rw [hk.kernelMixedDivergence_self hkc (stdOrthonormalBasis ℝ E)]
  positivity

/-- For a positive semidefinite `C²` kernel `k` the squared norm of the gradient of `k x` at `y` is
at most `k x x` times the mixed divergence of `k` at `(y, y)`. -/
theorem norm_gradient_sq_le (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k)) (x y : E) :
    ‖∇ (k x) y‖ ^ 2 ≤ k x x * kernelMixedDivergence k y y := by
  set e := stdOrthonormalBasis ℝ E
  rw [hk.kernelMixedDivergence_self hkc e, ← e.sum_sq_norm_inner_left, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hkx : ‖hk.kolmogorovFeature x‖ ^ 2 = k x x := by simp
  rw [inner_gradient_left, ← hk.inner_kolmogorovFeature_lineDeriv hkc, ← hkx, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- On the diagonal the Stein kernel of a positive semidefinite `C²` kernel `k` is at most
`2 * (‖b x‖ ^ 2 * k x x + kernelMixedDivergence k x x)`. -/
theorem steinKernel_self_le (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    (b : E → E) (x : E) :
    TauCeti.steinKernel k b x x ≤ 2 * (‖b x‖ ^ 2 * k x x + kernelMixedDivergence k x x) := by
  set e := stdOrthonormalBasis ℝ E
  have hkx : ‖hk.kolmogorovFeature x‖ ^ 2 = k x x := by simp
  rw [hk.steinKernel_eq_sum_inner hkc e, hk.kernelMixedDivergence_self hkc e,
    ← e.sum_sq_norm_inner_left (b x), Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, ← hkx, ← mul_pow, ← norm_smul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le ..)

end Matrix.PosSemidef
