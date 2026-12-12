/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scalar reproducing kernels

The scalar reproducing kernel `RKHS.kernel H x y 1` of a real or complex RKHS is conjugate
symmetric (`RKHS.kernel_one_eq_conj`), its diagonal value at `x` is the squared norm of the kernel
vector `RKHS.kerFun H x 1` (`RKHS.kernel_self_one_eq_norm_sq`), and it is the sum of the products of
evaluations of any finite orthonormal basis, conjugating the second factor
(`OrthonormalBasis.sum_apply_mul_conj_apply`), and more generally of any Hilbert basis, as an
unconditionally convergent sum (`HilbertBasis.hasSum_apply_mul_conj_apply`).

For a real RKHS on a measure space whose kernel vectors `x ↦ RKHS.kerFun H x 1` are Bochner
integrable, every function of the space is integrable (`RKHS.integrable_apply`), its integral is
its inner product with the integral of the kernel vectors (`RKHS.inner_integral_kerFun`), and that
integral is the function `y ↦ ∫ K(y, x) dx` (`RKHS.integral_kerFun_apply`).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace RKHS

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- **Conjugate symmetry of a scalar reproducing kernel**: `K(x, y) = conj K(y, x)`. -/
theorem kernel_one_eq_conj (x y : X) : kernel H x y 1 = conj (kernel H y x 1) := by
  simpa only [kerFun_inner, kerFun_apply, RCLike.inner_apply, map_one, one_mul, mul_one] using
    (inner_conj_symm (𝕜 := 𝕜) (kerFun H x 1) (kerFun H y 1)).symm

/-- The diagonal value of a scalar reproducing kernel at `x` is the squared norm of the kernel
vector at `x`. -/
theorem kernel_self_one_eq_norm_sq (x : X) : kernel H x x 1 = (‖kerFun H x 1‖ : 𝕜) ^ 2 := by
  simpa only [kerFun_inner, kerFun_apply, RCLike.inner_apply, map_one, one_mul, mul_one] using
    inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (kerFun H x 1)

end RKHS

namespace OrthonormalBasis

/-- A scalar reproducing kernel is the sum of products of orthonormal basis evaluations,
conjugating the second factor. -/
theorem sum_apply_mul_conj_apply {𝕜 H X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 H) (x y : X) :
    ∑ i, b i x * conj (b i y) = RKHS.kernel H x y 1 := by
  have h := b.sum_inner_mul_inner (RKHS.kerFun H x 1) (RKHS.kerFun H y 1)
  rw [RKHS.kerFun_inner x 1 (RKHS.kerFun H y 1)] at h
  simpa only [RKHS.kerFun_inner, RKHS.inner_kerFun, RKHS.kerFun_apply, RCLike.inner_apply,
    map_one, mul_one, one_mul] using h

end OrthonormalBasis

namespace HilbertBasis

/-- A scalar reproducing kernel is the sum of the products of the evaluations of any Hilbert basis,
conjugating the second factor. This is the infinite-dimensional form of
`OrthonormalBasis.sum_apply_mul_conj_apply`. -/
theorem hasSum_apply_mul_conj_apply {𝕜 H X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] (b : HilbertBasis ι 𝕜 H) (x y : X) :
    HasSum (fun i ↦ b i x * conj (b i y)) (RKHS.kernel H x y 1) := by
  have h := (b.hasSum_repr (RKHS.kerFun H y 1)).mapL (RKHS.eval H x)
  simp only [map_smul, RKHS.eval_apply, HilbertBasis.repr_apply_apply, RKHS.kerFun_apply,
    smul_eq_mul] at h
  convert h using 2 with i
  rw [RKHS.inner_kerFun, RCLike.inner_apply, one_mul, mul_comm]

end HilbertBasis

namespace RKHS

section Integral

open MeasureTheory

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {μ : Measure X}

/-- If the kernel vectors of a real RKHS are Bochner integrable, so is every function of the
space. -/
theorem integrable_apply (hint : Integrable (fun x ↦ kerFun H x 1) μ) (f : H) :
    Integrable (fun x ↦ f x) μ :=
  (hint.const_inner f).congr (.of_forall fun x ↦ by simp)

/-- **The integral as an inner product.** If the kernel vectors of a real RKHS are Bochner
integrable, the integral of every function `f` of the space is its inner product with the integral
of the kernel vectors. -/
theorem inner_integral_kerFun (hint : Integrable (fun x ↦ kerFun H x 1) μ) (f : H) :
    ⟪∫ x, kerFun H x 1 ∂μ, f⟫_ℝ = ∫ x, f x ∂μ := by
  rw [real_inner_comm, ← integral_inner hint f]
  simp

/-- If the kernel vectors of a real RKHS are Bochner integrable, their integral is the function
`y ↦ ∫ K(y, x) dx` of the space. -/
theorem integral_kerFun_apply (hint : Integrable (fun x ↦ kerFun H x 1) μ) (y : X) :
    (∫ x, kerFun H x 1 ∂μ) y = ∫ x, kernel H y x 1 ∂μ := by
  rw [← eval_apply, ← (eval H y).integral_comp_comm hint]
  simp only [eval_apply, kerFun_apply]

end Integral

end RKHS
