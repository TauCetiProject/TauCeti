/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# Scalar reproducing kernels

The scalar reproducing kernel `RKHS.kernel H x y 1` of a real or complex RKHS is conjugate
symmetric (`RKHS.kernel_one_eq_conj`), and its diagonal value at `x` is the squared norm of the
kernel vector `RKHS.kerFun H x 1` (`RKHS.kernel_self_one_eq_norm_sq`).

Its expansion over an orthonormal or Hilbert basis is Mathlib's `RKHS.sum_outerKernel` and
`RKHS.hasSum_outerKernel_apply`, evaluated at `1`.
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
