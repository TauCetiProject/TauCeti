/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The Laplacian of a dilated Schwartz function

For a Schwartz function `f` on a finite-dimensional real inner product space and `c ≠ 0`, the
Laplacian of the dilate `f (c • ·)` (`SchwartzMap.dilate`) is `c ^ 2` times the dilate of the
Laplacian: `Δ (f (c • ·)) = c ^ 2 (Δ f) (c • ·)` (`SchwartzMap.laplacian_dilate`). This is the
Schwartz-space form of `TauCeti.laplacian_comp_smul_right`, and it is how dilations act on the
weak forms of second-order equations.
-/

public section

open scoped Laplacian SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Laplacian of a dilate.** For `c ≠ 0`, `Δ (f (c • ·)) = c ^ 2 • (Δ f) (c • ·)`. -/
theorem laplacian_dilate (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    Δ (f.dilate hc) = c ^ 2 • (Δ f).dilate hc := by
  ext x
  rw [smul_apply, dilate_apply, laplacian_apply, laplacian_apply, coe_dilate,
    TauCeti.laplacian_comp_smul_right]

end SchwartzMap
