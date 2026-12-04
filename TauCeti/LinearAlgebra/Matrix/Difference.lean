/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Determinants of difference matrices

`Matrix.det_gaugeTransform` describes the induced scalar gauge change on determinants.
-/

public section

namespace Matrix

/-- Under the gauge change `A ↦ σ.mapMatrix G * A * G⁻¹`, the determinant becomes
`σ (det G) * det A / det G`. A coefficient endomorphism `σ` suffices, and the identity
also holds for singular `G` with totalized matrix inversion and division.
For the gauge action on q-difference systems, see
[Sauloy, §1.1.2](https://www.numdam.org/item/10.1016/j.ansens.2002.10.001/). -/
theorem det_gaugeTransform {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A G : Matrix n n K) (σ : K →+* K) :
    (σ.mapMatrix G * A * G⁻¹).det = σ G.det * A.det / G.det := by
  simp only [det_mul, ← σ.map_det, det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]

end Matrix
