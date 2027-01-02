/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Complex.Orientation.Basic

/-!
# Real linear maps on a complex vector space with a basis

A real linear map on a complex vector space is determined by its values on the vectors `b j` and
`i b j` of a complex basis `b` (`Module.Basis.ext_real`). These vectors are the real basis
`Module.Basis.complexToReal`.
-/

public section

namespace Module.Basis

variable {ι E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommMonoid F] [Module ℝ F]

/-- Two real linear maps on a complex vector space are equal if they agree on the vectors `b j` and
`i b j` of a complex basis `b`. -/
theorem ext_real (b : Basis ι ℂ E) {f g : E →ₗ[ℝ] F} (h : ∀ j, f (b j) = g (b j))
    (hI : ∀ j, f (Complex.I • b j) = g (Complex.I • b j)) : f = g :=
  b.complexToReal.ext fun ⟨j, k⟩ ↦ by
    fin_cases k
    · simpa using h j
    · simpa using hI j

end Module.Basis
