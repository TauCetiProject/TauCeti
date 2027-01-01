/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
import TauCeti.Algebra.DirectSum.Lowering

/-!
# Derivatives along linear forms and the grading of the symmetric algebra

The derivative of `Sym M` along a linear form on `M` is a homogeneous map of degree `-1`
(`SymmetricAlgebra.pderiv_mem_homogeneousSubmodule`). This file records the resulting formula for
the homogeneous components of a derivative, `(∂_φ p)_d = ∂_φ (p_{d+1})`.

## Main results

* `SymmetricAlgebra.coe_decompose_pderiv`: the homogeneous components of a derivative.
-/

public section

open TauCeti.SymmetricAlgebra

namespace SymmetricAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The component of degree `d` of the derivative of `p` along a linear form is the derivative of
the component of degree `d + 1` of `p`. -/
theorem coe_decompose_pderiv (φ : Module.Dual R M) (p : SymmetricAlgebra R M) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule R M) (pderiv φ p) d : SymmetricAlgebra R M) =
      pderiv φ (DirectSum.decompose (homogeneousSubmodule R M) p (d + 1)) := by
  refine DirectSum.decompose_map_of_comap (homogeneousSubmodule R M) (homogeneousSubmodule R M)
    (pderiv φ) (· + 1) (fun n q hq ↦ by simpa using pderiv_mem_homogeneousSubmodule φ hq)
    (fun n hn q hq ↦ ?_) d p
  -- The only degree which is not of the form `n + 1` is zero, and the scalars have derivative zero.
  obtain rfl : n = 0 := by
    by_contra h
    exact hn ⟨n - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h)⟩
  have h := algebraMap_homogeneousSubmoduleZeroEquiv_apply R M ⟨q, hq⟩
  rw [Submodule.coe_mk] at h
  rw [← h, Derivation.map_algebraMap]

end SymmetricAlgebra
