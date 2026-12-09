/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior forms with values in a module

For modules `M` and `N` over a commutative ring `R`, the tensor product `N ⊗ ⋀M` holds the exterior
forms with values in `N`, written with the coefficient on the left, `n ⊗ ξ`. The forms of degree
one are the image of `N ⊗ M` under `ι`, and forms act on them by right multiplication on the
second factor.

## Main results

* `TauCeti.ExteriorAlgebra.involute_lTensor_ι_lTensor`: the grade involution is `-1` on forms of
  degree one.
* `TauCeti.ExteriorAlgebra.mulRight_lTensor_ι_lTensor_mem_range`: a form of degree one times a form
  of degree `n` has degree `n + 1`, and keeps its coefficients in a submodule containing those of
  the first factor.
-/

public section

open TensorProduct CliffordAlgebra

namespace TauCeti.ExteriorAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The grade involution is `-1` on `N`-valued forms of degree one. -/
theorem involute_lTensor_ι_lTensor (z : N ⊗[R] M) :
    (involute (Q := (0 : QuadraticForm R M))).toLinearMap.lTensor N
        ((ExteriorAlgebra.ι R).lTensor N z) = -(ExteriorAlgebra.ι R).lTensor N z := by
  induction z using TensorProduct.inductionOn with
  | tmul n m => simp [tmul_neg]
  | add y z hy hz => simp only [map_add, hy, hz, neg_add]

/-- Multiplying an `N`-valued form of degree one on the right by a form of degree `n` gives a form
of degree `n + 1`. Its coefficients lie in the image of `p` when those of the first factor do. -/
theorem mulRight_lTensor_ι_lTensor_mem_range {P : Type*} [AddCommGroup P] [Module R P]
    (p : P →ₗ[R] N) {y : N ⊗[R] M} (hy : y ∈ LinearMap.range (p.rTensor M)) {n : ℕ}
    {ξ : ExteriorAlgebra R M} (hξ : ξ ∈ ⋀[R]^n M) :
    (LinearMap.mulRight R ξ).lTensor N ((ExteriorAlgebra.ι R).lTensor N y) ∈
      LinearMap.range (TensorProduct.map p (⋀[R]^(n + 1) M).subtype) := by
  obtain ⟨z, rfl⟩ := hy
  induction z using TensorProduct.inductionOn with
  | tmul q m => exact ⟨q ⊗ₜ ⟨_, ι_mul_mem_exteriorPower m hξ⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

end TauCeti.ExteriorAlgebra
