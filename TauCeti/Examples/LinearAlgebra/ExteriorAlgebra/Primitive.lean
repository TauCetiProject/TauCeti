/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Primitive
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Product of the two coordinate maps

The ordered generators of the exterior algebra on a pair give the tensor of the
common value of the coordinate maps with itself. This tensor is nonzero for a
nonzero value in a projective module over a commutative ring without zero divisors.
-/

public section

open TensorProduct

namespace TauCeti.PrimitiveProductExamples

open ExteriorAlgebra

universe u v

/-- The two coordinate maps with common value `v` evaluate on the ordered wedge to
`v ⊗ₜ[R] v`. -/
theorem primitiveProduct_toSpanSingleton_fst_snd {R : Type u} [CommRing R]
    {V : Type v} [AddCommGroup V] [Module R V] (v : V) :
    primitiveProduct ((LinearMap.toSpanSingleton R V v).comp (LinearMap.fst R R R))
      ((LinearMap.toSpanSingleton R V v).comp (LinearMap.snd R R R))
      (ι R (1, 0) * ι R (0, 1)) = v ⊗ₜ[R] v := by
  simp only [primitiveProduct_ι_mul_ι, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.toSpanSingleton_apply_one, map_zero, zero_tmul, sub_zero]

/-- The ordered wedge has nonzero product for a nonzero common value in a projective
module over a commutative ring without zero divisors. -/
theorem primitiveProduct_toSpanSingleton_fst_snd_ne_zero {K : Type u} [CommRing K]
    [NoZeroDivisors K] {V : Type v} [AddCommGroup V] [Module K V] [Module.Projective K V]
    {v : V} (hv : v ≠ 0) :
    primitiveProduct ((LinearMap.toSpanSingleton K V v).comp (LinearMap.fst K K K))
      ((LinearMap.toSpanSingleton K V v).comp (LinearMap.snd K K K))
      (ι K (1, 0) * ι K (0, 1)) ≠ 0 := by
  rw [primitiveProduct_toSpanSingleton_fst_snd]
  exact TauCeti.tmul_ne_zero hv hv

end TauCeti.PrimitiveProductExamples
