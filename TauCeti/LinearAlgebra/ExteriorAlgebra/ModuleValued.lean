/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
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
* `ExteriorAlgebra.map_semilinearMapLinear_mulRight_lTensor_ι_lTensor`: a semilinear map of
  coefficients together with the induced map `ExteriorAlgebra.semilinearMap` of forms respects
  this product.
* `ExteriorAlgebra.map_semilinearMapLinear_mem_range`: the same map preserves the exterior
  degree, and carries coefficients in one submodule to coefficients in another submodule
  containing their images.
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

namespace ExteriorAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {R' M' N' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M'] [AddCommGroup N']
  [Module R' N'] {a : R →+* R'}

/-- For semilinear maps `f` of coefficients and `φ` of vectors, the induced map
`n ⊗ ξ ↦ f n ⊗ semilinearMap φ ξ` of module-valued forms respects the product of a form of degree
one by a form `ξ`. -/
theorem map_semilinearMapLinear_mulRight_lTensor_ι_lTensor (f : N →ₛₗ[a] N') (φ : M →ₛₗ[a] M')
    (ξ : ExteriorAlgebra R M) (y : N ⊗[R] M) :
    TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ)
        ((LinearMap.mulRight R ξ).lTensor N ((ExteriorAlgebra.ι R).lTensor N y)) =
      (LinearMap.mulRight R' (ExteriorAlgebra.semilinearMap φ ξ)).lTensor N'
        ((ExteriorAlgebra.ι R').lTensor N' (TensorProduct.map f φ y)) := by
  induction y using TensorProduct.inductionOn with
  | tmul n m => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- For semilinear maps `f` of coefficients and `φ` of vectors, the induced map
`n ⊗ ξ ↦ f n ⊗ semilinearMap φ ξ` of module-valued forms carries forms of degree `n` with
coefficients in the image of `p` to forms of degree `n` with coefficients in the image of `p'`,
when `f` maps the image of `p` into the image of `p'`. -/
theorem map_semilinearMapLinear_mem_range {P P' : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup P'] [Module R' P'] {f : N →ₛₗ[a] N'} (φ : M →ₛₗ[a] M') {p : P →ₗ[R] N}
    {p' : P' →ₗ[R'] N'} (hf : ∀ x, f (p x) ∈ LinearMap.range p') {n : ℕ}
    {x : N ⊗[R] ExteriorAlgebra R M}
    (hx : x ∈ LinearMap.range (TensorProduct.map p (⋀[R]^n M).subtype)) :
    TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) x ∈
      LinearMap.range (TensorProduct.map p' (⋀[R']^n M').subtype) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | tmul q ξ =>
    obtain ⟨q', hq'⟩ := hf q
    refine ⟨q' ⊗ₜ ⟨_, ExteriorAlgebra.semilinearMap_mem_exteriorPower φ ξ.property⟩, ?_⟩
    simp [hq']
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

end ExteriorAlgebra
