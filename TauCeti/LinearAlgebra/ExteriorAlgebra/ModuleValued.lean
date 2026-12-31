/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
public import TauCeti.RingTheory.TensorProduct.MulRight
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior forms with values in a module

For modules `M` and `N` over a commutative ring `R`, the tensor product `N ⊗ ⋀M` holds the exterior
forms with values in `N`, written with the coefficient on the left, `n ⊗ ξ`. The forms of degree
one are the image of `N ⊗ M` under `ι`, and forms act on them by right multiplication on the
second factor.

## Main results

* `TauCeti.ExteriorAlgebra.involute_lTensor_ι_lTensor`: the grade involution is `-1` on forms of
  degree one, and `TauCeti.ExteriorAlgebra.involute_lTensor_of_mem_range`: it is `(-1) ^ n` on
  forms of degree `n`.
* `TensorProduct.involute_lTensor_involute_lTensor`: the grade involution of a Clifford algebra is
  still an involution after tensoring with a module.
* `TauCeti.ExteriorAlgebra.lTensor_ι_injective`: the inclusion of the forms of degree one is
  injective.
* `TauCeti.ExteriorAlgebra.extendMulRight_mem_range`: the wedge product of a `Hom(N, P)`-valued form
  of degree `p` with an `N`-valued form of degree `q` has degree `p + q`.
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

namespace TensorProduct

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The grade involution of a Clifford algebra, tensored with `N`, is an involution. For the zero
quadratic form this is the grade involution on `N`-valued exterior forms. -/
@[simp]
theorem involute_lTensor_involute_lTensor {Q : QuadraticForm R M} (x : N ⊗[R] CliffordAlgebra Q) :
    (involute (Q := Q)).toLinearMap.lTensor N ((involute (Q := Q)).toLinearMap.lTensor N x) =
      x := by
  rw [← LinearMap.lTensor_comp_apply, ← AlgHom.comp_toLinearMap, involute_comp_involute,
    AlgHom.toLinearMap_id, LinearMap.lTensor_id_apply]

/-- The image of `N ⊗ M` under `ι` consists of forms of degree one. -/
theorem lTensor_ι_mem_range (z : N ⊗[R] M) :
    (ExteriorAlgebra.ι R).lTensor N z ∈ LinearMap.range ((⋀[R]^1 M).subtype.lTensor N) := by
  induction z using TensorProduct.inductionOn with
  | tmul n m => exact ⟨n ⊗ₜ ⟨_, TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one m⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

end TensorProduct

namespace TauCeti.ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The grade involution is `-1` on `N`-valued forms of degree one. -/
theorem involute_lTensor_ι_lTensor {N : Type*} [AddCommGroup N] [Module R N] (z : N ⊗[R] M) :
    (involute (Q := (0 : QuadraticForm R M))).toLinearMap.lTensor N
        ((ExteriorAlgebra.ι R).lTensor N z) = -(ExteriorAlgebra.ι R).lTensor N z := by
  induction z using TensorProduct.inductionOn with
  | tmul n m => simp [tmul_neg]
  | add y z hy hz => simp only [map_add, hy, hz, neg_add]

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- The grade involution is `(-1) ^ n` on `N`-valued forms of degree `n`. -/
theorem involute_lTensor_of_mem_range {n : ℕ} {x : N ⊗[R] ExteriorAlgebra R M}
    (hx : x ∈ LinearMap.range ((⋀[R]^n M).subtype.lTensor N)) :
    (involute (Q := (0 : QuadraticForm R M))).toLinearMap.lTensor N x = (-1 : R) ^ n • x := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | tmul m ξ => simp [involute_of_mem_exteriorPower ξ.property]
  | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']

/-- The inclusion of the `N`-valued forms of degree one is injective. -/
theorem lTensor_ι_injective :
    Function.Injective ((ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M).lTensor N) :=
  Function.LeftInverse.injective (g := ExteriorAlgebra.ιInv.lTensor N) fun x ↦ by
    rw [← LinearMap.lTensor_comp_apply, show ExteriorAlgebra.ιInv ∘ₗ ExteriorAlgebra.ι R = .id from
      LinearMap.ext ExteriorAlgebra.ι_leftInverse, LinearMap.lTensor_id_apply]

/-- If `φ` takes values in `P`-valued forms of degree `p`, then `extendMulRight φ`, the wedge
product with `φ`, carries `N`-valued forms of degree `q` to `P`-valued forms of degree `p + q`. -/
theorem extendMulRight_mem_range {P : Type*} [AddCommMonoid P] [Module R P] {p q : ℕ}
    {φ : N →ₗ[R] P ⊗[R] ExteriorAlgebra R M}
    (hφ : ∀ n, φ n ∈ LinearMap.range ((⋀[R]^p M).subtype.lTensor P))
    {x : N ⊗[R] ExteriorAlgebra R M}
    (hx : x ∈ LinearMap.range ((⋀[R]^q M).subtype.lTensor N)) :
    LinearMap.extendMulRight φ x ∈ LinearMap.range ((⋀[R]^(p + q) M).subtype.lTensor P) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | tmul n ξ =>
    obtain ⟨y, hy⟩ := hφ n
    rw [LinearMap.lTensor_tmul, LinearMap.extendMulRight_tmul, ← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul b η => exact ⟨b ⊗ₜ ⟨_, SetLike.mul_mem_graded η.property ξ.property⟩, by simp⟩
    | add y y' h h' => simpa only [map_add] using add_mem h h'
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

/-- Multiplying an `N`-valued form of degree one on the right by a form of degree `n` gives a form
of degree `n + 1`. Its coefficients lie in the image of `p` when those of the first factor do. -/
theorem mulRight_lTensor_ι_lTensor_mem_range {P : Type*} [AddCommMonoid P] [Module R P]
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
