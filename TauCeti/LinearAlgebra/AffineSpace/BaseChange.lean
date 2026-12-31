/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of affine maps between modules

An affine map `f : M → N` between modules over a commutative ring `R` is `x ↦ f₀ x + f 0` with `f₀`
linear. For an `R`-algebra `S`, its base change is the affine map `S ⊗ M → S ⊗ N` with linear part
`S ⊗ f₀` and value `1 ⊗ f 0` at `0`. It is the only `S`-affine map which extends `f` along
`x ↦ 1 ⊗ x`.

For instance, an affine automorphism of a lattice extends to its rational vector space.

## Main definitions

* `AffineMap.baseChange`: the base change of an affine map.

## Main results

* `AffineMap.baseChange_one_tmul`: the base change extends the given map.
* `AffineMap.baseChange_apply_add`: the base change moves `y + z` to the image of `y` plus the image
  of `z` under the linear part.
* `AffineMap.ext_one_tmul`, `AffineMap.eq_baseChange_iff`: an `S`-affine map on `S ⊗ M` is
  determined by its values at the vectors `1 ⊗ x`, so the base change is the only such extension.
* `AffineMap.baseChange_toAffineMap`: the base change of a linear map.
* `AffineMap.baseChange_comp`, `AffineMap.baseChange_id`: functoriality.
* `AffineEquiv.baseChange_toAffineMap_one`, `AffineEquiv.baseChange_toAffineMap_mul`,
  `AffineEquiv.baseChange_toAffineMap_inv`: the base changes of the identity, of a product and of an
  inverse of affine automorphisms.
* `AffineMap.baseChange_constVAdd`: the base change of a translation.
-/

public section

open TensorProduct

namespace AffineMap

variable {R M N Q : Type*} (S : Type*) [CommRing R] [Ring S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]

/-- **The base change** `S ⊗ M → S ⊗ N` of an affine map `f : M → N` between `R`-modules: the affine
map with linear part `S ⊗ f₀` and value `1 ⊗ f 0` at `0`. -/
noncomputable def baseChange (f : M →ᵃ[R] N) : S ⊗[R] M →ᵃ[S] S ⊗[R] N :=
  (f.linear.baseChange S).toAffineMap + const S _ (1 ⊗ₜ f 0)

/-- The base change is `S ⊗ f₀` followed by the translation by `1 ⊗ f 0`. -/
theorem baseChange_apply (f : M →ᵃ[R] N) (y : S ⊗[R] M) :
    f.baseChange S y = f.linear.baseChange S y + 1 ⊗ₜ f 0 := (rfl)

/-- The linear part of the base change is the base change of the linear part. -/
@[simp]
theorem baseChange_linear (f : M →ᵃ[R] N) : (f.baseChange S).linear = f.linear.baseChange S := by
  simp [baseChange]

/-- The value of the base change at `0` is `1 ⊗ f 0`. -/
@[simp]
theorem baseChange_apply_zero (f : M →ᵃ[R] N) : f.baseChange S 0 = 1 ⊗ₜ f 0 := by
  simp [baseChange_apply]

/-- The value of the base change at a sum `y + z` is its value at `y` plus the value of its linear
part at `z`. -/
theorem baseChange_apply_add (f : M →ᵃ[R] N) (y z : S ⊗[R] M) :
    f.baseChange S (y + z) = f.baseChange S y + f.linear.baseChange S z := by
  rw [baseChange_apply, baseChange_apply, map_add, add_right_comm]

/-- The base change of `f` extends `f`. -/
@[simp]
theorem baseChange_one_tmul (f : M →ᵃ[R] N) (x : M) : f.baseChange S (1 ⊗ₜ x) = 1 ⊗ₜ f x := by
  rw [baseChange_apply, LinearMap.baseChange_tmul, ← tmul_add, ← f.apply_eq_linear_add_apply_zero]

variable {S} in
/-- Two `S`-affine maps on `S ⊗ M` that agree at the vectors `1 ⊗ x` are equal. -/
theorem ext_one_tmul {V P : Type*} [AddCommGroup V] [Module S V] [AddTorsor V P]
    {f g : S ⊗[R] M →ᵃ[S] P} (h : ∀ x : M, f (1 ⊗ₜ x) = g (1 ⊗ₜ x)) : f = g := by
  have h0 : f 0 = g 0 := by simpa using h 0
  refine ext_linear (LinearMap.ext_one_tmul fun x ↦ ?_) h0
  rw [← sub_zero (1 ⊗ₜ x), ← vsub_eq_sub, linear_apply_vsub, linear_apply_vsub, h, h0]

variable {S} in
/-- **The universal property of the base change.** The base change of `f` is the only `S`-affine map
which extends `f`. -/
theorem eq_baseChange_iff {f : M →ᵃ[R] N} {g : S ⊗[R] M →ᵃ[S] S ⊗[R] N} :
    g = f.baseChange S ↔ ∀ x, g (1 ⊗ₜ x) = 1 ⊗ₜ f x :=
  ⟨fun h x ↦ by rw [h, baseChange_one_tmul],
    fun h ↦ ext_one_tmul fun x ↦ by rw [h, baseChange_one_tmul]⟩

/-- For a linear map, the base change as an affine map is the base change as a linear map. -/
@[simp]
theorem baseChange_toAffineMap (f : M →ₗ[R] N) :
    f.toAffineMap.baseChange S = (f.baseChange S).toAffineMap :=
  (eq_baseChange_iff.mpr fun x ↦ by simp).symm

/-- Base change respects composition. -/
theorem baseChange_comp (f : N →ᵃ[R] Q) (g : M →ᵃ[R] N) :
    (f.comp g).baseChange S = (f.baseChange S).comp (g.baseChange S) :=
  (eq_baseChange_iff.mpr fun x ↦ by simp).symm

/-- The base change of the identity is the identity. -/
@[simp]
theorem baseChange_id : (AffineMap.id R M).baseChange S = AffineMap.id S (S ⊗[R] M) :=
  (eq_baseChange_iff.mpr fun x ↦ by simp).symm

/-- The base change of the translation by `x` is the translation by `1 ⊗ x`. -/
@[simp]
theorem baseChange_constVAdd (x : M) :
    (AffineEquiv.constVAdd R M x).toAffineMap.baseChange S =
      (AffineEquiv.constVAdd S (S ⊗[R] M) (1 ⊗ₜ x)).toAffineMap :=
  (eq_baseChange_iff.mpr fun y ↦ by simp [tmul_add]).symm

end AffineMap

namespace AffineEquiv

variable {R M : Type*} (S : Type*) [CommRing R] [Ring S] [Algebra R S] [AddCommGroup M] [Module R M]

/-- The base change of the identity automorphism is the identity. -/
@[simp]
theorem baseChange_toAffineMap_one :
    (1 : M ≃ᵃ[R] M).toAffineMap.baseChange S = (1 : S ⊗[R] M ≃ᵃ[S] S ⊗[R] M).toAffineMap := by
  rw [one_def, coe_refl_to_affineMap, AffineMap.baseChange_id, one_def, coe_refl_to_affineMap]

/-- The base change of the affine map of a product of affine automorphisms is the composite of the
base changes. -/
theorem baseChange_toAffineMap_mul (f g : M ≃ᵃ[R] M) :
    (f * g).toAffineMap.baseChange S =
      (f.toAffineMap.baseChange S).comp (g.toAffineMap.baseChange S) := by
  rw [mul_def, coe_trans_to_affineMap, AffineMap.baseChange_comp]

/-- The base change of a product of affine automorphisms acts on a point by the base changes of the
two factors, one after the other. -/
theorem baseChange_toAffineMap_mul_apply (f g : M ≃ᵃ[R] M) (y : S ⊗[R] M) :
    (f * g).toAffineMap.baseChange S y =
      f.toAffineMap.baseChange S (g.toAffineMap.baseChange S y) := by
  rw [baseChange_toAffineMap_mul, AffineMap.comp_apply]

variable {S} in
/-- If the base change of an affine automorphism `f` is the affine automorphism `g`, the base change
of `f⁻¹` is `g⁻¹`. -/
theorem baseChange_toAffineMap_inv {f : M ≃ᵃ[R] M} {g : S ⊗[R] M ≃ᵃ[S] S ⊗[R] M}
    (h : f.toAffineMap.baseChange S = g.toAffineMap) :
    f⁻¹.toAffineMap.baseChange S = g⁻¹.toAffineMap := by
  -- the two maps agree at every value `g y`
  refine AffineMap.ext fun y ↦ ?_
  obtain ⟨y, rfl⟩ := g.surjective y
  have hy := baseChange_toAffineMap_mul_apply S f⁻¹ f y
  rw [inv_mul_cancel, baseChange_toAffineMap_one, h] at hy
  simpa [inv_def] using hy.symm

end AffineEquiv
