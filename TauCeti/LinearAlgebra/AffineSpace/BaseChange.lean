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
* `AffineEquiv.baseChangeHom`: the base change of affine automorphisms, as a group homomorphism.

## Main results

* `AffineMap.baseChange_one_tmul`: the base change extends the given map.
* `AffineMap.ext_one_tmul`, `AffineMap.eq_baseChange_iff`: an `S`-affine map on `S ⊗ M` is
  determined by its values at the vectors `1 ⊗ x`, so the base change is the only such extension.
* `AffineMap.baseChange_toAffineMap`: the base change of a linear map.
* `AffineMap.baseChange_comp`, `AffineMap.baseChange_id`: functoriality.
* `AffineMap.baseChange_constVAdd`: the base change of a translation.
* `AffineEquiv.baseChange_mul_apply`: the values of the base change of a product of affine
  automorphisms.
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

/-- **The base change of affine automorphisms** of `M` to `S ⊗ M`, as a group homomorphism. The
affine map of the image of `f` is the base change of the affine map of `f`. -/
noncomputable def baseChangeHom : (M ≃ᵃ[R] M) →* (S ⊗[R] M ≃ᵃ[S] S ⊗[R] M) :=
  equivUnitsAffineMap.symm.toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun f := f.toAffineMap.baseChange S
      map_one' := AffineMap.baseChange_id S
      map_mul' f g := AffineMap.baseChange_comp S f.toAffineMap g.toAffineMap }

/-- The affine map of the base change of `f` is the base change of the affine map of `f`. -/
@[simp]
theorem toAffineMap_baseChangeHom (f : M ≃ᵃ[R] M) :
    (baseChangeHom S f).toAffineMap = f.toAffineMap.baseChange S :=
  (rfl)

/-- The base change of `f` as an affine automorphism has the same values as its base change as an
affine map. -/
@[simp]
theorem baseChangeHom_apply (f : M ≃ᵃ[R] M) (y : S ⊗[R] M) :
    baseChangeHom S f y = f.toAffineMap.baseChange S y := by
  rw [← toAffineMap_baseChangeHom, coe_toAffineMap]

/-- The base change of a product of affine automorphisms applies the base changes of the two
factors, one after the other. -/
@[simp]
theorem baseChange_mul_apply (f g : M ≃ᵃ[R] M) (y : S ⊗[R] M) :
    (f * g).toAffineMap.baseChange S y =
      f.toAffineMap.baseChange S (g.toAffineMap.baseChange S y) := by
  simp only [← baseChangeHom_apply, map_mul, coe_mul, Function.comp_apply]

end AffineEquiv
