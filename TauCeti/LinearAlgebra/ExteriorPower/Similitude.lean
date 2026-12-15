/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Volume
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Similitudes on exterior powers

Let `B : M →ₛₗ[σ] M →ₗ[R] R` be a `σ`-sesquilinear form on a module `M` over a commutative ring
`R`, and let `R` be an algebra over a commutative ring `S` of multipliers. A similitude of `B`
with multiplier in `S` (an element of `LinearMap.similitudeGroup`) is a pair `(g, ν)` of a linear
automorphism `g` of `M` and a unit `ν` of `S` with `B (g x) (g y) = ν • B x y`. For a Hermitian
form on a module over a quadratic étale algebra `E/F` with its involution `σ`, taking `S = F`
gives the unitary similitude group `GU_E(M)`.

This file records how similitudes interact with the exterior Gram forms
`LinearMap.sesqExteriorPower` and with the volume `LinearMap.sesqVolume`:

* the induced automorphism `⋀ⁿ g` is a similitude of `B.sesqExteriorPower n` with multiplier
  `ν ^ n`, and `(g, ν) ↦ (⋀ⁿ g, ν ^ n)` is a group homomorphism between the similitude groups;
* on a finite free module whose form has a volume that is not a zero divisor (for instance a
  nondegenerate form over a field), every similitude satisfies the determinant norm identity
  `σ (det g) * det g = ν ^ finrank R M`. For `E/F` quadratic this is `N_{E/F} (det g) = ν ^ n`:
  the multiplier determines the norm of the determinant, though not the determinant itself.

In rank four and degree two, the homomorphism is the map `g ↦ ⋀² g`, with multiplier `ν ^ 2`, from
the unitary similitude group of a Hermitian space to the similitude group of the Hermitian form
induced on its second exterior power; this is the map underlying the exceptional isogeny of
Ichino and Prasanna.

## Main definitions

* `LinearMap.similitudeExteriorPowerHom`: the homomorphism `(g, ν) ↦ (⋀ⁿ g, ν ^ n)` from the
  similitude group of `B` to that of `B.sesqExteriorPower n`.

## Main results

* `LinearMap.coe_similitudeExteriorPowerHom`: the action and the multiplier of the image.
* `LinearMap.similitudeGroup_apply_det_mul_det`: the determinant norm identity
  `σ (det g) * det g = ν ^ finrank R M` for the similitude group.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, §5.1
  (Proposition 5.1) and §5.2.
-/

public section

noncomputable section

namespace LinearMap

variable {R M : Type*} [CommRing R] {σ : R →+* R} [AddCommGroup M] [Module R M]
  (B : M →ₛₗ[σ] M →ₗ[R] R) (S : Type*) [CommSemiring S] [Algebra S R]

/-- **Exterior powers of similitudes**: the homomorphism `(g, ν) ↦ (⋀ⁿ g, ν ^ n)` from the
similitude group of `B` to the similitude group of its `n`-th exterior Gram form
`B.sesqExteriorPower n`. That `⋀ⁿ g` scales `B.sesqExteriorPower n` by `ν ^ n` is
`LinearMap.sesqExteriorPower_map_map_of_apply_eq_mul`. -/
def similitudeExteriorPowerHom (n : ℕ) :
    B.similitudeGroup S →* (B.sesqExteriorPower n).similitudeGroup S where
  toFun g := ⟨((g : (M ≃ₗ[R] M) × Sˣ).1.exteriorPower n, (g : (M ≃ₗ[R] M) × Sˣ).2 ^ n),
    mem_similitudeGroup_iff.2 fun x y ↦ by
      -- `⋀ⁿ g` acts by `exteriorPower.map n g`.
      have hmap (z : ⋀[R]^n M) : (g : (M ≃ₗ[R] M) × Sˣ).1.exteriorPower n z =
          exteriorPower.map n ((g : (M ≃ₗ[R] M) × Sˣ).1 : M →ₗ[R] M) z :=
        LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap _ n) z
      rw [hmap, hmap, sesqExteriorPower_map_map_of_apply_eq_mul
        (B.similitudeGroup_map_app_eq_algebraMap_mul g) n x y, Units.smul_def, Algebra.smul_def,
        Units.val_pow_eq_pow_val, map_pow]⟩
  map_one' := Subtype.ext <| Prod.ext (by simp [LinearEquiv.one_eq_refl]) (one_pow n)
  map_mul' g h := Subtype.ext <| Prod.ext (by simp [LinearEquiv.mul_eq_trans]) (mul_pow _ _ n)

/-- The image of a similitude `(g, ν)` under `LinearMap.similitudeExteriorPowerHom` is
`(⋀ⁿ g, ν ^ n)`. -/
@[simp]
theorem coe_similitudeExteriorPowerHom (n : ℕ) (g : B.similitudeGroup S) :
    (B.similitudeExteriorPowerHom S n g : (⋀[R]^n M ≃ₗ[R] ⋀[R]^n M) × Sˣ) =
      ((g : (M ≃ₗ[R] M) × Sˣ).1.exteriorPower n, (g : (M ≃ₗ[R] M) × Sˣ).2 ^ n) :=
  (rfl)

variable {B S}

/-- **The determinant norm identity for similitudes**: on a finite free module whose form `B` has
a volume that is not a zero divisor, every similitude `(g, ν)` of `B` with multiplier in `S`
satisfies `σ (det g) * det g = ν ^ finrank R M`. For a nondegenerate Hermitian form over a
quadratic extension `E/F` with `S = F`, this is `N_{E/F} (det g) = ν ^ finrank E M`. -/
theorem similitudeGroup_apply_det_mul_det [Module.Free R M]
    {d : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R} (hd : B.sesqVolume d ∈ nonZeroDivisors R)
    (g : B.similitudeGroup S) :
    σ (LinearMap.det ((g : (M ≃ₗ[R] M) × Sˣ).1 : M →ₗ[R] M)) *
        LinearMap.det ((g : (M ≃ₗ[R] M) × Sˣ).1 : M →ₗ[R] M) =
      algebraMap S R (g : (M ≃ₗ[R] M) × Sˣ).2 ^ Module.finrank R M :=
  apply_det_mul_det_of_apply_eq_mul (B.similitudeGroup_map_app_eq_algebraMap_mul g) hd

end LinearMap
