/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.HopfAlgebra.Integral
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The retraction of a coaction that an integral defines

Let `H` be a Hopf algebra over `R` and let `φ : H → R` be a linear map. The coaction `P → P ⊗ H` of
a comodule is a morphism to the cofree comodule on `P`. This file defines the map

  `P ⊗ H → P, p ⊗ h ↦ ∑ φ (p₁ * S h) • p₀`.

It is a retraction of the coaction up to the factor `φ 1`. If `H` is commutative and `φ` is a left
invariant integral, it is a morphism of comodules. So if `φ 1 = 1`, every comodule is a direct
summand of a cofree comodule, that is, every comodule is relatively injective.

## Main definitions

* `TauCeti.Comodule.integralRetraction`: the map `P ⊗ H → P`.

## Main results

* `TauCeti.Comodule.integralRetraction_coact`: it is a retraction of the coaction up to the factor
  `φ 1`.
* `TauCeti.Comodule.coact_integralRetraction`: for a left invariant integral, it is a morphism from
  the cofree comodule.

## References

* Y. Doi, *Algebras with total integrals*, Comm. Algebra **13** (1985), 2137–2159.
-/

public section

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H P Q : Type*} [CommSemiring R]
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

section Semiring

variable [Semiring H] [HopfAlgebra R H] [Comodule R H P] [Comodule R H Q] {φ : H →ₗ[R] R}

variable (P φ) in
/-- The map `p ⊗ h ↦ ∑ φ (p₁ * S h) • p₀` from the cofree comodule `P ⊗ H` to `P`. -/
noncomputable def integralRetraction : P ⊗[R] H →ₗ[R] P :=
  TensorProduct.rid R P ∘ₗ (φ ∘ₗ LinearMap.mul' R H).lTensor P ∘ₗ
    (TensorProduct.assoc R P H H).toLinearMap ∘ₗ TensorProduct.map coact (antipode R)

@[simp]
theorem integralRetraction_tmul (p : P) (h : H) :
    integralRetraction P φ (p ⊗ₜ h) =
      coactComponent (φ ∘ₗ LinearMap.mulRight R (antipode R h)) p := by
  simp only [integralRetraction, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, coactComponent_apply]
  induction coact (R := R) (C := H) p with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul p x => simp

/-- The map `TauCeti.Comodule.integralRetraction` is natural for morphisms of comodules. -/
theorem integralRetraction_rTensor {g : P →ₗ[R] Q}
    (hg : ∀ p, coact (R := R) (C := H) (g p) = g.rTensor H (coact p)) (x : P ⊗[R] H) :
    integralRetraction Q φ (g.rTensor H x) = g (integralRetraction P φ x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p h =>
    rw [LinearMap.rTensor_tmul, integralRetraction_tmul, integralRetraction_tmul,
      coactComponent_apply, coactComponent_apply, hg, LinearMap.tensorComponent_rTensor]

/-- The composite of the coaction and `TauCeti.Comodule.integralRetraction` is the multiplication by
`φ 1`. So the second map is a retraction of the coaction when `φ 1 = 1`. -/
@[simp]
theorem integralRetraction_coact (p : P) :
    integralRetraction P φ (coact (R := R) (C := H) p) = φ 1 • p := by
  have h₁ : integralRetraction P φ (coact (R := R) (C := H) p) =
      TensorProduct.rid R P ((φ ∘ₗ LinearMap.mul' R H).lTensor P (TensorProduct.assoc R P H H
        ((coact (R := R) (C := H)).rTensor H ((antipode R).lTensor P (coact p))))) := by
    rw [← LinearMap.comp_apply (LinearMap.rTensor _ _), LinearMap.rTensor_comp_lTensor]
    simp only [integralRetraction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have h₂ := lTensor_map_comp_comul_rTensor_coact (R := R) (C := H) (.id : P →ₗ[R] P)
    (.id : H →ₗ[R] H) (antipode R) p
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.rTensor_id, LinearMap.id_apply] at h₂
  have h₃ : (φ ∘ₗ LinearMap.mul' R H) ∘ₗ TensorProduct.map .id (antipode R) ∘ₗ comul =
      φ 1 • counit := by
    ext x
    rw [← LinearMap.lTensor_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h₁, ← h₂, ← LinearMap.lTensor_comp_apply, h₃, LinearMap.lTensor_smul, LinearMap.smul_apply,
    map_smul, rid_lTensor_counit_coact]

end Semiring

variable [CommSemiring H] [HopfAlgebra R H] [Comodule R H P] {φ : H →ₗ[R] R}

/-- Strong invariance of the integral, with the antipode on the other factor. -/
private theorem tensorComponent_comul (hφ : φ.IsLeftInvariantIntegral) (x : H) {h : H} {ι : Type*}
    (r : Coalgebra.Repr R h ι) :
    LinearMap.tensorComponent (φ ∘ₗ LinearMap.mulRight R (antipode R h)) (comul x) =
      ∑ i ∈ r.index, φ (x * antipode R (r.left i)) • r.right i := by
  have hs := hφ.strong_invariance (ℛ R x) r.antipode
  rw [← (ℛ R x).eq]
  simpa [mul_comm] using hs

/-- For a left invariant integral, `TauCeti.Comodule.integralRetraction` is a morphism from the
cofree comodule on `P`. -/
theorem coact_integralRetraction (hφ : φ.IsLeftInvariantIntegral) (x : P ⊗[R] H) :
    coact (R := R) (C := H) (integralRetraction P φ x) =
      (integralRetraction P φ).rTensor H (cofreeCoact R H P x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p h =>
    let r := ℛ R h
    rw [integralRetraction_tmul, coact_coactComponent, cofreeCoact_tmul, ← r.eq]
    simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, integralRetraction_tmul, coactComponent_apply]
    induction coact (R := R) (C := H) p with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
    | tmul p x =>
      rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, tensorComponent_comul hφ x r,
        TensorProduct.tmul_sum]
      simp [TensorProduct.smul_tmul]

end TauCeti.Comodule
