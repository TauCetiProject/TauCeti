/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.Coproduct
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

/-!
# The coproduct on symmetric tensors

For a free module, Roby's comparison transports the homogeneous divided-power coproduct
to a map from the symmetric tensors of degree `a + b` to the tensor product of the symmetric
tensors of degrees `a` and `b`. Inside the ordinary tensor powers this map cuts the tensor
after the first `a` slots. This is the first operation in the integral Clebsch–Gordan
construction of [Kings–Loeffler–Zerbes, §5.1](https://arxiv.org/abs/1501.03289v2).

## References

The transport through `DividedPowerAlgebra.symmetricTensorEquiv` follows the original
coproduct development in [Tau Ceti PR #58802](https://github.com/TauCetiProject/TauCeti/pull/58802).
-/

public noncomputable section

open TensorProduct

universe u

namespace TauCeti.DividedPowerAlgebra

open _root_.DividedPowerAlgebra

variable {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- In the ordinary tensor powers, concatenating the factors of the coproduct recovers the
comparison in the total degree. -/
theorem mulEquiv_comp_map_toTensorPower_comp_homogeneousCoproduct (a b : ℕ) :
    TensorPower.mulEquiv.toLinearMap ∘ₗ TensorProduct.map
          (toTensorPower (R := R) (M := M) a) (toTensorPower b) ∘ₗ
        homogeneousCoproduct R M a b = toTensorPower (a + b) := by
  apply homogeneousLawMap_injective (a + b)
  apply Subtype.ext
  simp only [coe_homogeneousLawMap_apply, LinearMap.toPolynomialLaw_comp,
    ← PolynomialLaw.comp_assoc,
    toPolynomialLaw_homogeneousCoproduct_comp_gamma, PolynomialLaw.toPolynomialLaw_map_comp_tmul,
    toPolynomialLaw_toTensorPower_comp_gamma,
    TensorPower.toPolynomialLaw_mulEquiv_comp_tmul_diagonalLaw]

end TauCeti.DividedPowerAlgebra

namespace TauCeti.TensorPower

open _root_.DividedPowerAlgebra _root_.TensorPower TauCeti.DividedPowerAlgebra

variable {R : Type u} [CommSemiring R] {M N : Type*}
  [AddCommMonoid M] [Module R M] [Module.Free R M]
  [AddCommMonoid N] [Module R N] [Module.Free R N]

variable (R M) in
/-- The bidegree-`(a,b)` coproduct on invariant tensors of a free module. -/
def symmetricTensorsCoproduct (a b : ℕ) :
    symmetricTensors R M (a + b) →ₗ[R] symmetricTensors R M a ⊗[R] symmetricTensors R M b :=
  (symmetricTensorEquiv R M (a + b)).arrowCongr
    (TensorProduct.congr (symmetricTensorEquiv R M a) (symmetricTensorEquiv R M b))
    (homogeneousCoproduct R M a b)

/-- Roby's comparison intertwines the divided-power and symmetric-tensor coproducts. -/
@[simp]
theorem symmetricTensorsCoproduct_symmetricTensorMap (a b : ℕ)
    (z : homogeneousSubmodule (R := R) (M := M) (a + b)) :
    symmetricTensorsCoproduct R M a b (symmetricTensorMap R M (a + b) z) =
      TensorProduct.map (symmetricTensorMap R M a) (symmetricTensorMap R M b)
        (homogeneousCoproduct R M a b z) := by
  rw [← symmetricTensorEquiv_apply, symmetricTensorsCoproduct, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply]
  have h (d : ℕ) : (symmetricTensorEquiv R M d).toLinearMap = symmetricTensorMap R M d :=
    LinearMap.ext (symmetricTensorEquiv_apply d)
  rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr, h, h]

/-- Including both output factors into ordinary tensor powers gives the consecutive-block
splitting of the input tensor. -/
@[simp]
theorem map_subtype_symmetricTensorsCoproduct (a b : ℕ) (t : symmetricTensors R M (a + b)) :
    TensorProduct.map (symmetricTensors R M a).subtype (symmetricTensors R M b).subtype
        (symmetricTensorsCoproduct R M a b t) =
      TensorPower.mulEquiv.symm (t : TensorPower R (a + b) M) := by
  obtain ⟨z, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective t
  apply TensorPower.mulEquiv.injective
  simp only [symmetricTensorsCoproduct_symmetricTensorMap, TensorProduct.map_map,
    subtype_comp_symmetricTensorMap, LinearEquiv.apply_symm_apply, coe_symmetricTensorMap_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (mulEquiv_comp_map_toTensorPower_comp_homogeneousCoproduct a b) z

/-- A diagonal tensor splits into the diagonal tensors of the two blocks with coefficient one. -/
@[simp]
theorem symmetricTensorsCoproduct_tprod_const (a b : ℕ) (x : M) :
    symmetricTensorsCoproduct R M a b
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a + b) x⟩ =
      ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a) x⟩ ⊗ₜ[R]
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := b) x⟩ := by
  rw [← symmetricTensorMap_dp (R := R) (a + b) x,
    symmetricTensorsCoproduct_symmetricTensorMap, homogeneousCoproduct_dp, TensorProduct.map_tmul]
  simp only [symmetricTensorMap_dp]

/-- The symmetric-tensor coproduct commutes with linear maps between free coefficient modules. -/
theorem symmetricTensorsCoproduct_comp_mapSymmetricTensors (a b : ℕ) (f : M →ₗ[R] N) :
    symmetricTensorsCoproduct R N a b ∘ₗ mapSymmetricTensors f (a + b) =
      TensorProduct.map (mapSymmetricTensors f a) (mapSymmetricTensors f b) ∘ₗ
        symmetricTensorsCoproduct R M a b := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective x
  have h := LinearMap.congr_fun (homogeneousCoproduct_comp_mapHomogeneousSubmodule a b f) z
  simp only [LinearMap.comp_apply] at h
  have hmap (d : ℕ) (v : homogeneousSubmodule (R := R) (M := M) d) :
      mapSymmetricTensors f d (symmetricTensorMap R M d v) =
        symmetricTensorMap R N d (mapHomogeneousSubmodule f d v) :=
    (LinearMap.congr_fun (symmetricTensorMap_comp_mapHomogeneousSubmodule d f) v).symm
  simp only [LinearMap.comp_apply, hmap, symmetricTensorsCoproduct_symmetricTensorMap, h,
    TensorProduct.map_map, symmetricTensorMap_comp_mapHomogeneousSubmodule]

end TauCeti.TensorPower
