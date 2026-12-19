/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Transport of balanced tensors across a change of balancing ring

This extends `BalancedTensorProduct.map` and `BalancedTensorProduct.congr` to maps
between different balancing rings. For a map, both actions must correspond along
the same function on scalars. For an equivalence we use a bijection. This compares
the balanced square of a generating bimodule with the balanced square of the
degree-one piece over the degree-zero algebra.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable {k A B M N M' N' : Type*} [CommRing k] [Semiring A] [Semiring B]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N]
  [AddCommGroup M'] [Module k M'] [Module Bᵐᵒᵖ M']
  [AddCommGroup N'] [Module k N'] [Module B N']

/-- A pair of linear maps respecting the actions along a common scalar function
induces a map of balanced tensor products. -/
def mapAlong (e : A → B) (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (a : A) m, f (op a • m) = op (e a) • f m)
    (hg : ∀ (a : A) n, g (a • n) = e a • g n) :
    BalancedTensorProduct k A M N →ₗ[k] BalancedTensorProduct k B M' N' :=
  lift (((mk k B).comp f).compl₂ g) (fun a m n ↦ by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, mk_apply, hf, hg]
    exact balance k B (e a) (f m) (g n))

@[simp]
theorem mapAlong_tmul (e : A → B) (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (a : A) m, f (op a • m) = op (e a) • f m)
    (hg : ∀ (a : A) n, g (a • n) = e a • g n) (m : M) (n : N) :
    mapAlong e f g hf hg (tmul k A m n) = tmul k B (f m) (g n) :=
  by simp [mapAlong]

variable (e : A ≃ B) (f : M ≃ₗ[k] M') (g : N ≃ₗ[k] N')
  (hf : ∀ (a : A) m, f (op a • m) = op (e a) • f m)
  (hg : ∀ (a : A) n, g (a • n) = e a • g n)

/-- Equivalences intertwining both actions along a bijection of scalar sets induce a
linear equivalence of the balanced tensor products over the common ground ring. -/
def congrOfEquiv :
    BalancedTensorProduct k A M N ≃ₗ[k] BalancedTensorProduct k B M' N' :=
  LinearEquiv.ofLinearMap (mapAlong e f.toLinearMap g.toLinearMap hf hg)
    (mapAlong e.symm f.symm.toLinearMap g.symm.toLinearMap
      (fun b m ↦ f.injective (by simp [hf]))
      (fun b n ↦ g.injective (by simp [hg])))
    (hom_ext fun _ _ ↦ by simp) (hom_ext fun _ _ ↦ by simp)

@[simp]
theorem congrOfEquiv_tmul (m : M) (n : N) :
    congrOfEquiv e f g hf hg (tmul k A m n) = tmul k B (f m) (g n) := by
  simp [congrOfEquiv]

@[simp]
theorem congrOfEquiv_symm_tmul (m : M') (n : N') :
    (congrOfEquiv e f g hf hg).symm (tmul k B m n) =
      tmul k A (f.symm m) (g.symm n) := by
  simp [congrOfEquiv]

end TauCeti.BalancedTensorProduct
