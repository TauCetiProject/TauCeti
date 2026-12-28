/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.TensorProduct
import Mathlib.LinearAlgebra.Contraction
import TauCeti.Data.Multiset.Bind
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Roots

/-!
# Characteristic roots on a Hom space

Under `dualTensorHomEquiv`, the action `u ↦ G ∘ u ∘ F⁻¹` is the tensor product of the
contragredient of `F` with `G`. Thus `LinearMap.aroots_charpoly_tensorProduct` gives
all eigenvalue ratios with multiplicity, without a semisimplicity assumption.
This extends the matrix conjugation calculation in
`Matrix.GeneralLinearGroup.aroots_charpoly_innerAut` to two independent modules.
-/

public section

open Module Polynomial

namespace LinearEquiv

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Free R V] [Module.Finite R V]
  [AddCommGroup W] [Module R W] [Free R W] [Module.Finite R W]
  {Ω : Type*} [Field Ω] [Algebra R Ω]

/-- Over a common splitting field, the characteristic roots of the action on `V →ₗ[R] W`
are the eigenvalues of `G` divided by those of `F`, once per pair of positions. -/
theorem aroots_charpoly_arrowCongr (F : V ≃ₗ[R] V) (G : W ≃ₗ[R] W)
    (hF : (F.toLinearMap.charpoly.map (algebraMap R Ω)).Splits)
    (hG : (G.toLinearMap.charpoly.map (algebraMap R Ω)).Splits) :
    (F.arrowCongr G : (V →ₗ[R] W) ≃ₗ[R] (V →ₗ[R] W)).toLinearMap.charpoly.aroots Ω =
      (F.toLinearMap.charpoly.aroots Ω ×ˢ G.toLinearMap.charpoly.aroots Ω).map
        fun p ↦ p.2 / p.1 := by
  have := (algebraMap R Ω).domain_nontrivial
  have hinv : F.symm.toLinearMap * F.toLinearMap = 1 := by ext; simp
  have hs : (F.symm.toLinearMap.dualMap.charpoly.map (algebraMap R Ω)).Splits := by
    rw [LinearMap.charpoly_dualMap, splits_iff_card_roots, ← aroots_def,
      LinearMap.aroots_charpoly_of_mul_eq_one hinv, Multiset.card_map, hF.card_aroots_charpoly,
      F.symm.toLinearMap.charpoly_monic.natDegree_map, LinearMap.charpoly_natDegree]
  let e := dualTensorHomEquiv R V W
  have he : e.symm.conj (F.arrowCongr G : (V →ₗ[R] W) ≃ₗ[R] (V →ₗ[R] W)).toLinearMap =
      TensorProduct.map F.symm.toLinearMap.dualMap G.toLinearMap := by
    ext φ w
    apply e.injective
    simp only [TensorProduct.AlgebraTensorModule.curry_apply]
    ext v
    simp [e, LinearMap.dualMap_apply]
  rw [← charpoly_conj (M₂ := TensorProduct R (Dual R V) W) e.symm, he,
    LinearMap.aroots_charpoly_tensorProduct hs hG,
    LinearMap.charpoly_dualMap, LinearMap.aroots_charpoly_of_mul_eq_one hinv]
  rw [← Multiset.map_id (G.toLinearMap.charpoly.aroots Ω), ← Multiset.prodMap_map_product,
    Multiset.map_map]
  simp [div_eq_mul_inv, mul_comm]

end LinearEquiv
