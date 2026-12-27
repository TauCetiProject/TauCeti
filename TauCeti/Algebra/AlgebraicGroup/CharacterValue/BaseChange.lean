/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Evaluating characters after a change of coefficients

A point over `k` can be evaluated against a character defined over a larger ring `L`.
Acting on the character by a `k`-automorphism of `L` acts on the value by the same automorphism.
Extending the character further along `L → M` extends the value along this map.

These identities let one compare valuations of character values in different splitting fields.
They hold for Hopf algebras over semirings, without a splitting hypothesis.
-/

public section

open TauCeti WithConv
open scoped TensorProduct

namespace GroupLike

variable {k H L M : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [CommSemiring L] [Algebra k L]

/-- Evaluating a scalar conjugate of a character at a rational point conjugates its value. -/
theorem characterValue_smul_pointsBaseChange (σ : L ≃ₐ[k] L)
    (χ : GroupLike L (L ⊗[k] H)) (x : WithConv (H →ₐ[k] k)) :
    (σ • χ).characterValue L (AlgHom.pointsBaseChange L x) =
      Units.map (σ : L →* L) (χ.characterValue L (AlgHom.pointsBaseChange L x)) := by
  apply Units.ext
  simp only [val_characterValue, ScalarAut.val_smul, Units.coe_map,
    AlgHom.ofConv_pointsBaseChange, ← ScalarAut.tensorProductMap_eq_smul]
  exact x.ofConv.sectionBaseChange_rTensor σ.toAlgHom χ.val

variable [CommSemiring M] [Algebra k M] [Algebra L M] [IsScalarTower k L M]

/-- Evaluating a character after extending its coefficients gives the image of its value. -/
theorem characterValue_scalarTower_pointsBaseChange
    (χ : GroupLike L (L ⊗[k] H)) (x : WithConv (H →ₐ[k] k)) :
    (groupLikeScalarTowerHom χ).characterValue M (AlgHom.pointsBaseChange M x) =
      Units.map (algebraMap L M : L →* M) (χ.characterValue L (AlgHom.pointsBaseChange L x)) := by
  apply Units.ext
  simp only [val_characterValue, val_groupLikeScalarTowerHom, Units.coe_map,
    AlgHom.ofConv_pointsBaseChange]
  exact x.ofConv.sectionBaseChange_rTensor (IsScalarTower.toAlgHom k L M) χ.val

end GroupLike
