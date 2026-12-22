/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction

/-!
# The dot action of `GL_n` and its centre

The diagonal root datum of `GL_n` pairs the character lattice `X*(T) = ℤⁿ` with the cocharacter
lattice `X_*(T) = ℤⁿ` by the dot product, with roots and coroots `e_i - e_j`. The cocharacters
killed by every root are the scalar ones `(c, …, c)`, the cocharacters of the centre of `GL_n`,
which is the connected torus of scalar matrices, and the pairing of a weight with `(1, …, 1)` is
the sum of its coordinates, its central character
(`TauCeti.GeneralLinear.mem_corootKer_flip_diagonalRootDatum_iff` and
`TauCeti.GeneralLinear.diagonalRootDatum_toLinearMap_apply_one`). Over a commutative ring `F` of
characteristic zero in which `2` is invertible, such as a field of characteristic zero, the dot
action of the Weyl group on `F ⊗ X*(T)`, for any base of the extended root datum, does not
change it.

For `GL₂` with its standard base, over such a ring `F` that is flat over `ℤ`, the simple reflection
`s` acts by `s ⬝ (a, b) = (b - 1, a + 1)`.
Both weights have central character `a + b`, while their pairings with the simple coroot
`h = (1, -1)`, which spans the Cartan subalgebra of the derived algebra `𝔰𝔩₂`, are `a - b` and
`-(a - b) - 2`: they are exchanged by the dot action `t ↦ -t - 2` of `𝔰𝔩₂`.

## Main results

* `TauCeti.GeneralLinear.toLinearMap_dotAction_apply_tmul_one`: the dot action preserves the
  pairing with `1 ⊗ (1, …, 1)`.
* `TauCeti.GeneralLinear.dotAction_baseChange_diagonalRootBase_one`: `s ⬝ (a, b) = (b - 1, a + 1)`.
* `TauCeti.GeneralLinear.toLinearMap_baseChange_diagonalRootDatum_two_tmul_one` and
  `TauCeti.GeneralLinear.coroot'_baseChange_diagonalSimpleRootIndex_one_zero`: the central
  character `a + b` and the pairing `a - b` with the simple coroot of the weight `(a, b)` of `GL₂`.
* `TauCeti.GeneralLinear.toLinearMap_dotAction_baseChange_diagonalRootBase_one_tmul_one` and
  `TauCeti.GeneralLinear.coroot'_dotAction_baseChange_diagonalRootBase_one`: every dot translate
  of `(a, b)` has central character `a + b`, and the simple coroot takes `s ⬝ (a, b)` to
  `-(a - b) - 2`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate I, for the roots of type `A`.
* J. S. Milne, *Algebraic Groups* (2017), Example 19.7 and Section 21.1, for the root datum of
  `GL_n`.
-/

public section

open RootPairing TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (F : Type*) [CommRing F] [CharZero F]

/-! ### The centre of `GL_n` -/

/-- **The dot action of `GL_n` preserves the central character**: over a commutative ring `F` of
characteristic zero in which `2` is invertible, for any base `b` of the extended root datum, `x`
and `w ⬝ x` pair to the same value with `1 ⊗ (1, …, 1)`. -/
theorem toLinearMap_dotAction_apply_tmul_one [Invertible (2 : F)] {n : ℕ}
    (b : ((diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).baseChange F).Base)
    (w : ((diagonalRootDatum n).baseChange F).weylGroup)
    (x : F ⊗[ℤ] (ULift.{u} (Fin n) →₀ ℤ)) :
    ((diagonalRootDatum n).baseChange F).toLinearMap (dotAction _ b w x) (1 ⊗ₜ 1) =
      ((diagonalRootDatum n).baseChange F).toLinearMap x (1 ⊗ₜ 1) :=
  toLinearMap_dotAction_apply_of_mem_corootKer_flip _ b
    (tmul_mem_corootKer_flip_baseChange F
      (mem_corootKer_flip_diagonalRootDatum_iff.mpr fun _ _ ↦ rfl) 1) w x

/-! ### `GL₂` -/

/-- The simple root `e₀ - e₁` of `GL₂`, with scalars extended to `F`. -/
private theorem root_baseChange_diagonalSimpleRootIndex_one_zero :
    ((diagonalRootDatum.{u} 2).baseChange F).root (diagonalSimpleRootIndex 1 0) =
      (1 : F) ⊗ₜ Finsupp.single (ULift.up 0) 1 - (1 : F) ⊗ₜ Finsupp.single (ULift.up 1) 1 := by
  rw [baseChange_root, diagonalRootDatum_root_diagonalSimpleRootIndex,
    SplitTorus.coordinateRoot_def, tmul_sub]
  rfl

/-- **The simple coroot of `GL₂` takes `(a, b)` to `a - b`**: this is the value of the weight on
`h = (1, -1)`, which spans the Cartan subalgebra of `𝔰𝔩₂`. -/
theorem coroot'_baseChange_diagonalSimpleRootIndex_one_zero (a b : F) :
    ((diagonalRootDatum.{u} 2).baseChange F).coroot' (diagonalSimpleRootIndex 1 0)
        (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1) = a - b := by
  rw [map_add, baseChange_coroot'_tmul, baseChange_coroot'_tmul, diagonalRootDatum_coroot'_apply,
    diagonalRootDatum_coroot'_apply]
  simp [sub_eq_add_neg]

/-- **The central character of the weight `(a, b)` of `GL₂` is `a + b`**: its pairing with the
cocharacter `1 ⊗ (1, 1)`. -/
theorem toLinearMap_baseChange_diagonalRootDatum_two_tmul_one (a b : F) :
    ((diagonalRootDatum.{u} 2).baseChange F).toLinearMap
        (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1) (1 ⊗ₜ 1) =
      a + b := by
  simp [LinearMap.baseChangePairing_tmul_tmul, SplitTorus.dotPairing_apply]

/-- **The dot action of the simple reflection of `GL₂`**: `s ⬝ (a, b) = (b - 1, a + 1)`. -/
theorem dotAction_baseChange_diagonalRootBase_one [Module.Flat ℤ F] [Invertible (2 : F)]
    (a b : F) :
    dotAction ((diagonalRootDatum.{u} 2).baseChange F) ((diagonalRootBase 1).baseChange F)
        (weylGroup.ofIdx _ (diagonalSimpleRootIndex 1 0))
        (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1) =
      (b - 1) ⊗ₜ Finsupp.single (ULift.up 0) 1 + (a + 1) ⊗ₜ Finsupp.single (ULift.up 1) 1 := by
  -- `s` inverts only its simple root, as it does over the domain `ℤ`
  have h : inversionsFinset ((diagonalRootDatum.{u} 2).baseChange F)
      ((diagonalRootBase 1).baseChange F) (weylGroup.ofIdx _ (diagonalSimpleRootIndex 1 0)) =
        {diagonalSimpleRootIndex 1 0} := by
    rw [← inversionsFinset_ofIdx _ (diagonalRootBase.{u} 1) (i := diagonalSimpleRootIndex 1 0)
      (by simp)]
    ext j
    simp only [mem_inversionsFinset, mem_inversions, Base.isPos_baseChange_iff,
      weylGroupToPerm_ofIdx_apply, baseChange_reflectionPerm]
  rw [dotAction_eq_smul_sub_sum, RootPairing.weylGroup.ofIdx_inv_eq, h, Finset.sum_singleton,
    RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, coroot'_baseChange_diagonalSimpleRootIndex_one_zero,
    root_baseChange_diagonalSimpleRootIndex_one_zero,
    TensorProduct.tmul_eq_smul_one_tmul (R := ℤ) a, TensorProduct.tmul_eq_smul_one_tmul (R := ℤ) b,
    TensorProduct.tmul_eq_smul_one_tmul (R := ℤ) (b - 1),
    TensorProduct.tmul_eq_smul_one_tmul (R := ℤ) (a + 1)]
  module

/-- **The simple coroot takes `s ⬝ (a, b)` to `-(a - b) - 2`**, the image of `a - b` under the dot
action `t ↦ -t - 2` of `𝔰𝔩₂`. -/
theorem coroot'_dotAction_baseChange_diagonalRootBase_one [Module.Flat ℤ F]
    [Invertible (2 : F)] (a b : F) :
    ((diagonalRootDatum.{u} 2).baseChange F).coroot' (diagonalSimpleRootIndex 1 0)
        (dotAction ((diagonalRootDatum.{u} 2).baseChange F) ((diagonalRootBase 1).baseChange F)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 1 0))
          (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1)) =
      -(a - b) - 2 := by
  rw [dotAction_baseChange_diagonalRootBase_one,
    coroot'_baseChange_diagonalSimpleRootIndex_one_zero]
  ring

/-- **The dot translates of the weight `(a, b)` of `GL₂` have central character `a + b`.** -/
theorem toLinearMap_dotAction_baseChange_diagonalRootBase_one_tmul_one [Module.Flat ℤ F]
    [Invertible (2 : F)] (a b : F) (w : ((diagonalRootDatum.{u} 2).baseChange F).weylGroup) :
    ((diagonalRootDatum.{u} 2).baseChange F).toLinearMap
        (dotAction _ ((diagonalRootBase 1).baseChange F) w
          (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1)) (1 ⊗ₜ 1) =
      a + b := by
  rw [toLinearMap_dotAction_apply_tmul_one, toLinearMap_baseChange_diagonalRootDatum_two_tmul_one]

end TauCeti.GeneralLinear
