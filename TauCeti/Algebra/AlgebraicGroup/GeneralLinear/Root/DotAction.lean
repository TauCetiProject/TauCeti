/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Central
-- `Module.Flat.of_isBezout`: a domain of characteristic zero is flat over `ℤ`, as the extension of
-- the base of `GL₂` in the statements over a domain asks.
public import TauCeti.RingTheory.Flat.TorsionFree

/-!
# The dot action of `GL_n` and its centre

The diagonal root datum of `GL_n` pairs the character lattice `X*(T) = ℤⁿ` with the cocharacter
lattice `X_*(T) = ℤⁿ` by the dot product, with roots and coroots `e_i - e_j`. A root takes a
cocharacter `y` to `y_i - y_j`, so the cocharacters killed by every root are the scalar ones
`(c, …, c)`, the cocharacters of the centre of `GL_n`. The pairing of a weight with `(1, …, 1)` is
the sum of its coordinates, its central character. Over a commutative ring `F` of characteristic
zero, flat over `ℤ`, in which `2` is invertible, such as a field of characteristic zero, the dot
action of the Weyl group on `F ⊗ X*(T)` does not change it.

For `GL₂` with its standard base, over such a ring `F` that is a domain, the simple reflection `s`
acts by `s ⬝ (a, b) = (b - 1, a + 1)`.
Both weights have central character `a + b`, while their pairings with the simple coroot
`h = (1, -1)`, which spans the Cartan subalgebra of the derived algebra `𝔰𝔩₂`, are `a - b` and
`-(a - b) - 2`: they are exchanged by the dot action `t ↦ -t - 2` of `𝔰𝔩₂`.

## Main results

* `TauCeti.GeneralLinear.mem_corootKer_flip_diagonalRootDatum_iff`: the cocharacters killed by every
  root are the constant ones.
* `TauCeti.GeneralLinear.diagonalRootDatum_toLinearMap_apply_one`: the pairing with `(1, …, 1)` is
  the sum of the coordinates.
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

/-! ### The centre of `GL_n` -/

/-- **The cocharacters of `GL_n` killed by every root are the constant ones**, the cocharacters of
the centre. -/
theorem mem_corootKer_flip_diagonalRootDatum_iff {n : ℕ} {y : ULift.{u} (Fin n) → ℤ} :
    y ∈ (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).flip.corootKer ↔
      ∀ i j, y i = y j := by
  simp only [mem_corootKer, coroot', flip_toLinearMap, LinearMap.flip_flip, flip_coroot]
  refine ⟨fun h i j ↦ ?_, fun h p ↦ ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact sub_eq_zero.mp ((diagonalRootDatum_root'_apply ⟨(i, j), hij⟩ y).symm.trans (h _))
  · rw [← root', diagonalRootDatum_root'_apply, h p.val.1 p.val.2, sub_self]

/-- **The central character of a weight of `GL_n` is the sum of its coordinates**: the pairing of
`x` with the cocharacter `(1, …, 1)`. -/
theorem diagonalRootDatum_toLinearMap_apply_one {n : ℕ} (x : ULift.{u} (Fin n) →₀ ℤ) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).toLinearMap x 1 = ∑ i, x i := by
  simp [SplitTorus.dotPairing_apply, Finsupp.sum_fintype]

variable (F : Type*) [CommRing F] [CharZero F]

/-- **The dot action of `GL_n` preserves the central character**: over a commutative ring `F` of
characteristic zero, flat over `ℤ`, in which `2` is invertible, `x` and `w ⬝ x` pair to the same
value with `1 ⊗ (1, …, 1)`. -/
theorem toLinearMap_dotAction_apply_tmul_one [Module.Flat ℤ F] [Invertible (2 : F)] {n : ℕ}
    (b : (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).Base)
    (w : ((diagonalRootDatum n).baseChange F).weylGroup)
    (x : F ⊗[ℤ] (ULift.{u} (Fin n) →₀ ℤ)) :
    ((diagonalRootDatum n).baseChange F).toLinearMap
        (dotAction _ (b.baseChange F) w x) (1 ⊗ₜ 1) =
      ((diagonalRootDatum n).baseChange F).toLinearMap x (1 ⊗ₜ 1) :=
  toLinearMap_dotAction_apply_of_mem_corootKer_flip _ _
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

omit [CharZero F] in
/-- A pure tensor `c ⊗ v` is the multiple `c • (1 ⊗ v)`. -/
private theorem tmul_eq_smul_one_tmul (c : F) (v : ULift.{u} (Fin 2) →₀ ℤ) :
    c ⊗ₜ[ℤ] v = c • ((1 : F) ⊗ₜ[ℤ] v) := by
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- **The dot action of the simple reflection of `GL₂`**: `s ⬝ (a, b) = (b - 1, a + 1)`. -/
theorem dotAction_baseChange_diagonalRootBase_one [IsDomain F] [Invertible (2 : F)] (a b : F) :
    dotAction ((diagonalRootDatum.{u} 2).baseChange F) ((diagonalRootBase 1).baseChange F)
        (weylGroup.ofIdx _ (diagonalSimpleRootIndex 1 0))
        (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1) =
      (b - 1) ⊗ₜ Finsupp.single (ULift.up 0) 1 + (a + 1) ⊗ₜ Finsupp.single (ULift.up 1) 1 := by
  rw [dotAction_ofIdx _ _ (by simp), coroot'_baseChange_diagonalSimpleRootIndex_one_zero,
    root_baseChange_diagonalSimpleRootIndex_one_zero, tmul_eq_smul_one_tmul F a,
    tmul_eq_smul_one_tmul F b, tmul_eq_smul_one_tmul F (b - 1), tmul_eq_smul_one_tmul F (a + 1)]
  module

/-- **The simple coroot takes `s ⬝ (a, b)` to `-(a - b) - 2`**, the image of `a - b` under the dot
action `t ↦ -t - 2` of `𝔰𝔩₂`. -/
theorem coroot'_dotAction_baseChange_diagonalRootBase_one [IsDomain F] [Invertible (2 : F)]
    (a b : F) :
    ((diagonalRootDatum.{u} 2).baseChange F).coroot' (diagonalSimpleRootIndex 1 0)
        (dotAction ((diagonalRootDatum.{u} 2).baseChange F) ((diagonalRootBase 1).baseChange F)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 1 0))
          (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1)) =
      -(a - b) - 2 := by
  rw [coroot'_dotAction_ofIdx _ _ (by simp), coroot'_baseChange_diagonalSimpleRootIndex_one_zero]

/-- **The dot translates of the weight `(a, b)` of `GL₂` have central character `a + b`.** -/
theorem toLinearMap_dotAction_baseChange_diagonalRootBase_one_tmul_one [Module.Flat ℤ F]
    [Invertible (2 : F)] (a b : F) (w : ((diagonalRootDatum.{u} 2).baseChange F).weylGroup) :
    ((diagonalRootDatum.{u} 2).baseChange F).toLinearMap
        (dotAction _ ((diagonalRootBase 1).baseChange F) w
          (a ⊗ₜ Finsupp.single (ULift.up 0) 1 + b ⊗ₜ Finsupp.single (ULift.up 1) 1)) (1 ⊗ₜ 1) =
      a + b := by
  rw [toLinearMap_dotAction_apply_tmul_one, toLinearMap_baseChange_diagonalRootDatum_two_tmul_one]

end TauCeti.GeneralLinear
