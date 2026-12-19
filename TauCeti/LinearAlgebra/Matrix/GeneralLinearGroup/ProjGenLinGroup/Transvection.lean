/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Transvections in `PGL`

For indices `i ≠ j`, the transvections `1 + a E_{ij}`, Mathlib's
`Matrix.GeneralLinearGroup.transvection i j`, have pairwise distinct classes in `PGL_n(k)` over
every commutative ring `k`: if a unit scalar multiple of one of them is another, the `(i, i)`
entry shows that the scalar is `1`, and then the `(i, j)` entries agree. So
`a ↦ [1 + a E_{ij}]` is an injective map from `k` to `PGL_n(k)`; for `n = 2` these are the
classes of `[[1, a], [0, 1]]`.

## Main results

* `Matrix.ProjGenLinGroup.mk_transvection_injective`: distinct transvections have distinct classes.
* `Matrix.ProjGenLinGroup.transvectionHom`: the additive parameter as a projective homomorphism.
* `Matrix.ProjGenLinGroup.transvectionEquivRange`: equivalence with its native range subgroup.
* `Matrix.ProjGenLinGroup.transvectionHom_not_isOfFinOrder`: nonzero parameters have infinite
  order over characteristic-zero domains.
-/

public section

namespace Matrix.ProjGenLinGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (k : Type*) [CommRing k]

/-- For `i ≠ j`, distinct transvections `1 + a E_{ij}` have distinct classes in `PGL_n(k)`. -/
theorem mk_transvection_injective {i j : n} (hij : i ≠ j) :
    Function.Injective fun a : k ↦ mk (GeneralLinearGroup.transvection i j hij a) := by
  intro a b h
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.1 h
  have hii := congr((($hu : GL n k) : Matrix n n k) i i)
  have hij' := congr((($hu : GL n k) : Matrix n n k) i j)
  simp [GeneralLinearGroup.scalar, Matrix.transvection, hij, hij.symm,
    Matrix.single] at hii hij'
  simpa [hii] using hij'

/-- The additive one-parameter transvection subgroup in the native projective general linear
group. -/
@[expose] def transvectionHom {i j : n} (hij : i ≠ j) :
    Multiplicative k →* ProjGenLinGroup n k where
  toFun a := mk (GeneralLinearGroup.transvection i j hij a.toAdd)
  map_one' := by
    have h : GeneralLinearGroup.transvection i j hij (0 : k) = 1 :=
      Units.ext (Matrix.transvection_zero i j)
    exact congrArg mk h
  map_mul' a b := by
    have h : GeneralLinearGroup.transvection i j hij (a.toAdd + b.toAdd) =
        GeneralLinearGroup.transvection i j hij a.toAdd *
          GeneralLinearGroup.transvection i j hij b.toAdd :=
      Units.ext (Matrix.transvection_mul_transvection_same i j hij a.toAdd b.toAdd).symm
    exact (congrArg mk h).trans (map_mul mk _ _)

/-- Evaluation of the projective transvection homomorphism. -/
@[simp]
theorem transvectionHom_apply {i j : n} (hij : i ≠ j) (a : Multiplicative k) :
    transvectionHom k hij a = mk (GeneralLinearGroup.transvection i j hij a.toAdd) := rfl

/-- The native range subgroup is equivalent to the additive group of the coefficient ring. -/
@[expose] noncomputable def transvectionEquivRange {i j : n} (hij : i ≠ j) :
    Multiplicative k ≃* (transvectionHom k hij).range :=
  MulEquiv.ofBijective (transvectionHom k hij).rangeRestrict ⟨by
    intro a b h
    exact congrArg Multiplicative.ofAdd (mk_transvection_injective k hij
      (congrArg Subtype.val h)), by
    rintro ⟨x, a, rfl⟩
    exact ⟨a, rfl⟩⟩

/-- Range equivalence evaluates to the same projective transvection. -/
@[simp]
theorem transvectionEquivRange_apply {i j : n} (hij : i ≠ j) (a : Multiplicative k) :
    ↑(transvectionEquivRange k hij a) = transvectionHom k hij a := rfl

/-- A nonzero transvection has distinct natural powers over a characteristic-zero domain. -/
theorem transvectionHom_pow_injective [IsDomain k] [CharZero k] {i j : n} (hij : i ≠ j)
    (a : Multiplicative k) (ha : a.toAdd ≠ 0) :
    Function.Injective (fun m : ℕ => transvectionHom k hij a ^ m) := by
  intro m r h
  have hs : m • a.toAdd = r • a.toAdd := mk_transvection_injective k hij
    (show transvectionHom k hij (a ^ m) = transvectionHom k hij (a ^ r) from by
      simpa only [map_pow] using h)
  rw [nsmul_eq_mul, nsmul_eq_mul] at hs
  exact Nat.cast_injective (mul_right_cancel₀ ha hs)

/-- A nonzero transvection is not of finite order over a characteristic-zero domain. -/
theorem transvectionHom_not_isOfFinOrder [IsDomain k] [CharZero k] {i j : n}
    (hij : i ≠ j) (a : Multiplicative k) (ha : a.toAdd ≠ 0) :
    ¬ IsOfFinOrder (transvectionHom k hij a) :=
  not_isOfFinOrder_of_injective_pow (transvectionHom_pow_injective k hij a ha)

end Matrix.ProjGenLinGroup
