/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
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
* `Matrix.ProjGenLinGroup.transvectionHom_injective`: the parameter is faithful, so
  `MonoidHom.ofInjective` identifies it with the native range subgroup.
* `Matrix.ProjGenLinGroup.transvectionHom_not_isOfFinOrder`: nonzero parameters have infinite
  order over additively torsion-free coefficient rings.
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
    Multiplicative k →* ProjGenLinGroup n k :=
  mk.comp (TauCeti.transvectionHom hij)

/-- Evaluation of the projective transvection homomorphism. -/
@[simp]
theorem transvectionHom_apply {i j : n} (hij : i ≠ j) (a : Multiplicative k) :
    transvectionHom k hij a = mk (GeneralLinearGroup.transvection i j hij a.toAdd) := by
  simp only [transvectionHom, MonoidHom.comp_apply, TauCeti.transvectionHom_apply,
    TauCeti.transvectionUnit_eq_transvection]

/-- The additive parameter embeds faithfully in the projective general linear group. -/
theorem transvectionHom_injective {i j : n} (hij : i ≠ j) :
    Function.Injective (transvectionHom k hij) := by
  intro a b h
  have hab : a.toAdd = b.toAdd := mk_transvection_injective k hij
    (by simpa only [transvectionHom_apply] using h)
  exact congrArg (Multiplicative.ofAdd : k → Multiplicative k) hab

/-- A nonzero transvection is not of finite order over an additively torsion-free coefficient
ring. -/
theorem transvectionHom_not_isOfFinOrder [IsAddTorsionFree k] {i j : n}
    (hij : i ≠ j) (a : Multiplicative k) (ha : a.toAdd ≠ 0) :
    ¬ IsOfFinOrder (transvectionHom k hij a) :=
  (transvectionHom_injective k hij).isOfFinOrder_iff.not.mpr
    ((isOfFinOrder_iff_eq_one a).not.mpr (by
      intro h
      exact ha (congrArg Multiplicative.toAdd h)))

/-- A nonzero transvection has distinct natural powers over an additively torsion-free coefficient
ring. -/
theorem transvectionHom_pow_injective [IsAddTorsionFree k] {i j : n} (hij : i ≠ j)
    (a : Multiplicative k) (ha : a.toAdd ≠ 0) :
    Function.Injective (fun m : ℕ => transvectionHom k hij a ^ m) :=
  injective_pow_iff_not_isOfFinOrder.mpr (transvectionHom_not_isOfFinOrder k hij a ha)

end Matrix.ProjGenLinGroup
