/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Reindexing the archimedean unitary group, and its block successor

The archimedean unitary group `G_∞(s)` of a sign vector `s` on `ι` is reindexed along any bijection
`e : ι ≃ κ` (`TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`), as a topological group, and
reindexing commutes with reading the components through a CM type. Along the bijection
`TauCeti.finSumUnitEquiv n : Fin n ⊕ Unit ≃ Fin (n + 1)`, which keeps the first `n` indices and
sends the extra index to the last one, the group of the orthogonal sum of `n` and one definite line
becomes `U(n + 1)^Φ` (`TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`), and the block diagonal
point `diag(z, 1)` becomes the block inclusion `TauCeti.glBlockSucc` of `z`.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`: `G_∞(s) ≃ₜ* G_∞(t)` reindexing the matrices
  along `e : ι ≃ κ` with `s ∘ e.symm = t`.
* `TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`: `G_∞(1 ⊕ 1) ≃ₜ* G_∞(1)` from
  `Fin n ⊕ Unit` to `Fin (n + 1)`.

## Main results

* `TauCeti.CMType.unitaryAt_reindexEquiv`: reindexing commutes with reading components.
* `TauCeti.infiniteAdelicUnitaryGroup.coe_blockSuccEquiv_sumHom`: `diag(z, 1)` becomes
  `glBlockSucc z`.
* `TauCeti.CMType.unitaryAt_blockSuccEquiv_sumHom`: the same for the components read through a CM
  type.

## Attribution

Adapted from `New.G.reindex` and the block embedding `New.G.blockEmb` (a sum followed by a
reindexing) of `src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the reindexing is of the whole adelic group; here it is of the archimedean
group, as a topological group.
-/

public section

open Matrix NumberField

namespace TauCeti

/-! ### Reindexing the archimedean unitary group -/

namespace infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reindexing an invertible matrix along `e : ι ≃ κ` gives a point of `G_∞(t)` exactly when the
matrix lies in `G_∞(s)`, for signs with `s ∘ e.symm = t`. -/
theorem reindexGL_mem_iff (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    {g : GL ι (InfiniteAdeleRing E)} :
    e.reindexGL _ g ∈ infiniteAdelicUnitaryGroup E t ↔ g ∈ infiniteAdelicUnitaryGroup E s := by
  subst h
  have hs : (diagonal fun i ↦ (((s ∘ e.symm) i : ℤ) : InfiniteAdeleRing E)) =
      reindex e e (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) := by
    simp only [reindex_apply, submatrix_diagonal_equiv, Function.comp_def]
  rw [infiniteAdelicUnitaryGroup, infiniteAdelicUnitaryGroup, hs,
    Equiv.reindexGL_mem_unitaryGroupOf_iff]

variable (E) in
/-- The isomorphism of topological groups `G_∞(s) ≃ₜ* G_∞(t)` reindexing the matrices along
`e : ι ≃ κ`, for signs with `s ∘ e.symm = t`; its inverse reindexes along `e.symm`. -/
noncomputable def reindexEquiv (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E t where
  toMulEquiv := MonoidHom.toMulEquiv
    (((e.reindexGL (InfiniteAdeleRing E)).toMonoidHom.comp
      (infiniteAdelicUnitaryGroup E s).subtype).codRestrict _
        fun g ↦ (reindexGL_mem_iff e h).2 g.property)
    (((e.symm.reindexGL (InfiniteAdeleRing E)).toMonoidHom.comp
      (infiniteAdelicUnitaryGroup E t).subtype).codRestrict _
        fun g ↦ (reindexGL_mem_iff e h).1 (by simp))
    (MonoidHom.ext fun g ↦ Subtype.ext (by simp))
    (MonoidHom.ext fun g ↦ Subtype.ext (by simp))
  continuous_toFun := (Equiv.continuous_reindexGL.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (Equiv.continuous_reindexGL.comp continuous_subtypeVal).subtype_mk _

/-- `reindexEquiv E e h` reindexes the matrix along `e`. -/
@[simp]
theorem coe_reindexEquiv (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : infiniteAdelicUnitaryGroup E s) :
    (reindexEquiv E e h g : GL κ (InfiniteAdeleRing E)) = e.reindexGL _ g :=
  (rfl)

/-- The inverse of `reindexEquiv E e h` reindexes the matrix along `e.symm`. -/
@[simp]
theorem coe_reindexEquiv_symm (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : infiniteAdelicUnitaryGroup E t) :
    ((reindexEquiv E e h).symm g : GL ι (InfiniteAdeleRing E)) = e.symm.reindexGL _ g :=
  (rfl)

end infiniteAdelicUnitaryGroup

/-- Reindexing a point of `G_∞(s)` along `e` reindexes each of its components read through the
CM type. -/
theorem CMType.unitaryAt_reindexEquiv {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Φ : CMType E)
    (w : InfinitePlace E) (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : infiniteAdelicUnitaryGroup E s) :
    (Φ.unitaryAt w t (infiniteAdelicUnitaryGroup.reindexEquiv E e h g) : GL κ ℂ) =
      e.reindexGL ℂ (Φ.unitaryAt w s g : GL ι ℂ) :=
  Units.ext <| by
    rw [Equiv.coe_reindexGL, coe_unitaryAt, coe_unitaryAt,
      infiniteAdelicUnitaryGroup.coe_reindexEquiv, Equiv.coe_reindexGL, submatrix_map]


/-! ### The block successor -/

namespace infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The signs `1 ⊕ 1` on `Fin n ⊕ Unit`, reindexed along `finSumUnitEquiv n`, are the signs `1`. -/
theorem sumElim_one_comp_finSumUnitEquiv_symm (n : ℕ) :
    Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ) ∘ (finSumUnitEquiv n).symm = 1 := by
  rw [Sum.elim_one_one, Pi.one_comp]

variable (E) in
/-- The isomorphism of topological groups `G_∞(1 ⊕ 1) ≃ₜ* G_∞(1)` from the group of the orthogonal
sum of `n` and one definite line to `U(n + 1)^Φ`, reindexing along `finSumUnitEquiv n`. -/
noncomputable def blockSuccEquiv (n : ℕ) :
    infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ)) ≃ₜ*
      infiniteAdelicUnitaryGroup E (1 : Fin (n + 1) → ℤˣ) :=
  reindexEquiv E (finSumUnitEquiv n) (sumElim_one_comp_finSumUnitEquiv_symm n)

/-- `blockSuccEquiv E n` reindexes the matrix along `finSumUnitEquiv n`. -/
theorem coe_blockSuccEquiv (n : ℕ)
    (g : infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ))) :
    (blockSuccEquiv E n g : GL (Fin (n + 1)) (InfiniteAdeleRing E)) =
      (finSumUnitEquiv n).reindexGL _ g :=
  (rfl)

/-- `blockSuccEquiv E n` sends the block diagonal point `diag(z, 1)` to the block inclusion
`glBlockSucc z`. -/
theorem coe_blockSuccEquiv_sumHom {n : ℕ} (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    (blockSuccEquiv E n (sumHom E 1 1 (z, 1)) : GL (Fin (n + 1)) (InfiniteAdeleRing E)) =
      glBlockSucc _ n (z : GL (Fin n) (InfiniteAdeleRing E)) :=
  Units.ext <| by
    rw [coe_blockSuccEquiv, Equiv.coe_reindexGL, coe_sumHom, coe_fromBlocksGL, coe_glBlockSucc]
    exact submatrix_fromBlocks_finSumUnitEquiv_symm _

end infiniteAdelicUnitaryGroup

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

/-- Read through the CM type, the block diagonal point `diag(z, 1)` of `G_∞(1 ⊕ 1)` has the
components `glBlockSucc` of those of `z` in `U(n + 1)^Φ`. -/
theorem unitaryAt_blockSuccEquiv_sumHom (w : InfinitePlace E) {n : ℕ}
    (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    (Φ.unitaryAt w 1 (infiniteAdelicUnitaryGroup.blockSuccEquiv E n
        (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1))) : GL (Fin (n + 1)) ℂ) =
      glBlockSucc ℂ n (Φ.unitaryAt w 1 z : GL (Fin n) ℂ) :=
  Units.ext <| by
    rw [coe_unitaryAt, infiniteAdelicUnitaryGroup.coe_blockSuccEquiv_sumHom, coe_glBlockSucc,
      coe_glBlockSucc, coe_unitaryAt, map_blockSucc]

end CMType

end TauCeti
