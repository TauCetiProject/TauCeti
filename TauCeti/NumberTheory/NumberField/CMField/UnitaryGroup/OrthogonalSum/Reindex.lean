/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Reindexing the archimedean unitary group

The archimedean unitary group `G_∞(s)` of a sign vector `s` on `ι` is reindexed along any bijection
`e : ι ≃ κ` (`TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`), as a topological group, and
reindexing commutes with reading the components through a CM type.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`: `G_∞(s) ≃ₜ* G_∞(t)` reindexing the matrices
  along `e : ι ≃ κ` with `s ∘ e.symm = t`.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.reindexGL_mem_iff`: membership after reindexing.
* `TauCeti.CMType.unitaryAt_reindexEquiv`: reindexing commutes with reading components.

## Attribution

The construction follows `TauCeti.adelicUnitaryGroup.reindexGL_mem_iff` and
`TauCeti.adelicUnitaryGroup.reindexEquiv`, the reindexing of the whole adelic unitary group, and
restricts `Matrix.GeneralLinearGroup.reindexContinuousMulEquiv` as
`Matrix.unitaryGroupOf.reindexContinuousMulEquiv` does. It is adapted from `New.G.reindex` of
`src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the reindexing is of the whole adelic group; here it is of the archimedean
group, as a topological group.
-/

public section

open Matrix NumberField

namespace TauCeti

namespace infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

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

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The inverse of reindexing invertible matrices along `e` reindexes along `e.symm`. -/
private theorem reindexContinuousMulEquiv_symm_apply (e : ι ≃ κ) (g : GL κ (InfiniteAdeleRing E)) :
    (GeneralLinearGroup.reindexContinuousMulEquiv (InfiniteAdeleRing E) e).symm g =
      e.symm.reindexGL _ g := by
  rw [ContinuousMulEquiv.symm_apply_eq, GeneralLinearGroup.coe_reindexContinuousMulEquiv]
  ext i j
  simp

variable (E) in
/-- The isomorphism of topological groups `G_∞(s) ≃ₜ* G_∞(t)` reindexing the matrices along
`e : ι ≃ κ`, for signs with `s ∘ e.symm = t`: the restriction of
`Matrix.GeneralLinearGroup.reindexContinuousMulEquiv`. -/
noncomputable def reindexEquiv (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E t :=
  (GeneralLinearGroup.reindexContinuousMulEquiv (InfiniteAdeleRing E) e).ofSubgroups _ _ <| by
    ext g
    rw [Subgroup.mem_map_equiv, ← reindexGL_mem_iff e h]
    rw [show (GeneralLinearGroup.reindexContinuousMulEquiv _ e).toMulEquiv.symm g =
        e.symm.reindexGL _ g from reindexContinuousMulEquiv_symm_apply e g]
    rw [show e.reindexGL _ (e.symm.reindexGL _ g) = g from Units.ext (by ext; simp)]

/-- `reindexEquiv E e h` reindexes the matrix along `e`. -/
@[simp]
theorem coe_reindexEquiv (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : infiniteAdelicUnitaryGroup E s) :
    (reindexEquiv E e h g : GL κ (InfiniteAdeleRing E)) = e.reindexGL _ g := by
  rw [reindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_apply,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

/-- The inverse of `reindexEquiv E e h` reindexes the matrix along `e.symm`. -/
@[simp]
theorem coe_reindexEquiv_symm (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : infiniteAdelicUnitaryGroup E t) :
    ((reindexEquiv E e h).symm g : GL ι (InfiniteAdeleRing E)) = e.symm.reindexGL _ g := by
  rw [reindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_symm_apply,
    reindexContinuousMulEquiv_symm_apply]

end infiniteAdelicUnitaryGroup

/-- Reindexing a point of `G_∞(s)` along `e` reindexes each of its components read through the
CM type. -/
theorem CMType.unitaryAt_reindexEquiv {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E]
    [IsCMField E] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CMType E) (w : InfinitePlace E) (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ}
    (h : s ∘ e.symm = t) (g : infiniteAdelicUnitaryGroup E s) :
    (Φ.unitaryAt w t (infiniteAdelicUnitaryGroup.reindexEquiv E e h g) : GL κ ℂ) =
      e.reindexGL ℂ (Φ.unitaryAt w s g : GL ι ℂ) :=
  Units.ext <| by
    rw [Equiv.coe_reindexGL, coe_unitaryAt, coe_unitaryAt,
      infiniteAdelicUnitaryGroup.coe_reindexEquiv, Equiv.coe_reindexGL, submatrix_map]

end TauCeti
