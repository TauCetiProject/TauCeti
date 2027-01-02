/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Reindexing the archimedean and finite-adelic unitary groups

The archimedean unitary group `G_∞(s)` of a sign vector `s` on `ι` is reindexed along any bijection
`e : ι ≃ κ` (`TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`), as a topological group, and
reindexing commutes with reading the components through a CM type. The finite-adelic unitary group
`G_f(ι)` is likewise reindexed as a topological group
(`TauCeti.finiteAdelicUnitaryGroup.reindexEquiv`), and the integral points are preserved.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`: `G_∞(s) ≃ₜ* G_∞(t)` reindexing the matrices
  along `e : ι ≃ κ` with `s ∘ e.symm = t`.
* `TauCeti.finiteAdelicUnitaryGroup.reindexEquiv`: `G_f(ι) ≃ₜ* G_f(κ)` reindexing the matrices
  along `e : ι ≃ κ`.

## Main results

* `TauCeti.CMType.unitaryAt_reindexEquiv`: reindexing commutes with reading components.
* `TauCeti.finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff`: reindexing
  preserves membership in `integralAdelicUnitaryGroup`, and so does its inverse
  (`TauCeti.finiteAdelicUnitaryGroup.reindexEquiv_symm_mem_integralAdelicUnitaryGroup_iff`).
* `TauCeti.finiteAdelicUnitaryGroup.inv_reindexEquiv_sumHom_submatrix_inl`,
  `TauCeti.finiteAdelicUnitaryGroup.inv_reindexEquiv_sumHom_submatrix_inr`: the `inl`- and
  `inr`-columns of the inverse of a reindexed block-diagonal point `diag(h, h')`.

## Attribution

The archimedean construction uses `TauCeti.infiniteAdelicUnitaryGroup.reindexGL_mem_iff` (in
`UnitaryGroup/OrthogonalSum.lean`, beside its adelic version), follows
`TauCeti.adelicUnitaryGroup.reindexGL_mem_iff` and
`TauCeti.adelicUnitaryGroup.reindexEquiv`, the reindexing of the whole adelic unitary group, and
restricts `Matrix.GeneralLinearGroup.reindexContinuousMulEquiv` as
`Matrix.unitaryGroupOf.reindexContinuousMulEquiv` does; the finite-adelic one restricts the same
map, using `Equiv.map_reindexGL_unitarySubgroup`. Both are adapted from `New.G.reindex` of
`src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the reindexing is of the whole adelic group; here it is of the archimedean
and the finite-adelic group separately, as topological groups.
-/

public section

open IsDedekindDomain Matrix NumberField

namespace TauCeti

namespace infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (E) in
/-- The isomorphism of topological groups `G_∞(s) ≃ₜ* G_∞(t)` reindexing the matrices along
`e : ι ≃ κ`, for signs with `s ∘ e.symm = t`: the restriction of
`Matrix.GeneralLinearGroup.reindexContinuousMulEquiv`. -/
noncomputable def reindexEquiv (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E t :=
  (GeneralLinearGroup.reindexContinuousMulEquiv (InfiniteAdeleRing E) e).ofSubgroups _ _ <| by
    ext g
    have hsymm : (GeneralLinearGroup.reindexContinuousMulEquiv _ e).toMulEquiv.symm g =
        e.symm.reindexGL _ g := by
      rw [MulEquiv.symm_apply_eq, ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.coe_toMulEquiv,
        GeneralLinearGroup.coe_reindexContinuousMulEquiv, Equiv.reindexGL_apply_symm_reindexGL]
    rw [Subgroup.mem_map_equiv, hsymm, ← reindexGL_mem_iff e h,
      Equiv.reindexGL_apply_symm_reindexGL]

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
    GeneralLinearGroup.symm_reindexContinuousMulEquiv,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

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

namespace finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (E) in
/-- The isomorphism of topological groups `G_f(ι) ≃ₜ* G_f(κ)` reindexing the matrices along
`e : ι ≃ κ`: the restriction of `Matrix.GeneralLinearGroup.reindexContinuousMulEquiv`. -/
noncomputable def reindexEquiv (e : ι ≃ κ) :
    finiteAdelicUnitaryGroup E ι ≃ₜ* finiteAdelicUnitaryGroup E κ :=
  (GeneralLinearGroup.reindexContinuousMulEquiv (FiniteAdeleRing (𝓞 E) E) e).ofSubgroups _ _ <| by
    refine Eq.trans ?_ (Equiv.map_reindexGL_unitarySubgroup e _)
    exact congrArg (Subgroup.map · _) (MonoidHom.ext fun g ↦
      congrFun (GeneralLinearGroup.coe_reindexContinuousMulEquiv e) g)

/-- `reindexEquiv E e` reindexes the matrix along `e`. -/
@[simp]
theorem coe_reindexEquiv (e : ι ≃ κ) (g : finiteAdelicUnitaryGroup E ι) :
    (reindexEquiv E e g : GL κ (FiniteAdeleRing (𝓞 E) E)) = e.reindexGL _ g := by
  rw [reindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_apply,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

/-- The inverse of `reindexEquiv E e` reindexes the matrix along `e.symm`. -/
@[simp]
theorem coe_reindexEquiv_symm (e : ι ≃ κ) (g : finiteAdelicUnitaryGroup E κ) :
    ((reindexEquiv E e).symm g : GL ι (FiniteAdeleRing (𝓞 E) E)) = e.symm.reindexGL _ g := by
  rw [reindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_symm_apply,
    GeneralLinearGroup.symm_reindexContinuousMulEquiv,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

/-- Reindexing along `e : ι ≃ κ` preserves membership in `integralAdelicUnitaryGroup`. -/
@[simp]
theorem reindexEquiv_mem_integralAdelicUnitaryGroup_iff (e : ι ≃ κ)
    {g : finiteAdelicUnitaryGroup E ι} :
    reindexEquiv E e g ∈ integralAdelicUnitaryGroup E κ ↔
      g ∈ integralAdelicUnitaryGroup E ι := by
  simp only [mem_integralAdelicUnitaryGroup_iff, coe_reindexEquiv, Equiv.coe_reindexGL,
    submatrix_apply]
  exact ⟨fun h i j ↦ by simpa using h (e i) (e j), fun h i j ↦ h (e.symm i) (e.symm j)⟩

/-- The inverse of reindexing along `e : ι ≃ κ` preserves membership in
`integralAdelicUnitaryGroup`. -/
@[simp]
theorem reindexEquiv_symm_mem_integralAdelicUnitaryGroup_iff (e : ι ≃ κ)
    {g : finiteAdelicUnitaryGroup E κ} :
    (reindexEquiv E e).symm g ∈ integralAdelicUnitaryGroup E ι ↔
      g ∈ integralAdelicUnitaryGroup E κ := by
  rw [← reindexEquiv_mem_integralAdelicUnitaryGroup_iff e, ContinuousMulEquiv.apply_symm_apply]

private theorem inv_reindexEquiv_sumHom_val {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (ε : ι₁ ⊕ ι₂ ≃ κ)
    (h : finiteAdelicUnitaryGroup E ι₁) (h' : finiteAdelicUnitaryGroup E ι₂) :
    (reindexEquiv E ε (sumHom E ι₁ ι₂ (h, h')))⁻¹.val.val =
      (Matrix.fromBlocks h⁻¹.val.val 0 0 h'⁻¹.val.val).submatrix ε.symm ε.symm := by
  rw [← map_inv, ← map_inv, Prod.inv_mk, coe_reindexEquiv, Equiv.coe_reindexGL,
    coe_sumHom, coe_fromBlocksGL]

/-- The `inl`-columns of the inverse of a reindexed block-diagonal point `diag(h, h')` are the
`inl`-inclusion times `h⁻¹`. -/
theorem inv_reindexEquiv_sumHom_submatrix_inl {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (ε : ι₁ ⊕ ι₂ ≃ κ)
    (h : finiteAdelicUnitaryGroup E ι₁) (h' : finiteAdelicUnitaryGroup E ι₂) :
    (reindexEquiv E ε (sumHom E ι₁ ι₂ (h, h')))⁻¹.val.val.submatrix id (ε ∘ Sum.inl) =
      (1 : Matrix κ κ (FiniteAdeleRing (𝓞 E) E)).submatrix id (ε ∘ Sum.inl) *
        h⁻¹.val.val := by
  rw [inv_reindexEquiv_sumHom_val]
  ext a b
  obtain ⟨i | j, rfl⟩ := ε.surjective a <;>
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- The `inr`-columns of the inverse of a reindexed block-diagonal point `diag(h, h')` are the
`inr`-inclusion times `h'⁻¹`. -/
theorem inv_reindexEquiv_sumHom_submatrix_inr {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (ε : ι₁ ⊕ ι₂ ≃ κ)
    (h : finiteAdelicUnitaryGroup E ι₁) (h' : finiteAdelicUnitaryGroup E ι₂) :
    (reindexEquiv E ε (sumHom E ι₁ ι₂ (h, h')))⁻¹.val.val.submatrix id (ε ∘ Sum.inr) =
      (1 : Matrix κ κ (FiniteAdeleRing (𝓞 E) E)).submatrix id (ε ∘ Sum.inr) *
        h'⁻¹.val.val := by
  rw [inv_reindexEquiv_sumHom_val]
  ext a b
  obtain ⟨i | j, rfl⟩ := ε.surjective a <;>
    simp [Matrix.mul_apply, Matrix.one_apply]

end finiteAdelicUnitaryGroup

end TauCeti
