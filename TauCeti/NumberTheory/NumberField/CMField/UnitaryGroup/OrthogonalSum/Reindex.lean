/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Reindexing the archimedean and finite adelic unitary groups

The archimedean unitary group `G_∞(s)` of a sign vector `s` on `ι` is reindexed along any bijection
`e : ι ≃ κ` (`TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`), as a topological group, and
reindexing commutes with reading the components through a CM type. Likewise, the finite adelic
unitary group `G_f(ι)` is reindexed along `e : ι ≃ κ`
(`TauCeti.finiteAdelicUnitaryGroup.reindexEquiv`) as a topological group, preserving the integral
subgroup `K₀`.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.reindexEquiv`: `G_∞(s) ≃ₜ* G_∞(t)` reindexing the matrices
  along `e : ι ≃ κ` with `s ∘ e.symm = t`.
* `TauCeti.finiteAdelicUnitaryGroup.reindexEquiv`: `G_f(ι) ≃ₜ* G_f(κ)` reindexing the matrices
  along `e : ι ≃ κ`.

## Main results

* `TauCeti.CMType.unitaryAt_reindexEquiv`: reindexing commutes with reading components.
* `TauCeti.finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff`: reindexing
  preserves the integral subgroup `K₀`.
* `TauCeti.adelicUnitaryGroup.infinitePart_reindexEquivOfEq`,
  `TauCeti.adelicUnitaryGroup.finitePart_reindexEquivOfEq`,
  `TauCeti.adelicUnitaryGroup.reindexEquivOfEq_ofFinite`: reindexing the full adelic unitary group
  commutes with `infinitePart`, `finitePart`, and `ofFinite`.

## Attribution

The construction uses `TauCeti.infiniteAdelicUnitaryGroup.reindexGL_mem_iff` (in
`UnitaryGroup/OrthogonalSum.lean`, beside its adelic version), follows
`TauCeti.adelicUnitaryGroup.reindexGL_mem_iff` and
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
open scoped NumberField.AdeleRing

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

namespace finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (E) in
/-- The isomorphism of topological groups `G_f(ι) ≃ₜ* G_f(κ)` reindexing the matrices along
`e : ι ≃ κ`: the restriction of `Matrix.GeneralLinearGroup.reindexContinuousMulEquiv`. -/
noncomputable def reindexEquiv (e : ι ≃ κ) :
    finiteAdelicUnitaryGroup E ι ≃ₜ* finiteAdelicUnitaryGroup E κ :=
  (GeneralLinearGroup.reindexContinuousMulEquiv 𝔸ᶠ[E] e).ofSubgroups _ _ <| by
    ext g
    have hsymm : (GeneralLinearGroup.reindexContinuousMulEquiv 𝔸ᶠ[E] e).toMulEquiv.symm g =
        e.symm.reindexGL 𝔸ᶠ[E] g := by
      rw [MulEquiv.symm_apply_eq, ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.coe_toMulEquiv,
        GeneralLinearGroup.coe_reindexContinuousMulEquiv, Equiv.reindexGL_apply_symm_reindexGL]
    rw [Subgroup.mem_map_equiv, hsymm, finiteAdelicUnitaryGroup, finiteAdelicUnitaryGroup,
      ← Equiv.map_reindexGL_unitarySubgroup e, Equiv.mem_map_reindexGL_iff]

/-- `reindexEquiv E e` reindexes the matrix along `e`. -/
@[simp]
theorem coe_reindexEquiv (e : ι ≃ κ) (g : finiteAdelicUnitaryGroup E ι) :
    (reindexEquiv E e g : GL κ 𝔸ᶠ[E]) = e.reindexGL 𝔸ᶠ[E] g := by
  rw [reindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_apply,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

/-- The inverse of `reindexEquiv E e` reindexes the matrix along `e.symm`. -/
@[simp]
theorem coe_reindexEquiv_symm (e : ι ≃ κ) (g : finiteAdelicUnitaryGroup E κ) :
    ((reindexEquiv E e).symm g : GL ι 𝔸ᶠ[E]) = e.symm.reindexGL 𝔸ᶠ[E] g := by
  rw [reindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_symm_apply,
    GeneralLinearGroup.symm_reindexContinuousMulEquiv,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

/-- The inverse of `reindexEquiv E e` is `reindexEquiv E e.symm`. -/
theorem reindexEquiv_symm (e : ι ≃ κ) :
    (reindexEquiv E e).symm = reindexEquiv E e.symm := by
  ext g : 2
  simp

/-- Reindexing preserves the integral subgroup `K₀`. -/
@[simp]
theorem reindexEquiv_mem_integralAdelicUnitaryGroup_iff (e : ι ≃ κ)
    {g : finiteAdelicUnitaryGroup E ι} :
    reindexEquiv E e g ∈ integralAdelicUnitaryGroup E κ ↔
      g ∈ integralAdelicUnitaryGroup E ι := by
  simp only [mem_integralAdelicUnitaryGroup_iff, coe_reindexEquiv, Equiv.coe_reindexGL,
    Matrix.submatrix_apply]
  exact ⟨fun h i j ↦ by simpa using h (e i) (e j), fun h i j ↦ h (e.symm i) (e.symm j)⟩

end finiteAdelicUnitaryGroup

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reindexing an adelic unitary matrix commutes with taking its archimedean part. -/
@[simp]
theorem infinitePart_reindexEquivOfEq (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : adelicUnitaryGroup E s) :
    infinitePart E t (reindexEquivOfEq E e h g) =
      infiniteAdelicUnitaryGroup.reindexEquiv E e h (infinitePart E s g) := by
  apply Subtype.ext
  simp [coe_infinitePart]

/-- Reindexing an adelic unitary matrix commutes with taking its finite part. -/
@[simp]
theorem finitePart_reindexEquivOfEq (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : adelicUnitaryGroup E s) :
    finitePart E t (reindexEquivOfEq E e h g) =
      finiteAdelicUnitaryGroup.reindexEquiv E e (finitePart E s g) := by
  apply Subtype.ext
  simp [coe_finitePart]

/-- Reindexing an embedded finite adelic unitary matrix reindexes the finite adelic matrix. -/
@[simp]
theorem reindexEquivOfEq_ofFinite (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : finiteAdelicUnitaryGroup E ι) :
    reindexEquivOfEq E e h (ofFinite E s g) =
      ofFinite E t (finiteAdelicUnitaryGroup.reindexEquiv E e g) := by
  apply Subtype.ext
  ext <;> simp [coe_ofFinite]

end adelicUnitaryGroup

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
