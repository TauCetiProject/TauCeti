/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Modular-group action on cusps

The standard generators `S` and `T` of the modular group, and their product `T * S`, act on the
projective line `OnePoint K` over a field `K` by Möbius transformations. For `K = ℚ` these
evaluations describe the edges in the Manin-symbol relations.

The center `±1` of `SL(2, ℤ)` acts trivially, so `PSL(2, ℤ)` acts on the cusps `ℙ¹(ℚ)`, through
`PGL(2, ℚ)` (`TauCeti.instMulActionPSLIntOnePointRat`); the class of `g ∈ SL(2, ℤ)` acts as `g`
(`TauCeti.ModularGroup.pslMk_smul_onePoint`). The stabilizer of `∞` is `⟨T⟩`
(`TauCeti.ModularGroup.stabilizer_infty`): an integral matrix fixing `∞` has lower-left entry `0`,
so it is `±Tⁿ` (`TauCeti.ModularGroup.exists_coe_eq_T_zpow_of_c_eq_zero`). So two elements of
`PSL(2, ℤ)` send `∞` to the same cusp exactly when they differ by a power of `T` on the right
(`TauCeti.ModularGroup.smul_infty_eq_smul_infty_iff`). In `SL(2, ℤ)` the same holds
up to sign (`TauCeti.ModularGroup.mapGL_smul_infty_eq_mapGL_smul_infty_iff`), so the matrices of
`SL(2, ℤ)` that fix the cusp `γ • ∞` are the `γ (±T ^ b) γ⁻¹`
(`TauCeti.ModularGroup.mapGL_smul_mapGL_smul_infty_eq_self_iff`).
-/

public section

open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ModularGroup OnePoint
open scoped MatrixGroups

namespace TauCeti

variable {K : Type*} [Field K] [DecidableEq K]

/-- `S` sends `∞` to `0` under the Möbius action. -/
@[simp]
theorem mapGL_S_smul_infty : mapGL K S • (∞ : OnePoint K) = (0 : K) := by
  simp [smul_infty_eq_ite]

/-- `S` sends `0` to `∞` under the Möbius action. -/
@[simp]
theorem mapGL_S_smul_zero : mapGL K S • ((0 : K) : OnePoint K) = ∞ := by
  simp [smul_some_eq_ite]

/-- `T` fixes `∞` under the Möbius action. -/
@[simp]
theorem mapGL_T_smul_infty : mapGL K T • (∞ : OnePoint K) = ∞ := by
  simp [smul_infty_eq_ite]

/-- `T` translates an affine point by one. -/
@[simp]
theorem mapGL_T_smul_coe (k : K) :
    mapGL K T • (k : OnePoint K) = ((k + 1 : K) : OnePoint K) := by
  simp [smul_some_eq_ite]

/-- `T ^ m` fixes `∞` under the Möbius action. -/
@[simp]
theorem mapGL_T_zpow_smul_infty (m : ℤ) : mapGL K T ^ m • (∞ : OnePoint K) = ∞ := by
  rw [← map_zpow]
  simp [-map_zpow, smul_infty_eq_ite, coe_T_zpow]

/-- `T ^ m` translates an affine point by `m`. -/
@[simp]
theorem mapGL_T_zpow_smul_coe (m : ℤ) (k : K) :
    mapGL K T ^ m • (k : OnePoint K) = ((k + m : K) : OnePoint K) := by
  rw [← map_zpow]
  simp [-map_zpow, smul_some_eq_ite, coe_T_zpow]

/-- `T * S` sends `∞` to `1`. -/
@[simp]
theorem mapGL_T_mul_S_smul_infty :
    (mapGL K T * mapGL K S) • (∞ : OnePoint K) = (1 : K) := by
  simp [mul_smul]

/-- `T * S` sends `0` to `∞`. -/
@[simp]
theorem mapGL_T_mul_S_smul_zero :
    (mapGL K T * mapGL K S) • ((0 : K) : OnePoint K) = ∞ := by
  simp [mul_smul]

/-- `T * S` sends `1` to `0`. -/
@[simp]
theorem mapGL_T_mul_S_smul_one :
    (mapGL K T * mapGL K S) • ((1 : K) : OnePoint K) = (0 : K) := by
  simp [mul_smul, smul_some_eq_ite]

/-- `(T * S)²` sends `∞` to `0`. -/
@[simp]
theorem mapGL_T_mul_S_sq_smul_infty :
    (mapGL K T * mapGL K S) ^ 2 • (∞ : OnePoint K) = (0 : K) := by
  rw [pow_two, mul_smul, mapGL_T_mul_S_smul_infty, mapGL_T_mul_S_smul_one]

/-- `(T * S)²` sends `0` to `1`. -/
@[simp]
theorem mapGL_T_mul_S_sq_smul_zero :
    (mapGL K T * mapGL K S) ^ 2 • ((0 : K) : OnePoint K) = (1 : K) := by
  rw [pow_two, mul_smul, mapGL_T_mul_S_smul_zero, mapGL_T_mul_S_smul_infty]

/-- Two matrices in `SL(2, ℤ)` send `∞` to the same cusp exactly when they differ, up to sign, by a
power of `T` on the right. -/
theorem ModularGroup.mapGL_smul_infty_eq_mapGL_smul_infty_iff [CharZero K] {σ σ' : SL(2, ℤ)} :
    mapGL K σ • (∞ : OnePoint K) = mapGL K σ' • ∞ ↔
      ∃ n : ℤ, σ' = σ * T ^ n ∨ σ' = -(σ * T ^ n) := by
  have hfix (g : SL(2, ℤ)) : mapGL K g • (∞ : OnePoint K) = ∞ ↔ g 1 0 = 0 := by
    simp [smul_infty_eq_self_iff]
  rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul, hfix]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain hT | hT := ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero h
    · exact ⟨_, .inl (inv_mul_eq_iff_eq_mul.mp hT)⟩
    · exact ⟨_, .inr (by rw [← mul_neg]; exact inv_mul_eq_iff_eq_mul.mp hT)⟩
  · rintro ⟨n, rfl | rfl⟩ <;> simp [← mul_neg, coe_T_zpow]

/-- **The stabilizer in `SL(2, ℤ)` of the cusp `γ • ∞`.** A matrix `h` of `SL(2, ℤ)` fixes `γ • ∞`
exactly when `γ⁻¹ * h * γ` fixes `∞`, that is, when `h = γ (±T ^ b) γ⁻¹` for some integer `b`. -/
theorem ModularGroup.mapGL_smul_mapGL_smul_infty_eq_self_iff [CharZero K] {γ h : SL(2, ℤ)} :
    mapGL K h • mapGL K γ • (∞ : OnePoint K) = mapGL K γ • ∞ ↔
      ∃ b : ℤ, h = γ * T ^ b * γ⁻¹ ∨ h = γ * -T ^ b * γ⁻¹ := by
  rw [← mul_smul, ← map_mul, eq_comm, ModularGroup.mapGL_smul_infty_eq_mapGL_smul_infty_iff]
  simp only [eq_mul_inv_iff_mul_eq, mul_neg]

section PSL

/-- `PSL(2, ℤ)` acts on the cusps `ℙ¹(ℚ)` by Möbius transformations: through `SL(2, ℤ) → GL(2, ℚ)`
and the action of `PGL(2, ℚ)`, which does not see the center `±1` of `SL(2, ℤ)`. -/
noncomputable instance instMulActionPSLIntOnePointRat : MulAction PSL(2, ℤ) (OnePoint ℚ) :=
  MulAction.compHom _ <| QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    (Matrix.ProjGenLinGroup.mk.comp (mapGL ℚ)) fun g hg ↦ by
      rcases mem_center_iff_eq_one_or_eq_neg_one.1 hg with rfl | rfl
      · simp
      · exact Matrix.ProjGenLinGroup.mk_eq_one.2
          (Subgroup.mem_center_iff.2 fun h ↦ by simp)

/-- The class of `g ∈ SL(2, ℤ)` in `PSL(2, ℤ)` acts on `ℙ¹(ℚ)` as `g` does. -/
@[simp]
theorem ModularGroup.pslMk_smul_onePoint (g : SL(2, ℤ)) (c : OnePoint ℚ) :
    (g : PSL(2, ℤ)) • c = mapGL ℚ g • c := by
  rw [instMulActionPSLIntOnePointRat, MulAction.compHom_smul_def, QuotientGroup.lift_mk,
    MonoidHom.comp_apply, OnePoint.pglMk_smul]

/-- **The stabilizer of the cusp `∞` in `PSL(2, ℤ)` is `⟨T⟩`.** -/
theorem ModularGroup.stabilizer_infty :
    MulAction.stabilizer PSL(2, ℤ) (∞ : OnePoint ℚ) = Subgroup.zpowers (T : PSL(2, ℤ)) := by
  ext g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have hc : mapGL ℚ g • (∞ : OnePoint ℚ) = ∞ ↔ g 1 0 = 0 := by
    simp [smul_infty_eq_self_iff]
  rw [MulAction.mem_stabilizer_iff, ModularGroup.pslMk_smul_onePoint, hc,
    Subgroup.mem_zpowers_iff]
  refine ⟨fun hc ↦ (ModularGroup.exists_coe_eq_T_zpow_of_c_eq_zero hc).imp fun _ ↦ Eq.symm,
    fun ⟨n, hn⟩ ↦ ?_⟩
  rw [← QuotientGroup.mk_zpow, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hn
  rcases hn with h | h
  · rw [h, ModularGroup.coe_T_zpow]
    simp
  · rw [h, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
    simp

/-- Two elements of `PSL(2, ℤ)` send `∞` to the same cusp exactly when they differ by a power of
`T` on the right. -/
theorem ModularGroup.smul_infty_eq_smul_infty_iff {a b : PSL(2, ℤ)} :
    a • (∞ : OnePoint ℚ) = b • ∞ ↔ ∃ n : ℤ, b = a * (T : PSL(2, ℤ)) ^ n := by
  rw [eq_comm (a := a • (∞ : OnePoint ℚ)), ← inv_smul_eq_iff, ← mul_smul,
    ← MulAction.mem_stabilizer_iff, ModularGroup.stabilizer_infty, Subgroup.mem_zpowers_iff]
  exact exists_congr fun n ↦ by rw [eq_inv_mul_iff_mul_eq, eq_comm]

end PSL

end TauCeti
