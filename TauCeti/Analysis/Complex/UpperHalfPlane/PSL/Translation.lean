/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.Analysis.Complex.UpperHalfPlane.Extended
public import Mathlib.Algebra.Group.Action.Sum
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.NumberTheory.ModularForms.Cusps
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# Projective translations of the upper half-plane

The projective upper unipotent matrix acts by real translation. This identifies conjugated
parabolic stabilizers with the translations used in cusp coordinates.

## Main results

* `TauCeti.UpperHalfPlane.upperRightHom_smul`: `upperRightHom x` acts as `z ↦ x + z`, the
  `PSL(2, ℝ)` form of Mathlib's `UpperHalfPlane.upperRightHom_smul`.
* `TauCeti.UpperHalfPlane.psl2zToPSL2R_T`: the image of `T` in `PSL(2, ℝ)` is the translation
  `z ↦ z + 1`, and `TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow` that of `T ^ n` the translation
  `z ↦ z + n`.
* `TauCeti.UpperHalfPlane.smul_zpow_smul`: conjugating to a translation turns the action of
  integer powers into translation by integer multiples.
* `TauCeti.UpperHalfPlane.smulDeriv_upperRightHom`: a translation has derivative `1`.
* `TauCeti.UpperHalfPlane.entries_of_coe_eq_upperRightHom`,
  `TauCeti.UpperHalfPlane.denom_of_coe_eq_upperRightHom`: a lift to `SL(2, ℝ)` of a translation
  is `±` the transvection, so its automorphy factor is its lower-right entry `±1`.
* `TauCeti.UpperHalfPlane.coe_eq_upperRightHom_iff`: a matrix of `SL(2, ℝ)` lifts the translation
  by `x` exactly when its image in `GL(2, ℝ)` is `±[1, x; 0, 1]`.
* `TauCeti.UpperHalfPlane.mem_periods_conj_map_mapGL_iff`: the periods, in the sense of Mathlib's
  `Subgroup.periods`, of the conjugate by `s` of the image of `Γ' ≤ SL(2, ℝ)` in `GL(2, ℝ)` are
  the `x` for which the translation by `x` lifts to some `s t s⁻¹` with `t ∈ Γ'`.
* `TauCeti.UpperHalfPlane.toComplex_upperRightHom_smul`: on `ℍ ∪ ∂ℍ` away from `∞`, a
  translation adds its parameter to the complex coordinate.
-/

public section

open Matrix.ProjectiveSpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace TauCeti.UpperHalfPlane

/-- The projective upper unipotent matrix acts by real translation. -/
@[simp]
theorem upperRightHom_smul (x : ℝ) (z : ℍ) : upperRightHom x • z = x +ᵥ z := by
  rw [upperRightHom_apply, pslMk_smul, MulAction.compHom_smul_def,
    Matrix.SpecialLinearGroup.mapGL_transvection_zero_one, Algebra.algebraMap_self_apply,
    _root_.UpperHalfPlane.upperRightHom_smul]

/-- The image of `T` in `PSL(2, ℝ)` is the translation `z ↦ z + 1`. -/
theorem psl2zToPSL2R_T :
    psl2zToPSL2R (_root_.ModularGroup.T : PSL(2, ℤ)) = upperRightHom 1 := by
  rw [psl2zToPSL2R_mk, sl2zToPSL2R_apply, upperRightHom_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [_root_.ModularGroup.coe_T, Matrix.SpecialLinearGroup.transvection_coe]

/-- The image of `T ^ n` in `PSL(2, ℝ)` is the translation `z ↦ z + n`. -/
theorem sl2zToPSL2R_T_zpow (n : ℤ) :
    sl2zToPSL2R (_root_.ModularGroup.T ^ n) = upperRightHom (n : ℝ) := by
  rw [map_zpow, ← psl2zToPSL2R_mk, psl2zToPSL2R_T, ← AddChar.map_zsmul_eq_zpow, zsmul_one]

/-- A transformation conjugating an element to a translation sends its integer-power action
to translation by the corresponding integer multiple. -/
theorem smul_zpow_smul {σ γ : PSL(2, ℝ)} {w : ℝ}
    (h : σ * γ * σ⁻¹ = upperRightHom w) (n : ℤ) (z : ℍ) :
    σ • (γ ^ n • z) = ((n : ℝ) * w) +ᵥ (σ • z) := by
  have hsmul := congrArg (fun g : PSL(2, ℝ) ↦ g • (σ • z))
    (mul_zpow_mul_inv_eq_upperRightHom h n)
  simpa only [mul_smul, inv_smul_smul, upperRightHom_smul] using hsmul

/-- The derivative of a translation is `1`. -/
theorem smulDeriv_upperRightHom (x : ℝ) (z : ℍ) : smulDeriv (upperRightHom x) z = 1 := by
  rw [upperRightHom_apply, Matrix.SpecialLinearGroup.smulDeriv_coe]
  simp [denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.transvection_coe]

/-- A lift `M ∈ SL(2, ℝ)` of the translation by `w` is `±` the transvection: its lower-left entry
vanishes and its lower-right entry is `±1`. -/
theorem entries_of_coe_eq_upperRightHom {M : SL(2, ℝ)} {w : ℝ}
    (hM : (M : PSL(2, ℝ)) = upperRightHom w) : M 1 0 = 0 ∧ M 1 1 * M 1 1 = 1 := by
  rw [upperRightHom_apply, mk_eq_mk_iff] at hM
  rcases hM with h | h
  · rw [← h]
    simp [Matrix.SpecialLinearGroup.transvection_coe]
  · rw [← neg_neg M, ← h]
    simp [Matrix.SpecialLinearGroup.transvection_coe]

/-- The automorphy factor of a lift `M ∈ SL(2, ℝ)` of a translation is its lower-right entry. -/
theorem denom_of_coe_eq_upperRightHom {M : SL(2, ℝ)} {w : ℝ}
    (hM : (M : PSL(2, ℝ)) = upperRightHom w) (z : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ M) z = (M 1 1 : ℝ) := by
  simp [denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    (entries_of_coe_eq_upperRightHom hM).1]

/-- The image in `GL(2, ℝ)` of the transvection `[1, x; 0, 1]` is Mathlib's translation matrix
`Matrix.GeneralLinearGroup.upperRightHom x`. -/
theorem mapGL_transvection_eq_upperRightHom (x : ℝ) :
    Matrix.SpecialLinearGroup.mapGL ℝ
        (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) x) =
      Matrix.GeneralLinearGroup.upperRightHom x :=
  Matrix.SpecialLinearGroup.mapGL_transvection_zero_one x

/-- A matrix of `SL(2, ℝ)` lifts the translation by `x` exactly when its image in `GL(2, ℝ)` is
`±[1, x; 0, 1]`. -/
theorem coe_eq_upperRightHom_iff {M : SL(2, ℝ)} {x : ℝ} :
    (M : PSL(2, ℝ)) = upperRightHom x ↔
      Matrix.SpecialLinearGroup.mapGL ℝ M = Matrix.GeneralLinearGroup.upperRightHom x ∨
        Matrix.SpecialLinearGroup.mapGL ℝ M = -Matrix.GeneralLinearGroup.upperRightHom x := by
  rw [upperRightHom_apply, mk_eq_mk_iff, ← mapGL_transvection_eq_upperRightHom,
    ← Matrix.SpecialLinearGroup.mapGL_neg, Matrix.SpecialLinearGroup.mapGL_inj,
    Matrix.SpecialLinearGroup.mapGL_inj]
  exact or_congr eq_comm ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩

open scoped Pointwise in
/-- The periods of the conjugate by `s` of the image of `Γ' ≤ SL(2, ℝ)` in `GL(2, ℝ)` are the `x`
for which the translation by `x` lifts to some `s t s⁻¹` with `t ∈ Γ'`. -/
theorem mem_periods_conj_map_mapGL_iff {Γ' : Subgroup SL(2, ℝ)} {s : SL(2, ℝ)} {x : ℝ} :
    x ∈ (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ s) •
        Γ'.map (Matrix.SpecialLinearGroup.mapGL ℝ)).periods ↔
      ∃ t ∈ Γ', ((s * t * s⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = upperRightHom x := by
  rw [_root_.Subgroup.periods, _root_.Subgroup.mem_strictPeriods_iff,
    _root_.Subgroup.mem_adjoinNegOne_iff, Matrix.SpecialLinearGroup.mem_conj_map_mapGL_iff,
    Matrix.SpecialLinearGroup.mem_conj_map_mapGL_iff]
  simp only [coe_eq_upperRightHom_iff, and_or_left, exists_or]

/-- A translation moves every point of `ℍ ∪ ∂ℍ` other than `∞` by its parameter. -/
@[simp]
theorem toComplex_upperRightHom_smul (x : ℝ) {p : ℍ ⊕ OnePoint ℝ} (hp : p ≠ .inr ∞) :
    toComplex (upperRightHom x • p) = x + toComplex p := by
  rcases p with z | ξ
  · rw [Sum.smul_inl, toComplex_inl, toComplex_inl, upperRightHom_smul, coe_vadd]
  · obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦ hp (congrArg _ h)
    rw [Sum.smul_inr, upperRightHom_smul_coe, toComplex_inr_coe, toComplex_inr_coe,
      Complex.ofReal_add, add_comm]

end TauCeti.UpperHalfPlane
