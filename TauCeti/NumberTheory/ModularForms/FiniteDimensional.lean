/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Modular forms of non-positive weight

For an arithmetic group `𝒢`, Mathlib's norm map gives that a modular form of negative weight
vanishes (`ModularForm.isZero_of_neg_weight`) and that one of weight `0` is constant
(`ModularForm.eq_const_of_weight_zero`). This file draws the linear-algebra consequences:
`M_k(𝒢)` is the zero space for `k < 0`, and evaluation at any point identifies `M_0(𝒢)` with
`ℂ`, so it is one-dimensional.

These are the weights `k ≤ 0`, which the even-weight dimension formulas
(`Subgroup.finrank_modularForm_map_mapGL` for `k ≥ 2`, `Subgroup.finrank_cuspForm_map_mapGL` for
`k ≥ 4`) do not cover.

## Main results

* `ModularForm.subsingleton_of_neg_weight`, `ModularForm.finiteDimensional_of_neg_weight`,
  `ModularForm.finrank_eq_zero_of_neg_weight`: `M_k(𝒢) = 0` for `k < 0`.
* `ModularForm.coe_eq_zero_of_neg_weight`, `ModularForm.qExpansion_eq_zero_of_neg_weight`: a
  modular form of negative weight and its `q`-expansion are zero.
* `ModularForm.qExpansion_coeff_eq_zero_of_weight_nonpos`: in nonpositive weight `k ≤ 0`, every
  positive `q`-expansion coefficient of a modular form vanishes.
* `CuspFormClass.coe_eq_zero_of_coe_eq_const`: a constant cusp form is zero.
* `CuspForm.coe_eq_zero_of_weight_nonpos`, `CuspForm.qExpansion_eq_zero_of_weight_nonpos`: a cusp
  form of nonpositive weight and its `q`-expansion are zero, so `S_k(𝒢) = 0` for `k ≤ 0`
  (`CuspForm.finrank_eq_zero_of_weight_nonpos`).
* `CuspForm.weight_pos_of_ne_zero`: a nonzero cusp form has positive weight.
* `ModularForm.eq_iff_apply_eq_of_weight_zero`: a form in `M_0(𝒢)` is determined by its value
  at any single point.
* `ModularForm.evalEquiv`: evaluation at a point, as a linear equivalence `M_0(𝒢) ≃ₗ[ℂ] ℂ`.
* `ModularForm.finiteDimensional_weight_zero` (an instance), `ModularForm.finrank_weight_zero`:
  `dim M_0(𝒢) = 1`.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/DimGenCongLevels/Basic.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), stated for an
arithmetic subgroup of `GL(2, ℝ)` rather than a finite-index subgroup of `SL(2, ℤ)` — the
generality Mathlib's `NormTrace` results are already in — and with the weight-zero
identification exposed as an equivalence instead of being used only inside the proof.
-/

public section

open UpperHalfPlane

open scoped MatrixGroups

namespace ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic]

/-- There are no nonzero modular forms of negative weight. -/
theorem subsingleton_of_neg_weight {k : ℤ} (hk : k < 0) : Subsingleton (ModularForm 𝒢 k) :=
  ⟨fun f g ↦ by rw [isZero_of_neg_weight hk f, isZero_of_neg_weight hk g]⟩

/-- **`dim M_k(𝒢) = 0` in negative weight.** -/
theorem finrank_eq_zero_of_neg_weight [𝒢.HasDetOne] {k : ℤ} (hk : k < 0) :
    Module.finrank ℂ (ModularForm 𝒢 k) = 0 :=
  have := subsingleton_of_neg_weight (𝒢 := 𝒢) hk
  Module.finrank_zero_of_subsingleton

/-- A modular form of negative weight is zero. -/
theorem coe_eq_zero_of_neg_weight {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [ModularFormClass F 𝒢 k]
    (hk : k < 0) (f : F) : (f : ℍ → ℂ) = 0 := by
  simpa using congrArg DFunLike.coe
    (isZero_of_neg_weight hk (ModularFormClass.modularForm f))

/-- The `q`-expansion of a modular form of negative weight is zero, for any width `h`. -/
theorem qExpansion_eq_zero_of_neg_weight {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    [ModularFormClass F 𝒢 k] (hk : k < 0) {h : ℝ} (f : F) : qExpansion h f = 0 := by
  rw [coe_eq_zero_of_neg_weight hk f, qExpansion_zero]

/-- In nonpositive weight `k ≤ 0`, every positive `q`-expansion coefficient of a modular form
vanishes (for negative weight the form is zero; in weight zero it is constant). -/
theorem qExpansion_coeff_eq_zero_of_weight_nonpos {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    [ModularFormClass F 𝒢 k] (hk : k ≤ 0) {h : ℝ} (f : F) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion h f).coeff n = 0 := by
  rcases hk.lt_or_eq with hk | rfl
  · simp [qExpansion_eq_zero_of_neg_weight hk f]
  · obtain ⟨c, hc⟩ := eq_const_of_weight_zero (ModularFormClass.modularForm f)
    have hf : (f : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
      ext z
      simpa [ModularFormClass.coe_modularForm] using congrFun hc z
    have han : AnalyticAt ℂ (cuspFunction h (1 : ℍ → ℂ)) 0 :=
      (TauCeti.UpperHalfPlane.cuspFunction_one h).symm ▸ analyticAt_const
    rw [hf, UpperHalfPlane.qExpansion_smul han, UpperHalfPlane.qExpansion_one,
      PowerSeries.coeff_smul, PowerSeries.coeff_one, ite_eq_right hn, smul_zero]

/-- Modular forms of negative weight form a finite-dimensional space — the zero space. -/
theorem finiteDimensional_of_neg_weight [𝒢.HasDetOne] {k : ℤ} (hk : k < 0) :
    FiniteDimensional ℂ (ModularForm 𝒢 k) :=
  have := subsingleton_of_neg_weight (𝒢 := 𝒢) hk
  inferInstance

/-- A weight-zero modular form is determined by its value at any single point, since it is
constant. -/
theorem eq_iff_apply_eq_of_weight_zero {f g : ModularForm 𝒢 0} (τ : ℍ) :
    f = g ↔ f τ = g τ := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := eq_const_of_weight_zero f
  obtain ⟨d, hd⟩ := eq_const_of_weight_zero g
  ext z
  simpa [hc, hd] using h

/-- **Evaluation at a point identifies the weight-zero forms with `ℂ`**: a weight-zero modular
form is constant, so evaluating it anywhere loses nothing, and every scalar is attained by the
corresponding constant form. -/
noncomputable def evalEquiv [𝒢.HasDetOne] (τ : ℍ) : ModularForm 𝒢 0 ≃ₗ[ℂ] ℂ where
  toFun f := f τ
  invFun c := const (Γ := 𝒢) c
  left_inv f := (eq_iff_apply_eq_of_weight_zero τ).2 (by simp)
  right_inv _ := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The equivalence evaluates a form at the chosen point. -/
@[simp]
theorem evalEquiv_apply [𝒢.HasDetOne] (τ : ℍ) (f : ModularForm 𝒢 0) :
    evalEquiv (𝒢 := 𝒢) τ f = f τ := (rfl)

/-- The inverse of the equivalence is the constant form. -/
@[simp]
theorem evalEquiv_symm_apply [𝒢.HasDetOne] (τ : ℍ) (c : ℂ) :
    (evalEquiv (𝒢 := 𝒢) τ).symm c = const c := (rfl)

/-- Modular forms of weight `0` form a finite-dimensional space. -/
instance finiteDimensional_weight_zero [𝒢.HasDetOne] :
    FiniteDimensional ℂ (ModularForm 𝒢 0) :=
  (evalEquiv (𝒢 := 𝒢) UpperHalfPlane.I).symm.finiteDimensional

/-- The weight-zero modular forms are one-dimensional: they are exactly the constants. -/
theorem finrank_weight_zero [𝒢.HasDetOne] : Module.finrank ℂ (ModularForm 𝒢 0) = 1 := by
  rw [(evalEquiv (𝒢 := 𝒢) UpperHalfPlane.I).finrank_eq, Module.finrank_self]

end ModularForm

/-- **A constant cusp form is zero**: if `∞` is a cusp of `Γ`, the constant is the limit of the
cusp form at `∞`, where it vanishes. -/
theorem CuspFormClass.coe_eq_zero_of_coe_eq_const {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Fact (IsCusp OnePoint.infty Γ)] {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [CuspFormClass F Γ k]
    {f : F} {c : ℂ} (hc : ⇑f = fun _ ↦ c) : ⇑f = 0 := by
  have h0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds (hc ▸ CuspFormClass.zero_at_infty f)
  rw [hc, h0]
  rfl

namespace CuspForm

/-- A cusp form of nonpositive weight is zero: in weight zero it is constant by
`ModularForm.eq_const_of_weight_zero`, and a constant cusp form is zero
(`CuspFormClass.coe_eq_zero_of_coe_eq_const`). -/
theorem coe_eq_zero_of_weight_nonpos {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] {F : Type*}
    [FunLike F ℍ ℂ] {k : ℤ} [CuspFormClass F 𝒢 k] (hk : k ≤ 0) (f : F) : (f : ℍ → ℂ) = 0 := by
  rcases hk.lt_or_eq with hk | rfl
  · exact ModularForm.coe_eq_zero_of_neg_weight hk f
  · obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (ModularFormClass.modularForm f)
    have : Fact (IsCusp OnePoint.infty 𝒢) :=
      ⟨𝒢.isCusp_of_mem_strictPeriods 𝒢.strictWidthInfty_pos 𝒢.strictWidthInfty_mem_strictPeriods⟩
    exact CuspFormClass.coe_eq_zero_of_coe_eq_const
      ((ModularFormClass.coe_modularForm f).symm.trans hc)

/-- The weight of a nonzero cusp form is positive, since a cusp form of nonpositive weight is zero
(`CuspForm.coe_eq_zero_of_weight_nonpos`). -/
theorem weight_pos_of_ne_zero {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] {k : ℤ}
    {f : CuspForm 𝒢 k} (hf : f ≠ 0) : 0 < k := by
  by_contra! hk
  exact hf (DFunLike.coe_injective (coe_eq_zero_of_weight_nonpos hk f))

/-- **`dim S_k(𝒢) = 0` in nonpositive weight**, in particular in weight `0`. -/
theorem finrank_eq_zero_of_weight_nonpos {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic]
    [𝒢.HasDetOne] {k : ℤ} (hk : k ≤ 0) : Module.finrank ℂ (CuspForm 𝒢 k) = 0 :=
  have : Subsingleton (CuspForm 𝒢 k) := ⟨fun f g ↦ DFunLike.coe_injective
    ((coe_eq_zero_of_weight_nonpos hk f).trans (coe_eq_zero_of_weight_nonpos hk g).symm)⟩
  Module.finrank_zero_of_subsingleton

/-- The `q`-expansion of a cusp form of nonpositive weight is zero, for any width `h`. -/
theorem qExpansion_eq_zero_of_weight_nonpos {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic]
    {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [CuspFormClass F 𝒢 k] (hk : k ≤ 0) {h : ℝ} (f : F) :
    qExpansion h f = 0 := by
  rw [coe_eq_zero_of_weight_nonpos hk f, qExpansion_zero]

end CuspForm
