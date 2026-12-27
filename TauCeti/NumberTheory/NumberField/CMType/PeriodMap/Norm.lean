/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap

/-!
# The norm of multiplication by `c ∈ E` through a period map

Let `Φ` be a finite CM type on a commutative ring `E` and `Q : (Φ → n → ℂ) ≃ₗ[ℝ] V` a period map
onto a normed complex space `V`. Multiplication by `t ∈ E` on `V`
(`TauCeti.CMType.IsPeriodMap.scalarAction`) is `Q ∘ t ∘ Q⁻¹`, where `t` acts by `φ (t)` in the
coordinate `φ ∈ Φ` of `Φ → n → ℂ`. That action has sup-norm at most `max_φ ‖φ (t)‖`, so
multiplication by `t` on `V` is bounded by a constant times `max_φ ‖φ (t)‖`, with a constant
depending only on `Q`.

## Main results

* `TauCeti.CMType.IsPeriodMap.exists_norm_scalarAction_apply_le`: `‖t v‖ ≤ C · r · ‖v‖` whenever
  `‖φ (t)‖ ≤ r` for all `φ ∈ Φ`.

## Provenance

The continuity of multiplication in the coordinates `φ (t)` is used in the proof of
`New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one` (through
`New.Variety.IsPeriodMap.complexMul`) in `src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here it is stated as a norm bound for the multiplication by elements of `E`.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti.CMType.IsPeriodMap

variable {E : Type*} [CommRing E] {Φ : CMType E} [Finite Φ] {φ₀ : Φ} {n : Type*} [Fintype n]
  [DecidableEq n] {J : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V}

/-- **Multiplication by `t` is bounded by the sizes of `φ (t)`.** For a period map `Q` there is a
constant `C ≥ 0` such that for every `t ∈ E` and `r` with `‖φ (t)‖ ≤ r` for all `φ ∈ Φ`,
multiplication by `t` on `V` satisfies `‖t v‖ ≤ C * r * ‖v‖`. -/
theorem exists_norm_scalarAction_apply_le (hQ : IsPeriodMap Φ φ₀ J Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : E) (r : ℝ), (∀ φ : Φ, ‖(φ : E →+* ℂ) t‖ ≤ r) →
      ∀ v : V, ‖hQ.scalarAction t v‖ ≤ C * r * ‖v‖ := by
  have := Fintype.ofFinite Φ
  let Q' : (Φ → n → ℂ) ≃L[ℝ] V := Q.toContinuousLinearEquiv
  refine ⟨‖(Q' : (Φ → n → ℂ) →L[ℝ] V)‖ * ‖(Q'.symm : V →L[ℝ] Φ → n → ℂ)‖, by positivity,
    fun t r ht v ↦ ?_⟩
  -- `Φ` contains `φ₀`, so `r ≥ ‖φ₀ (t)‖ ≥ 0`
  have hr : 0 ≤ r := (norm_nonneg _).trans (ht φ₀)
  obtain ⟨y, rfl⟩ := Q.surjective v
  have hM : ‖Φ.matrixAction (scalar n t) y‖ ≤ r * ‖y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun φ ↦ ?_
    rw [matrixAction_scalar_apply, norm_smul]
    exact mul_le_mul (ht φ) (norm_le_pi_norm y φ) (norm_nonneg _) hr
  have hy : ‖y‖ ≤ ‖(Q'.symm : V →L[ℝ] Φ → n → ℂ)‖ * ‖Q y‖ := by
    simpa [Q'] using (Q'.symm : V →L[ℝ] Φ → n → ℂ).le_opNorm (Q' y)
  rw [scalarAction_apply]
  calc ‖Q (Φ.matrixAction (scalar n t) y)‖
      ≤ ‖(Q' : (Φ → n → ℂ) →L[ℝ] V)‖ * ‖Φ.matrixAction (scalar n t) y‖ :=
        (Q' : (Φ → n → ℂ) →L[ℝ] V).le_opNorm _
    _ ≤ ‖(Q' : (Φ → n → ℂ) →L[ℝ] V)‖ * (r * (‖(Q'.symm : V →L[ℝ] Φ → n → ℂ)‖ * ‖Q y‖)) := by
        gcongr; exact hM.trans (by gcongr)
    _ = _ := by ring

end TauCeti.CMType.IsPeriodMap
