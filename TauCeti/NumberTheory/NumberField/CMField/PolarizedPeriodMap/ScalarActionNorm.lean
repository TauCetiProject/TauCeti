/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap

/-!
# The norm of multiplication by an element of the CM field on a polarized period map

Let `Y = (β_Y, Q, B)` be a polarized period map onto `V` for PEL data over a CM field `E`
(`TauCeti.PolarizedPeriodMap`). Multiplication by `t ∈ E` on `V`
(`TauCeti.PolarizedPeriodMap.scalarAction`) is `Q ∘ t ∘ Q⁻¹`, where `t` acts by `φ (t)` in the
coordinate `φ ∈ Φ` of `Φ → n → ℂ`. So its operator norm is at most a constant times
`max_φ ‖φ (t)‖`, with a constant depending only on `Y`
(`TauCeti.PolarizedPeriodMap.exists_norm_scalarAction_le`). In particular multiplication by `t⁻¹`
is close to `0` when all `‖φ (t)‖` are large: the right inverses `t⁻¹` of multiplication by `t`
that the multiplicative theta norm criterion asks for come from elements of `𝓞_E` that are large at
every complex embedding.

## Main results

* `TauCeti.PolarizedPeriodMap.exists_norm_scalarAction_le`: `‖t‖_V ≤ C · r` whenever
  `‖φ (t)‖ ≤ r` for all `φ ∈ Φ`.

## Provenance

The continuity of multiplication in the coordinates `φ (t)` is used in the proof of
`New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one` (through
`New.Variety.IsPeriodMap.complexMul`) in `src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here it is stated as an operator norm bound for the multiplication by elements of `E`.
-/

public section

noncomputable section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- **Multiplication by `t` is bounded by the sizes of `φ (t)`.** There is a constant `C ≥ 0` such
that for every `t ∈ E` and `r` with `‖φ (t)‖ ≤ r` for all `φ ∈ Φ`, multiplication by `t` on `V`
has operator norm at most `C * r`. -/
theorem exists_norm_scalarAction_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : E) (r : ℝ),
    (∀ φ : Φ, ‖(φ : E →+* ℂ) t‖ ≤ r) → ‖x.scalarAction t‖ ≤ C * r := by
  have := Fintype.ofFinite Φ
  have := x.finiteDimensional
  let Q : (Φ → n → ℂ) ≃L[ℝ] V := x.periodMap.toContinuousLinearEquiv
  refine ⟨‖(Q : (Φ → n → ℂ) →L[ℝ] V)‖ * ‖(Q.symm : V →L[ℝ] Φ → n → ℂ)‖, by positivity,
    fun t r ht ↦ ?_⟩
  -- `Φ` contains `φ₀`, so `r ≥ ‖φ₀ (t)‖ ≥ 0`
  have hr : 0 ≤ r := (norm_nonneg _).trans (ht φ₀)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  obtain ⟨y, rfl⟩ := x.periodMap.surjective v
  have hM : ‖Φ.matrixAction (scalar n t) y‖ ≤ r * ‖y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun φ ↦ ?_
    rw [CMType.matrixAction_scalar_apply, norm_smul]
    exact mul_le_mul (ht φ) (norm_le_pi_norm y φ) (norm_nonneg _) hr
  have hy : ‖y‖ ≤ ‖(Q.symm : V →L[ℝ] Φ → n → ℂ)‖ * ‖x.periodMap y‖ := by
    simpa [Q] using (Q.symm : V →L[ℝ] Φ → n → ℂ).le_opNorm (Q y)
  rw [scalarAction_periodMap]
  calc ‖x.periodMap (Φ.matrixAction (scalar n t) y)‖
      ≤ ‖(Q : (Φ → n → ℂ) →L[ℝ] V)‖ * ‖Φ.matrixAction (scalar n t) y‖ :=
        (Q : (Φ → n → ℂ) →L[ℝ] V).le_opNorm _
    _ ≤ ‖(Q : (Φ → n → ℂ) →L[ℝ] V)‖ * (r * (‖(Q.symm : V →L[ℝ] Φ → n → ℂ)‖ *
        ‖x.periodMap y‖)) := by gcongr; exact hM.trans (by gcongr)
    _ = _ := by ring

end TauCeti.PolarizedPeriodMap
