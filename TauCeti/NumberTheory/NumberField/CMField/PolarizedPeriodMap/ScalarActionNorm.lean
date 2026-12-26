/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap.Norm

/-!
# The norm of multiplication by an element of the CM field on a polarized period map

Let `Y = (β_Y, Q, B)` be a polarized period map onto `V` for PEL data over a CM field `E`
(`TauCeti.PolarizedPeriodMap`). Multiplication by `t ∈ E` on `V`
(`TauCeti.PolarizedPeriodMap.scalarAction`) is `Q ∘ t ∘ Q⁻¹`, where `t` acts by `φ (t)` in the
coordinate `φ ∈ Φ` of `Φ → n → ℂ`. So its operator norm is at most a constant times
`max_φ ‖φ (t)‖`, with a constant depending only on `Y`
(`TauCeti.PolarizedPeriodMap.exists_norm_scalarAction_le`), by the same bound for the period
map `Q` alone (`TauCeti.CMType.IsPeriodMap.exists_norm_scalarAction_apply_le`). In particular
multiplication by `t⁻¹` is close to `0` when all `‖φ (t)‖` are large: the right inverses `t⁻¹` of
multiplication by `t` that the multiplicative theta norm criterion asks for come from elements of
`𝓞_E` that are large at every complex embedding.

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
  obtain ⟨C, hC, h⟩ := x.isPeriodMap.exists_norm_scalarAction_apply_le
  -- `Φ` contains `φ₀`, so `r ≥ ‖φ₀ (t)‖ ≥ 0`
  refine ⟨C, hC, fun t r ht ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC ((norm_nonneg _).trans (ht φ₀))) fun v ↦ ?_⟩
  obtain ⟨y, rfl⟩ := x.periodMap.surjective v
  simpa using h t r ht (x.periodMap y)

end TauCeti.PolarizedPeriodMap
