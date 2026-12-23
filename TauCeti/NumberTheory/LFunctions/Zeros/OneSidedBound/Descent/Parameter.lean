/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Pair
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff

/-!
# The doubled target row as the parameter of the descent spaces

For admissible data `D` with chain length `m = 2 ^ D.e`, target rank `r = 3 ^ D.e'` and an
infinite place `τ`, the target row `D.targetRow τ` decreases strictly and is at most the lift
weight `κ_m` in modulus on the indices below `r`. Its double `D.paramW τ` is the parameter of the
forms on the descent spaces `W_j`; it has gap `2 r ^ 8` for the signs of every `W_j`, because the
rank `r` is at most every cutoff weight (`rank_le_cutoffWeight`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.paramW`: the doubled target row `2 ς_τ`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.strictAnti_targetRow`: the target row decreases strictly.
* `TauCeti.OneSidedBound.AdmissibleData.abs_targetRow_le`: `|ς_τ i| ≤ κ_m` for `i < r`.
* `TauCeti.OneSidedBound.AdmissibleData.hasGap_paramW`: `paramW` has gap `2 r ^ 8` for the signs
  of `W_j`.

## Provenance

`paramW` is `New.Data.paramW` in `src/New/UpperBound/Objects/LabelsAndIndexTypes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
indexed here by `Fin r` instead of a numbered row index. Its gap and the bound on the target row
are steps of `New.Data.hasGap_paramW`, `New.Data.paramW_lt_of_orderW_lt` and
`New.Data.abs_conjHolomorphicWeight_le` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean`
of the same repository.
-/

public noncomputable section

open NumberField TauCeti.DiscreteSeries
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

local notation "E" => P.hostField (22 * D.e)

/-- The target row decreases strictly. -/
theorem strictAnti_targetRow (τ : InfinitePlace E) : StrictAnti (D.targetRow τ) := by
  have hκ := D.rank_le_cutoffWeight (P.hostPlaceEquiv s τ)
  have hm := Nat.one_le_two_pow (n := D.e)
  have hg : 0 < (3 ^ D.e') ^ 8 := by positivity
  intro a b hab
  rw [targetRow_def, targetRow_def]
  exact strictAnti_targetParameter_iff.2 ⟨hg, fun _ ↦ by omega⟩ hab

/-- On the indices below the rank `r`, the target row is at most the lift weight `κ_m` in
modulus. -/
theorem abs_targetRow_le (τ : InfinitePlace E) {i : ℕ} (hi : i < 3 ^ D.e') :
    |D.targetRow τ i| ≤ D.liftWeight (2 ^ D.e) (P.hostPlaceEquiv s τ) := by
  have hκ := D.rank_le_cutoffWeight (P.hostPlaceEquiv s τ)
  have hm := Nat.one_le_two_pow (n := D.e)
  have hmr := D.chainLength_le_rank
  have hL : ((D.cutoffWeight (P.hostPlaceEquiv s τ) : ℕ) : ℤ) +
      ((2 ^ D.e : ℕ) : ℤ) * (2 * (((3 ^ D.e') ^ 8 : ℕ) : ℤ)) ≤
        (D.liftWeight (2 ^ D.e) (P.hostPlaceEquiv s τ) : ℤ) := by
    rw [D.liftWeight_eq_cutoffWeight_add]
    push_cast
    nlinarith [show (0 : ℤ) ≤ ((3 : ℤ) ^ D.e') ^ 8 by positivity]
  have hg : (0 : ℤ) ≤ 2 * (((3 ^ D.e') ^ 8 : ℕ) : ℤ) := by positivity
  have hmg : (0 : ℤ) ≤ ((2 ^ D.e : ℕ) : ℤ) * (2 * (((3 ^ D.e') ^ 8 : ℕ) : ℤ)) := by positivity
  rw [targetRow_def]
  by_cases hik : i + 1 < 3 ^ D.e' + 1 - 2 ^ D.e
  · rw [targetParameter_of_succ_lt _ _ hik, abs_le]
    constructor <;> omega
  · rw [targetParameter_of_le_succ _ _ (not_lt.1 hik)]
    have h1 : (0 : ℤ) ≤ (i : ℤ) + 2 - ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℤ) := by omega
    have h2 : (i : ℤ) + 2 - ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℤ) ≤ ((2 ^ D.e : ℕ) : ℤ) := by omega
    have h3 := mul_le_mul_of_nonneg_right h2 hg
    have h4 := mul_nonneg h1 hg
    rw [abs_le]
    constructor <;> omega

/-- The doubled target row `2 ς_τ` of `D` at the infinite place `τ`, on the coordinates of the
descent spaces: the parameter of the forms on `W_j`. -/
def paramW (τ : InfinitePlace E) (i : Fin (3 ^ D.e')) : ℤ :=
  2 * D.targetRow τ i

/-- The defining formula of `paramW`. -/
theorem paramW_def (τ : InfinitePlace E) (i : Fin (3 ^ D.e')) :
    D.paramW τ i = 2 * D.targetRow τ i :=
  (rfl)

/-- For the signs of the descent space `W_j`, positive before the cut `k + j - 1` and negative
from it on, the doubled target row has gap `2 r ^ 8`. -/
theorem hasGap_paramW (τ : InfinitePlace E) (j : ℕ) :
    HasGap (2 * (3 ^ D.e') ^ 8)
      (fun i : Fin (3 ^ D.e') ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i)
      (D.paramW τ) := by
  have hκ := D.rank_le_cutoffWeight (P.hostPlaceEquiv s τ)
  have hk : 3 ^ D.e' + 1 - 2 ^ D.e ≤ 3 ^ D.e' :=
    Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left Nat.one_le_two_pow _)
  have hparam : D.paramW τ = fun i ↦ 2 * targetParameter (3 ^ D.e' + 1 - 2 ^ D.e)
      (D.cutoffWeight (P.hostPlaceEquiv s τ)) ((3 ^ D.e') ^ 8) i.val :=
    funext fun i ↦ by rw [paramW_def, targetRow_def]
  rw [hparam]
  exact hasGap_targetParameter_cut (Odd.pow (by decide)) (by positivity) (by omega) (by omega)

/-- The doubled target row decreases strictly in the number of the basis vector. -/
theorem paramW_lt_of_lt {τ : InfinitePlace E} {a b : Fin (3 ^ D.e')} (h : (b : ℕ) < a) :
    D.paramW τ a < D.paramW τ b := by
  rw [paramW_def, paramW_def]
  have := D.strictAnti_targetRow τ h
  omega

end TauCeti.OneSidedBound.AdmissibleData
