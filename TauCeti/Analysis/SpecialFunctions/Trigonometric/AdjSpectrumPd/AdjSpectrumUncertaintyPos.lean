/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.AdjSpectrumPd.AdjSpectrumUncertainty
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.AdjSpectrumPd.DimRatio

/-!
# Dimension-ratio excess, adjacency-spectrum gap, and Mandelstam–Tamm ratio

The dimension-ratio excess is `dimRatioExcess d = dimRatioSq d - 1`, where `dimRatioSq d`
is a closed form in the size `d` only; for `2 ≤ d` and nonzero scale `t` it is the squared
energy–position uncertainty ratio of the maximal-current state on the `d`-site open chain. The
adjacency-spectrum gap `adjSpectrumInequalityMin N d` is `min (adjSpectrumInequality N)
(dimRatioExcess d)`, coupling the gap `adjSpectrumInequality` of `H = -t · A(P_N)` with
`dimRatioExcess`.

Positivity `1 < dimRatioSq d` for `4 ≤ d` is `one_lt_dimRatioSq`
(`DimRatio`).

## Main results

* `dimRatioExcess_def`: unfolding equation of `dimRatioExcess d`.
* `dimRatioExcess_two`, `dimRatioExcess_three`, `dimRatioExcess_four`: `0`, `0`,
  `(94 - 42 √5) / 5`.
* `dimRatioExcess_pos`, `dimRatioExcess_eq_zero_iff`: positive for every `d ≥ 4`, and
  zero exactly at `d = 2, 3`.
* `adjSpectrumInequalityMin_def`: unfolding equation of `adjSpectrumInequalityMin N d`.
* `adjSpectrumInequalityMin_pos`, `adjSpectrumInequalityMin_four_four`.
* `mandelstamTammRatio_def`: unfolding equation of `mandelstamTammRatio d`.
* `mandelstamTammRatio_two`, `mandelstamTammRatio_three`, `mandelstamTammRatio_lt_one`,
  `one_sub_mandelstamTammRatio`: the closed form `1 / dimRatioSq d` equals `1` at `d = 2, 3`, is
  below `1` for every `d ≥ 4`, and its deficit is `dimRatioExcess d / dimRatioSq d`.

These are size-only closed forms. For at least two sites and nonzero scale `t`, the
Mandelstam–Tamm / Cramér–Rao ratio `⟨J⟩² / (4 Var H · Var X)` of the maximal-current state on
the `d`-site open chain equals `1 / dimRatioSq d`.

## Source and credit

* `mandelstamTammRatio d = 1 / dimRatioSq d` is the closed form of the ratio studied in
  `leanprover-community/physlib` at commit `7e0bd142f6`, author Eduardo Nava-Hernandez (GitHub
  naype888-cloud): `mandelstamTammRatio_maxCurrentState` (`= 1 / uncertaintyRatio ^ 2`),
  `mandelstamTammRatio_maxCurrentState_eq_one_iff` (`N = 2, 3`) and
  `mandelstamTammRatio_maxCurrentState_lt_one` (`N ≥ 4`) in
  `PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/MandelstamTamm.lean`, and the
  bound `mandelstamTammRatio ≤ 1` in `Current/MandelstamTamm.lean`. The elemental uncertainty
  behind `dimRatioSq` is physlib pull request #1723 (`ElementalUncertainty.lean`). The physlib
  statements concern the maximal-current state; here only the size-only closed form and its
  values are proved, from `DimRatio`.
* `dimRatioExcess` and `adjSpectrumInequalityMin` have no counterpart in physlib: they are new
  here, built from `dimRatioSq` and from `adjSpectrumInequality` (Brouwer–Haemers, see
  `AdjSpectrumUncertainty`).
-/

public section

namespace TauCeti.AdjSpectrumPd

open Real

/-- Dimension-ratio excess `dimRatioSq d - 1`. -/
noncomputable def dimRatioExcess (d : ℕ) : ℝ := dimRatioSq d - 1

/-- Evaluation of `dimRatioExcess d`. -/
theorem dimRatioExcess_def (d : ℕ) : dimRatioExcess d = dimRatioSq d - 1 := by
  rfl

/-- The smaller of the open-chain adjacency-spectrum gap `adjSpectrumInequality N` and the
dimension-ratio excess `dimRatioExcess d`. -/
noncomputable def adjSpectrumInequalityMin (N d : ℕ) : ℝ :=
  min (adjSpectrumInequality N) (dimRatioExcess d)

/-- Evaluation of `adjSpectrumInequalityMin N d`. -/
theorem adjSpectrumInequalityMin_def (N d : ℕ) :
    adjSpectrumInequalityMin N d = min (adjSpectrumInequality N) (dimRatioExcess d) := by
  rfl

/-- The dimension-ratio excess vanishes at `d = 2`. -/
@[simp]
theorem dimRatioExcess_two : dimRatioExcess 2 = 0 := by
  rw [dimRatioExcess, dimRatioSq_two, sub_self]

/-- The dimension-ratio excess vanishes at `d = 3`. -/
@[simp]
theorem dimRatioExcess_three : dimRatioExcess 3 = 0 := by
  rw [dimRatioExcess, dimRatioSq_three, sub_self]

/-- Closed form of the dimension-ratio excess at `d = 4`. -/
@[simp]
theorem dimRatioExcess_four : dimRatioExcess 4 = (94 - 42 * √5) / 5 := by
  rw [dimRatioExcess, dimRatioSq_four]
  ring

/-- The dimension-ratio excess is positive for every `d ≥ 4` (`one_lt_dimRatioSq`). -/
theorem dimRatioExcess_pos {d : ℕ} (hd : 4 ≤ d) : 0 < dimRatioExcess d :=
  sub_pos.mpr (one_lt_dimRatioSq d hd)

/-- The dimension-ratio excess vanishes exactly at `d = 2, 3`. -/
@[simp]
theorem dimRatioExcess_eq_zero_iff {d : ℕ} :
    dimRatioExcess d = 0 ↔ d = 2 ∨ d = 3 := by
  have h0 : dimRatioExcess 0 = 1 := by
    rw [dimRatioExcess_def, dimRatioSq_def, dimAngle_def]
    norm_num [Real.cos_pi, Real.sin_pi]
  have h1 : dimRatioExcess 1 = -1 := by
    rw [dimRatioExcess_def, dimRatioSq_def, dimAngle_def]
    norm_num
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    by_cases hd01 : d ≤ 1
    · have hd01' : d = 0 ∨ d = 1 := by have := hd01; omega
      rcases hd01' with rfl | rfl
      · rw [h0] at h; norm_num at h
      · rw [h1] at h; norm_num at h
    · have h4 : 4 ≤ d := by
        have : d ≠ 2 ∧ d ≠ 3 := by simpa using hne
        omega
      exact (dimRatioExcess_pos h4).ne' h
  · rintro (rfl | rfl)
    exacts [dimRatioExcess_two, dimRatioExcess_three]

/-- The adjacency-spectrum gap is positive for `1 ≤ N` and `4 ≤ d`. -/
theorem adjSpectrumInequalityMin_pos {N d : ℕ} (hN : 1 ≤ N) (hd : 4 ≤ d) :
    0 < adjSpectrumInequalityMin N d :=
  lt_min (adjSpectrumInequality_pos hN) (dimRatioExcess_pos hd)

/-- At `N = d = 4` the dimension-ratio excess is the smaller gap; positivity is
`adjSpectrumInequalityMin_pos`. -/
@[simp]
theorem adjSpectrumInequalityMin_four_four : adjSpectrumInequalityMin 4 4 = dimRatioExcess 4 := by
  have h5 : (2.2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [adjSpectrumInequalityMin, adjSpectrumInequality_four]
  refine min_eq_right ?_
  rw [dimRatioExcess_four]
  linarith

/-- The closed form `1 / dimRatioSq d`, a function of the size `d` only. For `2 ≤ d` and nonzero
`t` it is the Mandelstam–Tamm / Cramér–Rao ratio `⟨J⟩² / (4 Var H · Var X)` of the
maximal-current state (physlib `TightBindingChain.mandelstamTammRatio_maxCurrentState`). -/
noncomputable def mandelstamTammRatio (d : ℕ) : ℝ := 1 / dimRatioSq d

/-- Evaluation of `mandelstamTammRatio d`. -/
theorem mandelstamTammRatio_def (d : ℕ) :
    mandelstamTammRatio d = 1 / dimRatioSq d := by
  rfl

/-- The closed form equals `1` at `d = 2`. -/
@[simp]
theorem mandelstamTammRatio_two : mandelstamTammRatio 2 = 1 := by
  rw [mandelstamTammRatio, dimRatioSq_two, div_one]

/-- The closed form equals `1` at `d = 3`. -/
@[simp]
theorem mandelstamTammRatio_three : mandelstamTammRatio 3 = 1 := by
  rw [mandelstamTammRatio, dimRatioSq_three, div_one]

/-- From `d = 4` on the closed form is below `1`. -/
theorem mandelstamTammRatio_lt_one {d : ℕ} (hd : 4 ≤ d) : mandelstamTammRatio d < 1 := by
  have h := one_lt_dimRatioSq d hd
  rw [mandelstamTammRatio]
  exact (div_lt_one (by linarith)).mpr h

/-- The deficit of the Mandelstam–Tamm ratio is the dimension-ratio excess over `dimRatioSq d`
(for `dimRatioSq d ≠ 0`). -/
theorem one_sub_mandelstamTammRatio {d : ℕ} (hC : dimRatioSq d ≠ 0) :
    1 - mandelstamTammRatio d = dimRatioExcess d / dimRatioSq d := by
  simpa only [mandelstamTammRatio, dimRatioExcess] using (one_sub_div (a := (1 : ℝ)) hC)

end TauCeti.AdjSpectrumPd
