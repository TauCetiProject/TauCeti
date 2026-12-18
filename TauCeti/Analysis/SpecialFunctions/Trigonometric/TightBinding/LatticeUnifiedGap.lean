/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.ChainSpectralGap
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.UncertaintyRatio

/-!
# Dimensionless mass constant, unified lattice gap, and Mandelstam–Tamm ratio

The dimensionless mass constant is `massConstantSq d = uncertaintyRatioSq d - 1`, where
`uncertaintyRatioSq d` is a closed form in the size `d` only; for `2 ≤ d` and nonzero hopping it is
the squared energy–position uncertainty ratio of the maximal-current state on the `d`-site open
chain. The unified lattice gap is `min (chainSpectralGap N) (massConstantSq d)`, coupling the
spectral gap `chainSpectralGap` of `H = -t · A(P_N)` with `massConstantSq`.

Positivity `1 < uncertaintyRatioSq d` for `4 ≤ d` is `one_lt_uncertaintyRatioSq`
(`UncertaintyRatio`).

## Main results

* `massConstantSq_def`: unfolding equation of `massConstantSq d`.
* `massConstantSq_two`, `massConstantSq_three`, `massConstantSq_four`: `0`, `0`,
  `(94 - 42 √5) / 5`.
* `massConstantSq_pos`, `massConstantSq_eq_zero_iff`: positive for every `d ≥ 4`, and
  zero exactly at `d = 2, 3`.
* `latticeUnifiedGap_def`: unfolding equation of `latticeUnifiedGap N d`.
* `latticeUnifiedGap_pos`, `latticeUnifiedGap_four_four`.
* `mandelstamTammRatio_def`: unfolding equation of `mandelstamTammRatio d`.
* `mandelstamTammRatio_two`, `mandelstamTammRatio_three`, `mandelstamTammRatio_lt_one`,
  `one_sub_mandelstamTammRatio`: the closed form `1 / uncertaintyRatioSq d` equals `1` at
  `d = 2, 3`, is below `1` for every `d ≥ 4`, and its deficit is
  `massConstantSq d / uncertaintyRatioSq d`.

These are size-only closed forms. For at least two sites and nonzero hopping, the
Mandelstam–Tamm / Cramér–Rao ratio `⟨J⟩² / (4 Var H · Var X)` of the maximal-current state on
the `d`-site open chain equals `1 / uncertaintyRatioSq d`.

## Source and credit

* `mandelstamTammRatio d = 1 / uncertaintyRatioSq d` is the closed form of the ratio studied in
  `leanprover-community/physlib` at commit `7e0bd142f6`, author Eduardo Nava-Hernandez (GitHub
  naype888-cloud): `mandelstamTammRatio_maxCurrentState` (`= 1 / uncertaintyRatio ^ 2`),
  `mandelstamTammRatio_maxCurrentState_eq_one_iff` (`N = 2, 3`) and
  `mandelstamTammRatio_maxCurrentState_lt_one` (`N ≥ 4`) in
  `PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/MandelstamTamm.lean`, and the
  bound `mandelstamTammRatio ≤ 1` in `Current/MandelstamTamm.lean`. The elemental uncertainty
  behind `uncertaintyRatioSq` is physlib pull request #1723 (`ElementalUncertainty.lean`). The
  physlib statements concern the maximal-current state; here only the size-only closed form and its
  values are proved, from `UncertaintyRatio`.
* `massConstantSq` and `latticeUnifiedGap` have no counterpart in physlib: they are new here,
  built from `uncertaintyRatioSq` and from `chainSpectralGap` (Brouwer–Haemers, see
  `ChainSpectralGap`).
-/

public section

namespace TauCeti.TightBinding

open Real

/-- Dimensionless mass constant `uncertaintyRatioSq d - 1`. -/
noncomputable def massConstantSq (d : ℕ) : ℝ := uncertaintyRatioSq d - 1

/-- Evaluation of `massConstantSq d`. -/
theorem massConstantSq_def (d : ℕ) : massConstantSq d = uncertaintyRatioSq d - 1 := by
  rfl

/-- Unified lattice gap: the smaller of the chain spectral gap and the mass constant. -/
noncomputable def latticeUnifiedGap (N d : ℕ) : ℝ := min (chainSpectralGap N) (massConstantSq d)

/-- Evaluation of `latticeUnifiedGap N d`. -/
theorem latticeUnifiedGap_def (N d : ℕ) :
    latticeUnifiedGap N d = min (chainSpectralGap N) (massConstantSq d) := by
  rfl

/-- The mass constant vanishes at `d = 2`. -/
@[simp]
theorem massConstantSq_two : massConstantSq 2 = 0 := by
  rw [massConstantSq, uncertaintyRatioSq_two, sub_self]

/-- The mass constant vanishes at `d = 3`. -/
@[simp]
theorem massConstantSq_three : massConstantSq 3 = 0 := by
  rw [massConstantSq, uncertaintyRatioSq_three, sub_self]

/-- Closed form of the mass constant at `d = 4`. -/
@[simp]
theorem massConstantSq_four : massConstantSq 4 = (94 - 42 * √5) / 5 := by
  rw [massConstantSq, uncertaintyRatioSq_four]
  ring

/-- The mass constant is positive for every `d ≥ 4` (`one_lt_uncertaintyRatioSq`). -/
theorem massConstantSq_pos {d : ℕ} (hd : 4 ≤ d) : 0 < massConstantSq d :=
  sub_pos.mpr (one_lt_uncertaintyRatioSq d hd)

/-- The mass constant vanishes exactly at `d = 2, 3`. -/
@[simp]
theorem massConstantSq_eq_zero_iff {d : ℕ} :
    massConstantSq d = 0 ↔ d = 2 ∨ d = 3 := by
  have h0 : massConstantSq 0 = 1 := by
    rw [massConstantSq_def, uncertaintyRatioSq_def, chainAngle_def]
    norm_num [Real.cos_pi, Real.sin_pi]
  have h1 : massConstantSq 1 = -1 := by
    rw [massConstantSq_def, uncertaintyRatioSq_def, chainAngle_def]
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
      exact (massConstantSq_pos h4).ne' h
  · rintro (rfl | rfl)
    exacts [massConstantSq_two, massConstantSq_three]

/-- The unified lattice gap is positive for `1 ≤ N` and `4 ≤ d`. -/
theorem latticeUnifiedGap_pos {N d : ℕ} (hN : 1 ≤ N) (hd : 4 ≤ d) :
    0 < latticeUnifiedGap N d :=
  lt_min (chainSpectralGap_pos hN) (massConstantSq_pos hd)

/-- At `N = d = 4` the mass constant is the smaller gap; positivity is `latticeUnifiedGap_pos`. -/
@[simp]
theorem latticeUnifiedGap_four_four : latticeUnifiedGap 4 4 = massConstantSq 4 := by
  have h5 : (2.2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [latticeUnifiedGap, chainSpectralGap_four]
  refine min_eq_right ?_
  rw [massConstantSq_four]
  linarith

/-- The closed form `1 / uncertaintyRatioSq d`, a function of the size `d` only. For `2 ≤ d` and
nonzero hopping it is the Mandelstam–Tamm / Cramér–Rao ratio `⟨J⟩² / (4 Var H · Var X)` of the
maximal-current state (physlib `TightBindingChain.mandelstamTammRatio_maxCurrentState`). -/
noncomputable def mandelstamTammRatio (d : ℕ) : ℝ := 1 / uncertaintyRatioSq d

/-- Evaluation of `mandelstamTammRatio d`. -/
theorem mandelstamTammRatio_def (d : ℕ) :
    mandelstamTammRatio d = 1 / uncertaintyRatioSq d := by
  rfl

/-- The closed form equals `1` at `d = 2`. -/
@[simp]
theorem mandelstamTammRatio_two : mandelstamTammRatio 2 = 1 := by
  rw [mandelstamTammRatio, uncertaintyRatioSq_two, div_one]

/-- The closed form equals `1` at `d = 3`. -/
@[simp]
theorem mandelstamTammRatio_three : mandelstamTammRatio 3 = 1 := by
  rw [mandelstamTammRatio, uncertaintyRatioSq_three, div_one]

/-- From `d = 4` on the closed form is below `1`. -/
theorem mandelstamTammRatio_lt_one {d : ℕ} (hd : 4 ≤ d) : mandelstamTammRatio d < 1 := by
  have h := one_lt_uncertaintyRatioSq d hd
  rw [mandelstamTammRatio]
  exact (div_lt_one (by linarith)).mpr h

/-- The deficit of the Mandelstam–Tamm ratio is the mass constant over `uncertaintyRatioSq d`
(for `uncertaintyRatioSq d ≠ 0`). -/
theorem one_sub_mandelstamTammRatio {d : ℕ} (hC : uncertaintyRatioSq d ≠ 0) :
    1 - mandelstamTammRatio d = massConstantSq d / uncertaintyRatioSq d := by
  simpa only [mandelstamTammRatio, massConstantSq] using (one_sub_div (a := (1 : ℝ)) hC)

end TauCeti.TightBinding
