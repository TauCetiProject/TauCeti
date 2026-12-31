/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase
public import TauCeti.Analysis.SpecialFunctions.NegativeZero
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Identities
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Monotone
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive

/-!
# The real zeros of the Airy functions and the phases

All real zeros of `Ai`, `Ai′`, `Bi`, `Bi′` are negative. This file numbers them from `0` towards
`−∞`, as `a_k`, `a′_k`, `b_k`, `b′_k` with `k ≥ 1`, and shows that each of the four functions has
infinitely many. By the modulus–phase forms `Ai = M sin θ`, `Bi = M cos θ`, `Ai′ = N sin φ`,
`Bi′ = N cos φ` the zeros are the points where a phase takes a value in `π ℤ` or in `π/2 + π ℤ`.
On `(−∞, 0]` the phases are strictly decreasing, with `θ(0) = π/6` and `φ(0) = −π/6`, and they
tend to `+∞` at `−∞`: for `θ` since `θ′ = −1/(π M²)` and `M` is increasing, and for `φ` since
`0 < θ − φ < π`. So the zeros are met in the order of the multiples of `π`, and
(DLMF 9.9.1, 9.9.2)

`θ(a_k) = k π`,  `φ(a′_k) = (k − 1) π`,  `θ(b_k) = φ(b′_k) = (k − 1/2) π`.

## Main definitions

* `Real.airyAiZero`, `Real.airyAiDerivZero`, `Real.airyBiZero`, `Real.airyBiDerivZero`: the zeros
  `a_k`, `a′_k`, `b_k`, `b′_k`.

## Main results

* `TauCeti.neg_of_real_airyAi_eq_zero`: the real zeros of `Ai` are negative; the same holds for
  `Ai′`, `Bi` and `Bi′`.
* `TauCeti.airyPhase_sub_airyDerivPhase_mem_Ioo`: `0 < θ − φ < π` on `ℝ`.
* `TauCeti.tendsto_airyPhase_atBot`, `TauCeti.tendsto_airyDerivPhase_atBot`: the phases tend to
  `+∞` at `−∞`; `TauCeti.bijOn_airyPhase`, `TauCeti.bijOn_airyDerivPhase`: they map `(−∞, 0]`
  bijectively onto `[π/6, ∞)` and `[−π/6, ∞)`.
* `TauCeti.airyAiZero_spec`: `a_k` is a negative zero of `Ai` with exactly `k − 1` zeros in
  `(a_k, 0)`, and `TauCeti.eq_airyAiZero`: it is the only one.
* `TauCeti.strictAntiOn_airyAiZero`: the sequence `a_k`, `k ≥ 1`, is strictly decreasing, and
  `TauCeti.real_airyAi_eq_zero_iff`: it contains every real zero of `Ai`.
* `TauCeti.infinite_setOf_real_airyAi_eq_zero`: `Ai` has infinitely many real zeros. The last five
  statements are proved for `a′_k`, `b_k` and `b′_k` as well.
* `TauCeti.airyPhase_airyAiZero`: the phases at the zeros (DLMF 9.9.1, 9.9.2).
* `TauCeti.deriv_airyAi_airyAiZero`, `TauCeti.deriv_airyBi_airyBiZero`,
  `TauCeti.airyAi_airyAiDerivZero`, `TauCeti.airyBi_airyBiDerivZero`: the values of the companion
  functions at the zeros, in terms of the moduli (DLMF 9.9.3, 9.9.4).
* `TauCeti.airyAiZero_lt_airyBiZero`, `TauCeti.airyBiZero_add_one_lt_airyAiZero`:
  `b_{k+1} < a_k < b_k`, the zeros of `Ai` and `Bi` interlace.

## References

* NIST Digital Library of Mathematical Functions, §9.9(i)–(iii), <https://dlmf.nist.gov/9.9>.

The definitions and the statements on the enumeration and the phases are adapted from B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Zeros/RealAndAi.lean`
(`airyAiZero`, `airyAiDerivZero`, `airyBiZero`, `airyBiDerivZero`, `PhaseZeroData`). The limits
of the phases are obtained here from the monotonicity of `M` and from `0 < θ − φ < π`.
-/

public section

open Real Set Filter

namespace TauCeti

/-! ### The phases at `−∞` -/

/-- `0 < θ − φ < π` on the real line: `θ − φ` is continuous, it is `π/3` at `0`, and
`M N sin (θ − φ) = 1/π` never vanishes. -/
theorem airyPhase_sub_airyDerivPhase_mem_Ioo (x : ℝ) :
    Real.airyPhase x - Real.airyDerivPhase x ∈ Ioo 0 π := by
  have hc : Continuous fun t => Real.airyPhase t - Real.airyDerivPhase t :=
    differentiable_airyPhase.continuous.sub differentiable_airyDerivPhase.continuous
  have hs (t : ℝ) : Real.sin (Real.airyPhase t - Real.airyDerivPhase t) ≠ 0 := fun h => by
    simpa [h, Real.pi_ne_zero.symm] using airyModulus_mul_airyDerivModulus_mul_sin_sub t
  have h0 : Real.airyPhase 0 - Real.airyDerivPhase 0 = π / 3 := by
    rw [airyPhase_zero, airyDerivPhase_zero]; ring
  have hπ := Real.pi_pos
  constructor
  · refine isPreconnected_univ.lt_of_ne hc.continuousOn (fun t _ ht => hs t ?_)
      ⟨0, mem_univ _, ?_⟩ (mem_univ x)
    · rw [ht, Real.sin_zero]
    · simp only [h0]; positivity
  · refine isPreconnected_univ.gt_of_ne hc.continuousOn (fun t _ ht => hs t ?_)
      ⟨0, mem_univ _, ?_⟩ (mem_univ x)
    · rw [ht, Real.sin_pi]
    · simp only [h0]; linarith

/-- `θ(x) → +∞` as `x → −∞`. -/
theorem tendsto_airyPhase_atBot : Tendsto Real.airyPhase atBot atTop := by
  set c := (π * Real.airyModulus 0 ^ 2)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (mul_pos Real.pi_pos (pow_pos (Real.airyModulus_pos 0) 2))
  have h : ∀ x ≤ 0, π / 6 + c * -x ≤ Real.airyPhase x := fun x hx => by
    have h := (convex_Iic (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le (C := -c)
      differentiable_airyPhase.continuous.continuousOn
      differentiable_airyPhase.differentiableOn (fun t ht => ?_) x hx 0 self_mem_Iic hx
    · rw [airyPhase_zero] at h
      linarith
    · rw [interior_Iic, mem_Iio] at ht
      rw [(Real.hasDerivAt_airyPhase t).deriv, neg_le_neg_iff, hc]
      have hM := Real.airyModulus_pos t
      gcongr
      exact (strictMono_airyModulus ht).le
  refine tendsto_atTop_mono' _ ((eventually_le_atBot 0).mono h) ?_
  exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.const_mul_atTop hc0)

/-- `φ(x) → +∞` as `x → −∞`. -/
theorem tendsto_airyDerivPhase_atBot : Tendsto Real.airyDerivPhase atBot atTop :=
  tendsto_atTop_mono (fun x => by linarith [(airyPhase_sub_airyDerivPhase_mem_Ioo x).2])
    (tendsto_atTop_add_const_right _ (-π) tendsto_airyPhase_atBot)

/-- A continuous function that is strictly decreasing on `(−∞, b]` and tends to `+∞` at `−∞` maps
`(−∞, b]` bijectively onto `[g b, ∞)`. -/
private theorem bijOn_Iic_Ici {g : ℝ → ℝ} {b : ℝ} (hg : StrictAntiOn g (Iic b))
    (hc : ContinuousOn g (Iic b)) (ht : Tendsto g atBot atTop) :
    BijOn g (Iic b) (Ici (g b)) := by
  refine ⟨fun x hx => hg.antitoneOn hx self_mem_Iic hx, hg.injOn, fun y hy => ?_⟩
  obtain ⟨x, hxy, hx⟩ := ((ht.eventually_ge_atTop y).and (eventually_le_atBot b)).exists
  obtain ⟨t, htx, rfl⟩ := intermediate_value_Icc' hx (hc.mono Icc_subset_Iic_self) ⟨hy, hxy⟩
  exact ⟨t, htx.2, rfl⟩

/-- `θ` maps `(−∞, 0]` bijectively onto `[π/6, ∞)`. -/
theorem bijOn_airyPhase : BijOn Real.airyPhase (Iic 0) (Ici (π / 6)) := by
  simpa using bijOn_Iic_Ici (b := 0) (strictAnti_airyPhase.strictAntiOn _)
    differentiable_airyPhase.continuous.continuousOn tendsto_airyPhase_atBot

/-- `φ` maps `(−∞, 0]` bijectively onto `[−π/6, ∞)`. -/
theorem bijOn_airyDerivPhase : BijOn Real.airyDerivPhase (Iic 0) (Ici (-(π / 6))) := by
  simpa using bijOn_Iic_Ici strictAntiOn_airyDerivPhase
    differentiable_airyDerivPhase.continuous.continuousOn tendsto_airyDerivPhase_atBot

/-! ### Zeros of a function with a monotone phase -/

/-- Let `g` map `(−∞, 0]` onto `[g 0, ∞)` and be strictly decreasing there, and let `f` vanish
exactly where `sin (g − c)` does, with `c ≤ g 0 < c + π`. Then the negative zeros of `f` are the
values of a strictly decreasing sequence `a`, with `g (a j) = c + (j + 1) π`. -/
private theorem exists_strictAnti_zeros {f g : ℝ → ℝ} {c : ℝ} (hg : StrictAntiOn g (Iic 0))
    (hb : BijOn g (Iic 0) (Ici (g 0))) (hc : c ≤ g 0) (hc' : g 0 < c + π)
    (hf : ∀ x, f x = 0 ↔ Real.sin (g x - c) = 0) :
    ∃ a : ℕ → ℝ, StrictAnti a ∧ (∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) ∧
      ∀ j, g (a j) = c + (j + 1) * π := by
  have hπ := Real.pi_pos
  have hlvl (j : ℕ) : g 0 < c + (j + 1) * π := by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  choose a ha0 hga using fun j : ℕ => hb.surjOn (hlvl j).le
  refine ⟨a, fun i j hij => ?_, fun x => ⟨fun ⟨hx, hfx⟩ => ?_, ?_⟩, hga⟩
  · rw [← hg.lt_iff_gt (ha0 i) (ha0 j), hga, hga]
    gcongr
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ((hf x).1 hfx)
    have h0 : 0 < (n : ℝ) * π := by
      rw [hn]; linarith [hg hx.le self_mem_Iic hx]
    have hn0 : 0 < n := by exact_mod_cast pos_of_mul_pos_left h0 hπ.le
    obtain ⟨j, rfl⟩ := Int.eq_succ_of_zero_lt hn0
    refine ⟨j, hg.injOn (ha0 j) hx.le ?_⟩
    push_cast at hn
    rw [hga]; linarith
  · rintro ⟨j, rfl⟩
    refine ⟨lt_of_le_of_ne (ha0 j) fun h => (hlvl j).ne ?_, (hf _).2 ?_⟩
    · rw [← hga, h]
    · rw [hga, add_sub_cancel_left]
      exact_mod_cast Real.sin_nat_mul_pi (j + 1)

/-- The zeros of `Ai` as a sequence, with the phase `θ`. -/
private theorem exists_zeros_airyAi : ∃ a : ℕ → ℝ, StrictAnti a ∧
    (∀ x, x < 0 ∧ Real.airyAi x = 0 ↔ ∃ j, a j = x) ∧
      ∀ j, Real.airyPhase (a j) = 0 + (j + 1) * π := by
  have hπ := Real.pi_pos
  refine exists_strictAnti_zeros (strictAnti_airyPhase.strictAntiOn _)
    (by simpa using bijOn_airyPhase) ?_ ?_ fun x => ?_
  · rw [airyPhase_zero]; positivity
  · rw [airyPhase_zero]; linarith
  · rw [real_airyAi_eq_modulus_mul_sin, sub_zero, mul_eq_zero,
      or_iff_right (Real.airyModulus_pos x).ne']

/-- The zeros of `Bi` as a sequence, with the phase `θ`. -/
private theorem exists_zeros_airyBi : ∃ a : ℕ → ℝ, StrictAnti a ∧
    (∀ x, x < 0 ∧ Real.airyBi x = 0 ↔ ∃ j, a j = x) ∧
      ∀ j, Real.airyPhase (a j) = -(π / 2) + (j + 1) * π := by
  have hπ := Real.pi_pos
  refine exists_strictAnti_zeros (strictAnti_airyPhase.strictAntiOn _)
    (by simpa using bijOn_airyPhase) ?_ ?_ fun x => ?_
  · rw [airyPhase_zero]; linarith
  · rw [airyPhase_zero]; linarith
  · rw [real_airyBi_eq_modulus_mul_cos, sub_neg_eq_add, Real.sin_add_pi_div_two, mul_eq_zero,
      or_iff_right (Real.airyModulus_pos x).ne']

/-- The negative zeros of `Ai′` as a sequence, with the phase `φ`. -/
private theorem exists_zeros_deriv_airyAi : ∃ a : ℕ → ℝ, StrictAnti a ∧
    (∀ x, x < 0 ∧ deriv Real.airyAi x = 0 ↔ ∃ j, a j = x) ∧
      ∀ j, Real.airyDerivPhase (a j) = -π + (j + 1) * π := by
  have hπ := Real.pi_pos
  refine exists_strictAnti_zeros strictAntiOn_airyDerivPhase
    (by simpa using bijOn_airyDerivPhase) ?_ ?_ fun x => ?_
  · rw [airyDerivPhase_zero]; linarith
  · rw [airyDerivPhase_zero]; linarith
  · rw [deriv_real_airyAi_eq_derivModulus_mul_sin, sub_neg_eq_add, Real.sin_add_pi, neg_eq_zero,
      mul_eq_zero, or_iff_right (Real.airyDerivModulus_pos x).ne']

/-- The negative zeros of `Bi′` as a sequence, with the phase `φ`. -/
private theorem exists_zeros_deriv_airyBi : ∃ a : ℕ → ℝ, StrictAnti a ∧
    (∀ x, x < 0 ∧ deriv Real.airyBi x = 0 ↔ ∃ j, a j = x) ∧
      ∀ j, Real.airyDerivPhase (a j) = -(π / 2) + (j + 1) * π := by
  have hπ := Real.pi_pos
  refine exists_strictAnti_zeros strictAntiOn_airyDerivPhase
    (by simpa using bijOn_airyDerivPhase) ?_ ?_ fun x => ?_
  · rw [airyDerivPhase_zero]; linarith
  · rw [airyDerivPhase_zero]; linarith
  · rw [deriv_real_airyBi_eq_derivModulus_mul_cos, sub_neg_eq_add, Real.sin_add_pi_div_two,
      mul_eq_zero, or_iff_right (Real.airyDerivModulus_pos x).ne']

/-! ### The zeros and their enumeration -/

/-- The zeros `a_k` of `Ai`, `k ≥ 1`, numbered from `0` towards `−∞`. -/
noncomputable def _root_.Real.airyAiZero (k : ℕ) : ℝ := Real.negativeZero Real.airyAi k

/-- The zeros `a′_k` of `Ai′`, `k ≥ 1`, numbered from `0` towards `−∞`. -/
noncomputable def _root_.Real.airyAiDerivZero (k : ℕ) : ℝ :=
  Real.negativeZero (deriv Real.airyAi) k

/-- The real zeros `b_k` of `Bi`, `k ≥ 1`, numbered from `0` towards `−∞`. -/
noncomputable def _root_.Real.airyBiZero (k : ℕ) : ℝ := Real.negativeZero Real.airyBi k

/-- The real zeros `b′_k` of `Bi′`, `k ≥ 1`, numbered from `0` towards `−∞`. -/
noncomputable def _root_.Real.airyBiDerivZero (k : ℕ) : ℝ :=
  Real.negativeZero (deriv Real.airyBi) k

/-- The defining expression of `Real.airyAiZero`. -/
theorem _root_.Real.airyAiZero_def (k : ℕ) :
    Real.airyAiZero k = Real.negativeZero Real.airyAi k := (rfl)

/-- The defining expression of `Real.airyAiDerivZero`. -/
theorem _root_.Real.airyAiDerivZero_def (k : ℕ) :
    Real.airyAiDerivZero k = Real.negativeZero (deriv Real.airyAi) k := (rfl)

/-- The defining expression of `Real.airyBiZero`. -/
theorem _root_.Real.airyBiZero_def (k : ℕ) :
    Real.airyBiZero k = Real.negativeZero Real.airyBi k := (rfl)

/-- The defining expression of `Real.airyBiDerivZero`. -/
theorem _root_.Real.airyBiDerivZero_def (k : ℕ) :
    Real.airyBiDerivZero k = Real.negativeZero (deriv Real.airyBi) k := (rfl)

/-- The real zeros of `Ai` are negative. -/
theorem neg_of_real_airyAi_eq_zero {x : ℝ} (hx : Real.airyAi x = 0) : x < 0 :=
  lt_of_not_ge fun h => (Real.airyAi_pos h).ne' hx

/-- The real zeros of `Ai′` are negative. -/
theorem neg_of_deriv_real_airyAi_eq_zero {x : ℝ} (hx : deriv Real.airyAi x = 0) : x < 0 :=
  lt_of_not_ge fun h => (Real.deriv_airyAi_neg h).ne hx

/-- The real zeros of `Bi` are negative. -/
theorem neg_of_real_airyBi_eq_zero {x : ℝ} (hx : Real.airyBi x = 0) : x < 0 :=
  lt_of_not_ge fun h => (Real.airyBi_pos h).ne' hx

/-- The real zeros of `Bi′` are negative. -/
theorem neg_of_deriv_real_airyBi_eq_zero {x : ℝ} (hx : deriv Real.airyBi x = 0) : x < 0 :=
  lt_of_not_ge fun h => (Real.deriv_airyBi_pos h).ne' hx

/-- `a_k` is a negative zero of `Ai`, with exactly `k − 1` zeros in `(a_k, 0)`. -/
theorem airyAiZero_spec (k : ℕ) :
    Real.airyAiZero k < 0 ∧ Real.airyAi (Real.airyAiZero k) = 0 ∧
      {y : ℝ | Real.airyAiZero k < y ∧ y < 0 ∧ Real.airyAi y = 0}.ncard = k - 1 := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyAi
  exact Real.negativeZero_spec ha hS k

/-- `a_k` is the only real zero of `Ai` with exactly `k − 1` zeros between it and `0`. -/
theorem eq_airyAiZero {k : ℕ} {x : ℝ} (hfx : Real.airyAi x = 0)
    (hk : {y : ℝ | x < y ∧ y < 0 ∧ Real.airyAi y = 0}.ncard = k - 1) : x = Real.airyAiZero k := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyAi
  exact Real.eq_negativeZero ha hS (neg_of_real_airyAi_eq_zero hfx) hfx hk

/-- `a_k` is strictly decreasing in `k ≥ 1`. -/
theorem strictAntiOn_airyAiZero : StrictAntiOn Real.airyAiZero (Ici 1) := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyAi
  exact Real.strictAntiOn_negativeZero ha hS

/-- The real zeros of `Ai` are the numbers `a_k`, `k ≥ 1`. -/
theorem real_airyAi_eq_zero_iff {x : ℝ} :
    Real.airyAi x = 0 ↔ ∃ k, 1 ≤ k ∧ Real.airyAiZero k = x := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyAi
  exact Iff.trans ⟨fun hx => ⟨neg_of_real_airyAi_eq_zero hx, hx⟩, And.right⟩
    (Real.exists_negativeZero_eq_iff ha hS).symm

/-- `Ai` has infinitely many real zeros. -/
theorem infinite_setOf_real_airyAi_eq_zero : {x | Real.airyAi x = 0}.Infinite := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyAi
  exact Real.infinite_setOf_eq_zero_of_strictAnti ha hS

/-- `a′_k` is a negative zero of `Ai′`, with exactly `k − 1` zeros in `(a′_k, 0)`. -/
theorem airyAiDerivZero_spec (k : ℕ) :
    Real.airyAiDerivZero k < 0 ∧ deriv Real.airyAi (Real.airyAiDerivZero k) = 0 ∧
      {y : ℝ | Real.airyAiDerivZero k < y ∧ y < 0 ∧ deriv Real.airyAi y = 0}.ncard = k - 1 := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyAi
  exact Real.negativeZero_spec ha hS k

/-- `a′_k` is the only real zero of `Ai′` with exactly `k − 1` zeros between it and `0`. -/
theorem eq_airyAiDerivZero {k : ℕ} {x : ℝ} (hfx : deriv Real.airyAi x = 0)
    (hk : {y : ℝ | x < y ∧ y < 0 ∧ deriv Real.airyAi y = 0}.ncard = k - 1) :
    x = Real.airyAiDerivZero k := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyAi
  exact Real.eq_negativeZero ha hS (neg_of_deriv_real_airyAi_eq_zero hfx) hfx hk

/-- `a′_k` is strictly decreasing in `k ≥ 1`. -/
theorem strictAntiOn_airyAiDerivZero : StrictAntiOn Real.airyAiDerivZero (Ici 1) := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyAi
  exact Real.strictAntiOn_negativeZero ha hS

/-- The real zeros of `Ai′` are the numbers `a′_k`, `k ≥ 1`. -/
theorem deriv_real_airyAi_eq_zero_iff {x : ℝ} :
    deriv Real.airyAi x = 0 ↔ ∃ k, 1 ≤ k ∧ Real.airyAiDerivZero k = x := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyAi
  exact Iff.trans ⟨fun hx => ⟨neg_of_deriv_real_airyAi_eq_zero hx, hx⟩, And.right⟩
    (Real.exists_negativeZero_eq_iff ha hS).symm

/-- `Ai′` has infinitely many real zeros. -/
theorem infinite_setOf_deriv_real_airyAi_eq_zero : {x | deriv Real.airyAi x = 0}.Infinite := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyAi
  exact Real.infinite_setOf_eq_zero_of_strictAnti ha hS

/-- `b_k` is a negative zero of `Bi`, with exactly `k − 1` zeros in `(b_k, 0)`. -/
theorem airyBiZero_spec (k : ℕ) :
    Real.airyBiZero k < 0 ∧ Real.airyBi (Real.airyBiZero k) = 0 ∧
      {y : ℝ | Real.airyBiZero k < y ∧ y < 0 ∧ Real.airyBi y = 0}.ncard = k - 1 := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyBi
  exact Real.negativeZero_spec ha hS k

/-- `b_k` is the only real zero of `Bi` with exactly `k − 1` zeros between it and `0`. -/
theorem eq_airyBiZero {k : ℕ} {x : ℝ} (hfx : Real.airyBi x = 0)
    (hk : {y : ℝ | x < y ∧ y < 0 ∧ Real.airyBi y = 0}.ncard = k - 1) : x = Real.airyBiZero k := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyBi
  exact Real.eq_negativeZero ha hS (neg_of_real_airyBi_eq_zero hfx) hfx hk

/-- `b_k` is strictly decreasing in `k ≥ 1`. -/
theorem strictAntiOn_airyBiZero : StrictAntiOn Real.airyBiZero (Ici 1) := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyBi
  exact Real.strictAntiOn_negativeZero ha hS

/-- The real zeros of `Bi` are the numbers `b_k`, `k ≥ 1`. -/
theorem real_airyBi_eq_zero_iff {x : ℝ} :
    Real.airyBi x = 0 ↔ ∃ k, 1 ≤ k ∧ Real.airyBiZero k = x := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyBi
  exact Iff.trans ⟨fun hx => ⟨neg_of_real_airyBi_eq_zero hx, hx⟩, And.right⟩
    (Real.exists_negativeZero_eq_iff ha hS).symm

/-- `Bi` has infinitely many real zeros. -/
theorem infinite_setOf_real_airyBi_eq_zero : {x | Real.airyBi x = 0}.Infinite := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_airyBi
  exact Real.infinite_setOf_eq_zero_of_strictAnti ha hS

/-- `b′_k` is a negative zero of `Bi′`, with exactly `k − 1` zeros in `(b′_k, 0)`. -/
theorem airyBiDerivZero_spec (k : ℕ) :
    Real.airyBiDerivZero k < 0 ∧ deriv Real.airyBi (Real.airyBiDerivZero k) = 0 ∧
      {y : ℝ | Real.airyBiDerivZero k < y ∧ y < 0 ∧ deriv Real.airyBi y = 0}.ncard = k - 1 := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyBi
  exact Real.negativeZero_spec ha hS k

/-- `b′_k` is the only real zero of `Bi′` with exactly `k − 1` zeros between it and `0`. -/
theorem eq_airyBiDerivZero {k : ℕ} {x : ℝ} (hfx : deriv Real.airyBi x = 0)
    (hk : {y : ℝ | x < y ∧ y < 0 ∧ deriv Real.airyBi y = 0}.ncard = k - 1) :
    x = Real.airyBiDerivZero k := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyBi
  exact Real.eq_negativeZero ha hS (neg_of_deriv_real_airyBi_eq_zero hfx) hfx hk

/-- `b′_k` is strictly decreasing in `k ≥ 1`. -/
theorem strictAntiOn_airyBiDerivZero : StrictAntiOn Real.airyBiDerivZero (Ici 1) := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyBi
  exact Real.strictAntiOn_negativeZero ha hS

/-- The real zeros of `Bi′` are the numbers `b′_k`, `k ≥ 1`. -/
theorem deriv_real_airyBi_eq_zero_iff {x : ℝ} :
    deriv Real.airyBi x = 0 ↔ ∃ k, 1 ≤ k ∧ Real.airyBiDerivZero k = x := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyBi
  exact Iff.trans ⟨fun hx => ⟨neg_of_deriv_real_airyBi_eq_zero hx, hx⟩, And.right⟩
    (Real.exists_negativeZero_eq_iff ha hS).symm

/-- `Bi′` has infinitely many real zeros. -/
theorem infinite_setOf_deriv_real_airyBi_eq_zero : {x | deriv Real.airyBi x = 0}.Infinite := by
  obtain ⟨a, ha, hS, -⟩ := exists_zeros_deriv_airyBi
  exact Real.infinite_setOf_eq_zero_of_strictAnti ha hS

/-! ### The phases at the zeros -/

/-- **DLMF 9.9.1, 9.9.2**: the phases at the real zeros of the Airy functions are
`θ(a_k) = k π`, `φ(a′_k) = (k − 1) π` and `θ(b_k) = φ(b′_k) = (k − 1/2) π`, for `k ≥ 1`. -/
theorem airyPhase_airyAiZero {k : ℕ} (hk : 1 ≤ k) :
    Real.airyPhase (Real.airyAiZero k) = k * π ∧
      Real.airyDerivPhase (Real.airyAiDerivZero k) = (k - 1) * π ∧
      Real.airyPhase (Real.airyBiZero k) = (k - 1 / 2) * π ∧
      Real.airyDerivPhase (Real.airyBiDerivZero k) = (k - 1 / 2) * π := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨a, ha, hS, hθ⟩ := exists_zeros_airyAi
  obtain ⟨a', ha', hS', hφ⟩ := exists_zeros_deriv_airyAi
  obtain ⟨b, hb, hT, hθb⟩ := exists_zeros_airyBi
  obtain ⟨b', hb', hT', hφb⟩ := exists_zeros_deriv_airyBi
  rw [Real.airyAiZero_def, Real.airyAiDerivZero_def, Real.airyBiZero_def, Real.airyBiDerivZero_def,
    Real.negativeZero_add_one ha hS, Real.negativeZero_add_one ha' hS',
    Real.negativeZero_add_one hb hT, Real.negativeZero_add_one hb' hT', hθ, hφ, hθb, hφb]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- `sin ((k − 1/2) π) = (−1)^{k−1}` for `k ≥ 1`. -/
private theorem sin_sub_half_mul_pi {k : ℕ} (hk : 1 ≤ k) :
    Real.sin ((k - 1 / 2) * π) = (-1) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show ((j + 1 : ℕ) - 1 / 2 : ℝ) * π = j * π + π / 2 by push_cast; ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, Nat.add_sub_cancel]

/-- If `u · (−1)ⁿ m = 1/π`, then `u = (−1)ⁿ/(π m)`. -/
private theorem eq_neg_one_pow_div {u m : ℝ} {n : ℕ} (h : u * (m * (-1) ^ n) = π⁻¹) :
    u = (-1) ^ n / (π * m) := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp [Real.pi_ne_zero.symm] at h
  have h1 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [← div_div, div_eq_mul_inv _ π, ← h, eq_div_iff hm]
  linear_combination -(u * m) * h1

/-- **DLMF 9.9.3**: `Ai′(a_k) = (−1)^{k−1}/(π M(a_k))`. The index `0` stands for `1`, so
the statement holds for all `k`. -/
theorem deriv_airyAi_airyAiZero (k : ℕ) :
    deriv Real.airyAi (Real.airyAiZero k) =
      (-1) ^ (k - 1) / (π * Real.airyModulus (Real.airyAiZero k)) := by
  wlog hk : 1 ≤ k generalizing k
  · obtain rfl : k = 0 := by lia
    simpa [Real.airyAiZero_def] using this 1 le_rfl
  have hW := Real.wronskian_airyAi_airyBi (Real.airyAiZero k)
  rw [(airyAiZero_spec k).2.1, real_airyBi_eq_modulus_mul_cos, (airyPhase_airyAiZero hk).1,
    Real.cos_nat_mul_pi, ← mul_pow_sub_one (by lia : k ≠ 0)] at hW
  exact eq_neg_one_pow_div (by linear_combination hW)

/-- **DLMF 9.9.3**: `Bi′(b_k) = (−1)^{k−1}/(π M(b_k))`. The index `0` stands for `1`, so
the statement holds for all `k`. -/
theorem deriv_airyBi_airyBiZero (k : ℕ) :
    deriv Real.airyBi (Real.airyBiZero k) =
      (-1) ^ (k - 1) / (π * Real.airyModulus (Real.airyBiZero k)) := by
  wlog hk : 1 ≤ k generalizing k
  · obtain rfl : k = 0 := by lia
    simpa [Real.airyBiZero_def] using this 1 le_rfl
  have hW := Real.wronskian_airyAi_airyBi (Real.airyBiZero k)
  rw [(airyBiZero_spec k).2.1, real_airyAi_eq_modulus_mul_sin, (airyPhase_airyAiZero hk).2.2.1,
    sin_sub_half_mul_pi hk] at hW
  exact eq_neg_one_pow_div (by linear_combination hW)

/-- **DLMF 9.9.4**: `Ai(a′_k) = (−1)^{k−1}/(π N(a′_k))`. The index `0` stands for `1`, so
the statement holds for all `k`. -/
theorem airyAi_airyAiDerivZero (k : ℕ) :
    Real.airyAi (Real.airyAiDerivZero k) =
      (-1) ^ (k - 1) / (π * Real.airyDerivModulus (Real.airyAiDerivZero k)) := by
  wlog hk : 1 ≤ k generalizing k
  · obtain rfl : k = 0 := by lia
    simpa [Real.airyAiDerivZero_def] using this 1 le_rfl
  have hW := Real.wronskian_airyAi_airyBi (Real.airyAiDerivZero k)
  rw [(airyAiDerivZero_spec k).2.1, deriv_real_airyBi_eq_derivModulus_mul_cos,
    (airyPhase_airyAiZero hk).2.1, ← Nat.cast_pred hk, Real.cos_nat_mul_pi] at hW
  exact eq_neg_one_pow_div (by linear_combination hW)

/-- **DLMF 9.9.4**: `Bi(b′_k) = (−1)^k/(π N(b′_k))` for `k ≥ 1`. -/
theorem airyBi_airyBiDerivZero {k : ℕ} (hk : 1 ≤ k) :
    Real.airyBi (Real.airyBiDerivZero k) =
      (-1) ^ k / (π * Real.airyDerivModulus (Real.airyBiDerivZero k)) := by
  have hW := Real.wronskian_airyAi_airyBi (Real.airyBiDerivZero k)
  rw [(airyBiDerivZero_spec k).2.1, deriv_real_airyAi_eq_derivModulus_mul_sin,
    (airyPhase_airyAiZero hk).2.2.2, sin_sub_half_mul_pi hk] at hW
  refine eq_neg_one_pow_div ?_
  rw [← mul_pow_sub_one (by lia : k ≠ 0)]
  linear_combination hW

/-! ### Interlacing -/

/-- `a_k < b_k` for `k ≥ 1`: the phase `θ` is `k π` at `a_k` and `(k − 1/2) π` at `b_k`. The index
`0` stands for `1`, so the statement holds for all `k`. -/
theorem airyAiZero_lt_airyBiZero (k : ℕ) : Real.airyAiZero k < Real.airyBiZero k := by
  wlog hk : 1 ≤ k generalizing k
  · obtain rfl : k = 0 := by lia
    simpa [Real.airyAiZero_def, Real.airyBiZero_def] using this 1 le_rfl
  rw [← strictAnti_airyPhase.lt_iff_gt, (airyPhase_airyAiZero hk).1,
    (airyPhase_airyAiZero hk).2.2.1]
  gcongr
  linarith

/-- `b_{k+1} < a_k` for `k ≥ 1`: the phase `θ` is `(k + 1/2) π` at `b_{k+1}` and `k π` at `a_k`.
With `TauCeti.airyAiZero_lt_airyBiZero`, the zeros of `Ai` and `Bi` interlace. -/
theorem airyBiZero_add_one_lt_airyAiZero {k : ℕ} (hk : 1 ≤ k) :
    Real.airyBiZero (k + 1) < Real.airyAiZero k := by
  rw [← strictAnti_airyPhase.lt_iff_gt, (airyPhase_airyAiZero hk).1,
    (airyPhase_airyAiZero k.succ_pos).2.2.1]
  gcongr
  push_cast
  linarith

end TauCeti
