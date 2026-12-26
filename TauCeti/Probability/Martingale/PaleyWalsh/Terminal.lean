/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.InitialValue
public import TauCeti.MeasureTheory.Function.LpSeminorm.Norm.Basic

/-!
# Terminal-denominator tests for Paley–Walsh transforms

A deterministic scalar transform of the differences of a Paley–Walsh path can be measured
against either the sum of its differences or its full terminal value, including an arbitrary
initial value. The two uniform tests have exactly the same admissible constants when
`1 ≤ p ≤ ∞` and the finite prefix laws of the bits are shift-invariant. Independent fair bits
satisfy this law condition. The allowed coefficient set can be any set containing ±1,
including the unit sphere and closed unit disk.

Together with the initial-value reduction, this identifies the difference-only,
terminal-denominator and initial-value transform tests. No completeness or integrability
assumption on the fibre is needed, and the bound may be infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §4.2, pp. 281–285.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E 𝕂 : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}
  [RCLike 𝕂] [SeminormedAddCommGroup E] [NormedSpace 𝕂 E]

/-- A uniform deterministic scalar-transform bound for zero-start Paley–Walsh paths is
equivalent to the same bound measured against the full terminal value of a path with an
arbitrary initial value. The numerator transforms only the differences. The finite prefix
laws must be shift-invariant, as they are for independent fair bits. The coefficient set `S`
must contain ±1. The phase test is the specialization `S = {a : 𝕂 | ‖a‖ = 1}`; the closed-unit-disk
test is the specialization `S = {a : 𝕂 | ‖a‖ ≤ 1}`. -/
theorem paleyWalshProcess_transform_bound_zero_start_iff_terminal_denominator
    (hlaw : ∀ n, IdentDistrib (bitPrefix (fun k ↦ r (k + 1)) n) (bitPrefix r n) μ μ)
    (S : Set 𝕂) (hpos : (1 : 𝕂) ∈ S) (hneg : (-1 : 𝕂) ∈ S)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (C : ℝ≥0∞) :
    (∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕂),
      (∀ k, c k ∈ S) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ) ↔
    (∀ (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕂),
      (∀ k, c k ∈ S) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r x v n) p μ) := by
  constructor
  · intro h n x v c hc
    have hI := (paleyWalshProcess_transform_bound_zero_start_iff_with_initial_value
      hlaw S p C).mp h
    have hbound (a : 𝕂) (ha : a ∈ S) :
        eLpNorm (paleyWalshProcess r (a • x) (fun k e ↦ c k • v k e) n) p μ ≤
          C * eLpNorm (paleyWalshProcess r x v n) p μ := by
      simpa using hI n x v (fun k ↦ if k = 0 then a else c (k - 1))
        (fun k ↦ by by_cases hk : k = 0 <;> simp [hk, ha, hc])
    have hsum :
        paleyWalshProcess r x (fun k e ↦ c k • v k e) n +
          paleyWalshProcess r (-x) (fun k e ↦ c k • v k e) n =
        (2 : 𝕂) • paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n := by
      ext ω
      simp only [Pi.add_apply, Pi.smul_apply, paleyWalshProcess_apply, zero_add, two_smul]
      abel
    have hmeas := aestronglyMeasurable_paleyWalshProcess_of_aemeasurable_bitPrefix
      (0 : E) (fun k e ↦ c k • v k e) n (by simpa using (hlaw n).aemeasurable_snd)
    have htwo :
        2 * eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
          2 * (C * eLpNorm (paleyWalshProcess r x v n) p μ) := by
      calc
        _ = eLpNorm (paleyWalshProcess r x (fun k e ↦ c k • v k e) n +
            paleyWalshProcess r (-x) (fun k e ↦ c k • v k e) n) p μ := by
          -- Real-valued norms allow the fibre itself to be only seminormed.
          rw [hsum, ← eLpNorm_norm_of_seminormedAddGroup _ (hmeas.const_smul (2 : 𝕂)),
            ← eLpNorm_norm_of_seminormedAddGroup _ hmeas]
          simpa [Pi.smul_def, smul_eq_mul, norm_smul, RCLike.norm_two, eNorm_eq_nnNorm] using
            (eLpNorm_const_smul (2 : ℝ)
              (fun ω ↦ ‖paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n ω‖) p μ).symm
        _ ≤ _ := (eLpNorm_add_le hp).trans <| by
          simpa [two_mul] using add_le_add (hbound 1 hpos) (hbound (-1) hneg)
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num)).mp htwo
  · intro h n v c hc
    exact h n 0 v c hc

end TauCeti
