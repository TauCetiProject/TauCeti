/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# Contraction of Paley–Walsh transforms

For `1 ≤ p ≤ ∞`, a bound for all deterministic phase transforms of a finite Paley–Walsh
path is also a bound for every deterministic transform with coefficients in the closed
scalar unit disk. The bound is unchanged, over both real and complex scalars. In particular
one may suppress arbitrary differences. Combining the bound equivalence with the independent
first-sign reduction also covers transforms of the initial value.

The bits only need to be a.e. measurable on a finite measure space; their independence and
fairness are unnecessary for contraction. The proof uses the phase contraction theorem
for finite families in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 281–285.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω 𝕂 E : Type*} [MeasurableSpace Ω] [RCLike 𝕂]
  [NormedAddCommGroup E] [NormedSpace 𝕂 E] {μ : Measure Ω} [IsFiniteMeasure μ]
  {r : ℕ → Ω → Bool}

/-- A common bound for phase transforms of a fixed finite zero-start Paley–Walsh path also
bounds every transform with coefficients in the closed unit disk, with no change in constant.
Only a.e. measurability of the bits before the fixed depth is needed, with no independence
or fairness assumption. -/
theorem eLpNorm_paleyWalshProcess_le_of_forall_norm_eq_one
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ)
    (hr : ∀ i < n, AEMeasurable (r i) μ) {B : ℝ≥0∞}
    (hB : ∀ c : ℕ → 𝕂, (∀ k, ‖c k‖ = 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤ B)
    {a : ℕ → 𝕂} (ha : ∀ k < n, ‖a k‖ ≤ 1) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ a k • v k e) n) p μ ≤ B := by
  rw [paleyWalshProcess_zero_smul_eq_sum]
  have hmem (i : Fin n) : MemLp (paleyWalshIncrement r v i) p μ := by
    rw [paleyWalshIncrement_eq_comp_bitPrefix]
    exact MemLp.of_discrete.comp_of_map
      (AEMeasurable.of_eval fun j ↦ by
        simpa only [bitPrefix_apply] using
          hr j (lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)))
  refine (eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (s := Finset.univ) (fun i _ ↦ hmem i) (C := B) (t := 1)
    (a := fun i ↦ a i) ?_ ?_).trans_eq (by simp)
  · intro ε hε
    let c (k : ℕ) : 𝕂 := if h : k < n then ε ⟨k, h⟩ else 1
    have hc (k : ℕ) : ‖c k‖ = 1 := by
      dsimp [c]
      split <;> simp [hε]
    have h := hB c hc
    rw [paleyWalshProcess_zero_smul_eq_sum] at h
    simpa [c] using h
  · exact fun i _ ↦ ha i i.isLt

/-- Testing deterministic phase coefficients or deterministic coefficients in the closed
unit disk gives the same bound on all finite zero-start Paley–Walsh paths. -/
theorem paleyWalshProcess_transform_bound_unitSphere_iff_unitClosedBall
    (hr : ∀ i, AEMeasurable (r i) μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (C : ℝ≥0∞) :
    (∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕂),
      (∀ k, ‖c k‖ = 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ) ↔
    (∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕂),
      (∀ k, ‖c k‖ ≤ 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ) := by
  constructor
  · intro h n v c hc
    exact eLpNorm_paleyWalshProcess_le_of_forall_norm_eq_one hp v n (fun i _ ↦ hr i) (h n v)
      (fun k _ ↦ hc k)
  · intro h n v c hc
    exact h n v c (fun k ↦ (hc k).le)

end TauCeti
