/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher

/-!
# Deterministic and randomized Paley–Walsh bounds

For each finite Paley–Walsh difference sequence, compare the Lᵖ seminorm `D` of its sum
with the seminorm `R` after independent fair real randomization. A uniform deterministic
real-sign bound `C` gives both `R ≤ C D` and `D ≤ C R`. Conversely, uniform bounds
`R ≤ A D` and `D ≤ B R` give the deterministic real-sign bound `B * A`.

The randomization uses a separate sign cube, and fixed real signs preserve its seminorm.
Only closure of the amplitude families under deterministic signs is needed: the bit
realization can be arbitrary, and no martingale or independence hypotheses are used in
these comparisons. On independent fair bits they give the two one-sided dyadic UMD tests.
They do not identify either one-sided dyadic test with its general-filtration counterpart.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  (r : ℕ → Ω → Bool) (n : ℕ) (p : ℝ≥0∞) (μ : Measure Ω)

omit [MeasurableSpace Ω] in
/-- The finite list of Paley–Walsh differences is closed under deterministic real signs.
Amplitudes beyond the specified horizon can be chosen to vanish. -/
private theorem exists_signed_amplitudes (v : (k : ℕ) → (Fin k → Bool) → E)
    (δ : Fin n → ℤˣ) :
    ∃ w : (k : ℕ) → (Fin k → Bool) → E,
      (fun (k : Fin n) ω ↦ paleyWalshIncrement r w k ω) =
        fun k ω ↦ δ k • paleyWalshIncrement r v k ω := by
  refine ⟨fun k e ↦ if h : k < n then δ ⟨k, h⟩ • v k e else 0, ?_⟩
  funext k ω
  simp only [paleyWalshIncrement_apply, dite_eq_left k.isLt]
  split <;> simp [smul_neg]

/-- A common deterministic real-sign bound gives both randomized inequalities with the
same constant, for each fixed depth and every amplitude family. -/
theorem paleyWalsh_randomized_bounds_of_sign_bound (hp : p ≠ 0) {C : ℝ≥0∞}
    (h : ∀ (v : (k : ℕ) → (Fin k → Bool) → E) (ε : Fin n → ℤˣ),
      eLpNorm (fun ω ↦ ∑ k : Fin n, ε k • paleyWalshIncrement r v k ω) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ)
    (v : (k : ℕ) → (Fin k → Bool) → E) :
    rademacherLpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ∧
      eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ≤
        C * rademacherLpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ := by
  refine ⟨rademacherLpNorm_le _ _ _ (h v), le_mul_rademacherLpNorm _ _ _ hp ?_⟩
  intro ε
  obtain ⟨w, hw⟩ := exists_signed_amplitudes r n v ε
  have hw' (k : Fin n) (ω : Ω) :
      paleyWalshIncrement r w k ω = ε k • paleyWalshIncrement r v k ω := congrFun (congrFun hw k) ω
  simpa only [hw', ← mul_smul, Int.units_mul_self, one_smul] using h w ε

/-- The product of the lower and upper randomized bounds controls every deterministic
real-sign transform, with no change in exponent. -/
theorem paleyWalsh_sign_bound_of_randomized_bounds {A B : ℝ≥0∞}
    (h : ∀ v : (k : ℕ) → (Fin k → Bool) → E,
      rademacherLpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ ≤
          A * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ∧
        eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ≤
          B * rademacherLpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ)
    (v : (k : ℕ) → (Fin k → Bool) → E) (ε : Fin n → ℤˣ) :
    eLpNorm (fun ω ↦ ∑ k : Fin n, ε k • paleyWalshIncrement r v k ω) p μ ≤
      (B * A) * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ := by
  obtain ⟨w, hw⟩ := exists_signed_amplitudes r n v ε
  have hw' (k : Fin n) (ω : Ω) :
      paleyWalshIncrement r w k ω = ε k • paleyWalshIncrement r v k ω := congrFun (congrFun hw k) ω
  have hlower := (h w).2
  simp only [hw', hw] at hlower
  rw [rademacherLpNorm_units_smul] at hlower
  exact hlower.trans <| (mul_le_mul_right (h v).1 B).trans_eq (mul_assoc _ _ _).symm

/-- A finite deterministic real-sign bound uniform over all depths exists exactly when
both one-sided randomized bounds do. Each constant is uniform over all amplitudes and depths. -/
theorem paleyWalsh_exists_sign_bound_iff_randomized_bounds (hp : p ≠ 0) :
    (∃ C : ℝ≥0, ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (ε : Fin n → ℤˣ),
      eLpNorm (fun ω ↦ ∑ k : Fin n, ε k • paleyWalshIncrement r v k ω) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ) ↔
    ∃ A B : ℝ≥0, ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
      rademacherLpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ ≤
          A * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ∧
        eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ≤
          B * rademacherLpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, C, fun n ↦ paleyWalsh_randomized_bounds_of_sign_bound r n p μ hp (hC n)⟩
  · rintro ⟨A, B, h⟩
    exact ⟨B * A, fun n v ε ↦ by simpa only [ENNReal.coe_mul] using
      paleyWalsh_sign_bound_of_randomized_bounds r n p μ (h n) v ε⟩

end TauCeti
