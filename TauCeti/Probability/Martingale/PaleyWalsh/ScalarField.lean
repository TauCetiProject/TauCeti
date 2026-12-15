/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import Mathlib.Analysis.Normed.Ring.Int
import TauCeti.MeasureTheory.Function.LpSeminorm.ComplexSign

/-!
# Real and complex Paley–Walsh transform bounds

On a complex seminormed space, for `1 ≤ p ≤ ∞`, a deterministic real-sign bound `C`
for Paley–Walsh paths started at zero gives a bound `(π / 2) * C` for complex coefficients
in the closed unit disk.
Conversely, a complex unit-disk bound includes all real signs without loss. Thus the
existence of a finite bound is independent of whether the scalar multipliers are real
signs or complex contractions. The real-sign test uses `ℤˣ`, acting by `±1`; it depends
only on the underlying real space.

These are comparisons of finite path tests. They do not assert transfer to general
filtrations or identify the individual one-sided randomized dyadic constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, especially the real/complex comparison on p. 301.
-/

public section

open MeasureTheory
open scoped Real ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure Ω} {r : ℕ → Ω → Bool} {p C : ℝ≥0∞}

/-- For a fixed finite Paley–Walsh path started at zero and `1 ≤ p ≤ ∞`, a real-sign
transform bound implies the complex unit-disk transform bound at cost `π / 2`.
No hypothesis on the law of the bits is needed. -/
theorem eLpNorm_paleyWalshProcess_smul_le_pi_div_two_mul
    (hp : 1 ≤ p) (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E)
    (hC : ∀ ε : ℕ → ℤˣ,
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ ε k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ)
    {c : ℕ → ℂ} (hc : ∀ k < n, ‖c k‖ ≤ 1) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
      (ENNReal.ofReal (π / 2) * C) * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  have hsum {S : Type} [DistribSMul S E] (a : ℕ → S) :
      paleyWalshProcess r 0 (fun k e ↦ a k • v k e) n =
        ∑ k ∈ Finset.range n, a k • paleyWalshIncrement r v k := by
    ext ω
    simp only [paleyWalshProcess_apply, Int.toNat_natCast, zero_add,
      paleyWalshIncrement_apply, Pi.smul_apply, Finset.sum_apply, smul_ite, smul_neg]
  rw [hsum c, mul_assoc]
  refine eLpNorm_sum_smul_le_pi_div_two_mul_of_forall_units_smul_le hp
    (fun k ↦ paleyWalshIncrement r v k) ?_ (fun k hk ↦ hc k (Finset.mem_range.1 hk))
  intro ε
  simpa only [hsum ε] using hC ε

/-- For a fixed finite Paley–Walsh path started at zero, a complex unit-disk transform
bound gives a real-sign transform bound with the same constant, at every exponent. -/
theorem eLpNorm_paleyWalshProcess_units_smul_le_of_forall_complex_smul_le
    (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E)
    (hC : ∀ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ) (ε : ℕ → ℤˣ) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ ε k • v k e) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  have hc (k : ℕ) : ‖((ε k : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.norm_eq_abs, Int.norm_coe_units]
  simpa only [Int.cast_smul_eq_zsmul, Units.smul_def] using
    hC (fun k ↦ ((ε k : ℤ) : ℂ)) hc

/-- Finite real-sign Paley–Walsh transform bounds exist if and only if finite complex
unit-disk transform bounds exist, for paths started at zero and `1 ≤ p ≤ ∞`.
The forward implication costs at most `π / 2`, while
the reverse implication preserves the bound. This applies to any fixed realization of
the bits, in particular independent fair bits. -/
theorem paleyWalshProcess_exists_transform_bound_units_iff_complex (hp : 1 ≤ p) :
    (∃ C : ℝ≥0, ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (ε : ℕ → ℤˣ),
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ ε k • v k e) n) p μ ≤
        (C : ℝ≥0∞) * eLpNorm (paleyWalshProcess r 0 v n) p μ) ↔
    (∃ C : ℝ≥0, ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → ℂ),
      (∀ k, ‖c k‖ ≤ 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        (C : ℝ≥0∞) * eLpNorm (paleyWalshProcess r 0 v n) p μ) := by
  constructor
  · rintro ⟨C, hC⟩
    let K : ℝ≥0 := ⟨π / 2, by positivity⟩
    have hK : (K : ℝ≥0∞) = ENNReal.ofReal (π / 2) := ENNReal.coe_nnreal_eq K
    refine ⟨K * C, fun n v c hc ↦ ?_⟩
    rw [ENNReal.coe_mul, hK]
    exact eLpNorm_paleyWalshProcess_smul_le_pi_div_two_mul hp n v (hC n v) (fun k _ ↦ hc k)
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n v ε ↦ ?_⟩
    exact eLpNorm_paleyWalshProcess_units_smul_le_of_forall_complex_smul_le n v (hC n v) ε

end TauCeti
