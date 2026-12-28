/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import TauCeti.LinearAlgebra.Matrix.Hankel.Hamburger
import TauCeti.MeasureTheory.Integral.Bochner.Markov

/-!
# The moment problem on a compact interval

For `a ≤ b`, a real sequence `m` is the moment sequence of a measure carried by `[a, b]` if and only
if the Hankel matrices of `m` and of the localized sequence
`k ↦ (a + b) m (k + 1) - m (k + 2) - a b m k` are both positive semidefinite, and that measure is
then the only measure on `ℝ` representing `m`.

The second sequence is `k ↦ L_m ((b - X) (X - a) X ^ k)` for the Riesz functional `L_m` of `m`, so
its positivity is necessary. Conversely, *every* measure `μ` representing `m` is carried by
`[a, b]`: with `Y = X - (a + b) / 2` and `r = (b - a) / 2` one has
`(b - X) (X - a) = r ^ 2 - Y ^ 2`, so positivity on the squares of the powers of `Y` gives
`∫ Y ^ (2 (n + 1)) ∂μ ≤ r ^ 2 ∫ Y ^ (2 n) ∂μ`. Hence `∫ Y ^ (2 n) ∂μ ≤ m 0 * r ^ (2 n)`, and
`|Y| ≤ r` almost everywhere by Markov's inequality.

## Main results

* `TauCeti.Represents.ae_mem_Icc_of_posSemidef`: under the localized condition every representing
  measure is carried by `[a, b]`.
* `TauCeti.posSemidef_hankel_and_localized_iff_exists_unique_represents_Icc`: the
  characterization of the moment sequences of measures carried by `[a, b]`, with uniqueness.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Theorem 1.16, p. 16.
-/

public section

open MeasureTheory Polynomial Matrix

namespace TauCeti

variable {m : ℕ → ℝ} {a b : ℝ}

/-- The sequence `(a + b) m (k + 1) - m (k + 2) - a b m k` is the localization of `m` at
`(b - X) (X - a)`. -/
private theorem rieszFunctional_mul_X_pow_Icc (m : ℕ → ℝ) (a b : ℝ) (k : ℕ) :
    rieszFunctional m ((C b - X) * (X - C a) * X ^ k) =
      (a + b) * m (k + 1) - m (k + 2) - a * b * m k := by
  have h : (C b - X) * (X - C a) * X ^ k =
      (a + b) • X ^ (k + 1) - X ^ (k + 2) - (a * b) • X ^ k := by
    simp only [smul_eq_C_mul, map_add, map_mul]
    ring
  simp only [h, map_sub, map_smul, rieszFunctional_X_pow, smul_eq_mul]

/-- Let `a ≤ b` and let the Hankel matrix of `k ↦ (a + b) m (k + 1) - m (k + 2) - a b m k` be
positive semidefinite. Then every measure representing `m` is carried by `[a, b]`. -/
theorem Represents.ae_mem_Icc_of_posSemidef {μ : Measure ℝ} (h : Represents μ m) (hab : a ≤ b)
    (hm : (Matrix.of fun i j : ℕ =>
      (a + b) * m (i + j + 1) - m (i + j + 2) - a * b * m (i + j)).PosSemidef) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
  set Y : ℝ[X] := X - C ((a + b) / 2)
  set r : ℝ := (b - a) / 2
  have hint (p : ℝ[X]) : ∫ x, p.eval x ∂μ = rieszFunctional m p :=
    (h.representsUpTo _).integral_eval le_rfl
  have hY (n : ℕ) : (fun x => Y.eval x ^ (2 * n)) = fun x => (Y ^ (2 * n)).eval x := by
    simp only [eval_pow]
  have hstep (n : ℕ) : rieszFunctional m (Y ^ (2 * (n + 1))) ≤
      r ^ 2 * rieszFunctional m (Y ^ (2 * n)) := by
    have hq := (posSemidef_hankel_iff fun k =>
      (a + b) * m (k + 1) - m (k + 2) - a * b * m k).mp hm (Y ^ n)
    simp only [← rieszFunctional_mul_X_pow_Icc, rieszFunctional_rieszFunctional_mul_X_pow] at hq
    have he : (C b - X) * (X - C a) * (Y ^ n * Y ^ n) =
        (r ^ 2) • Y ^ (2 * n) - Y ^ (2 * (n + 1)) := by
      have hab' : (C b - X) * (X - C a) = C (r ^ 2) - Y ^ 2 := by
        refine Polynomial.funext fun x => ?_
        simp only [Y, r, eval_mul, eval_sub, eval_C, eval_X, eval_pow]
        ring
      rw [hab', smul_eq_C_mul]
      ring
    rw [he, map_sub, map_smul, smul_eq_mul] at hq
    linarith
  have hbound (n : ℕ) : ∫ x, Y.eval x ^ (2 * n) ∂μ ≤ m 0 * r ^ (2 * n) := by
    rw [hY, hint]
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ r ^ 2 * rieszFunctional m (Y ^ (2 * n)) := hstep n
        _ ≤ r ^ 2 * (m 0 * r ^ (2 * n)) := by gcongr
        _ = m 0 * r ^ (2 * (n + 1)) := by ring
  have hnull := measure_lt_abs_eq_zero_of_integral_pow_le (f := fun x => Y.eval x)
    (div_nonneg (sub_nonneg.mpr hab) zero_le_two)
    (fun n => hY n ▸ (h.representsUpTo _).integrable_eval le_rfl) hbound
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  have hx' : |x - (a + b) / 2| ≤ (b - a) / 2 := by simpa [Y] using hx
  rw [abs_le] at hx'
  constructor <;> linarith

/-- **The moment problem on a compact interval.** For `a ≤ b`, the Hankel matrices of `m` and of
`k ↦ (a + b) m (k + 1) - m (k + 2) - a b m k` are positive semidefinite if and only if some measure
carried by `[a, b]` represents `m`; that measure is then the only measure on `ℝ` representing
`m`. -/
theorem posSemidef_hankel_and_localized_iff_exists_unique_represents_Icc (hab : a ≤ b)
    (m : ℕ → ℝ) :
    ((Matrix.of fun i j : ℕ => m (i + j)).PosSemidef ∧
        (Matrix.of fun i j : ℕ =>
          (a + b) * m (i + j + 1) - m (i + j + 2) - a * b * m (i + j)).PosSemidef) ↔
      ∃ μ : Measure ℝ, Represents μ m ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc a b) ∧
        ∀ ν : Measure ℝ, Represents ν m → ν = μ := by
  refine ⟨fun ⟨h₀, h₁⟩ => ?_, fun ⟨μ, h, hμ, _⟩ => ⟨h.posSemidef_hankel, ?_⟩⟩
  · obtain ⟨μ, h⟩ := (posSemidef_hankel_iff_exists_represents m).mp h₀
    have hμ := h.ae_mem_Icc_of_posSemidef hab h₁
    exact ⟨μ, h, hμ, fun ν hν => h.eq_of_isCompact hν isCompact_Icc hμ⟩
  · simp only [← rieszFunctional_mul_X_pow_Icc]
    refine h.posSemidef_hankel_rieszFunctional_mul_X_pow (hμ.mono fun x hx => ?_)
    simpa using mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)

/-! ### Checks -/

/-- The hypothesis `a ≤ b` is needed: for `a = 1`, `b = 0` and the moments of `δ_{1/2}` both Hankel
matrices are positive semidefinite, but the interval `[1, 0]` is empty. -/
example : (Matrix.of fun i j : ℕ => (1 / 2 : ℝ) ^ (i + j)).PosSemidef ∧
    (Matrix.of fun i j : ℕ => ((1 : ℝ) + 0) * (1 / 2) ^ (i + j + 1) - (1 / 2) ^ (i + j + 2) -
      1 * 0 * (1 / 2) ^ (i + j)).PosSemidef ∧
    ¬ ∃ μ : Measure ℝ, Represents μ (fun k => (1 / 2) ^ k) ∧ ∀ᵐ x ∂μ, x ∈ Set.Icc (1 : ℝ) 0 := by
  have h := represents_dirac (1 / 2)
  refine ⟨h.posSemidef_hankel, ?_, fun ⟨μ, hμ, hI⟩ => ?_⟩
  · convert (h.smul (ENNReal.ofReal_ne_top (r := 1 / 4))).posSemidef_hankel using 1
    ext i j
    simp only [of_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    ring
  · have h0 : μ = 0 := by simpa using hI
    simpa [h0] using hμ.integral_pow 0

end TauCeti
