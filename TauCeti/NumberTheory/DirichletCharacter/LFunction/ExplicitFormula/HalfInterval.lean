/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Endpoint
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.HalfInterval
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.VonMangoldt

/-!
# The right-edge Perron estimate for Dirichlet prime sums

The truncated vertical integral of `−L′/L` against the subtracted power kernel
approximates the sharp von Mangoldt sum over `(k/2, k]`. The half weights in
Perron inversion cost at most `log k` when converting to the sharp convention.
This is the right-edge input to the half-interval explicit formula, before any
contour shift. No primitivity or nonprincipality is needed on this edge.

For the Perron contour method, see Koukoulopoulos, *The Distribution of Prime
Numbers*, proof of Theorem 5.1.
-/

public section

open Complex Finset TauCeti
open scoped Real ArithmeticFunction

namespace DirichletCharacter

/-- On `c = 1 + 1 / log k`, the truncated integral of the negative Dirichlet
logarithmic derivative against `(k^s - (k/2)^s) / s`, divided by `2π`, differs
from the sharp twisted von Mangoldt sum on `(k/2, k]` by at most
`C * k * (log k)^2 / T + 2 * log k`. The constant is independent of the character,
its modulus, and the truncation height. -/
theorem exists_norm_truncatedPerron_logDeriv_LFunction_sub_sum_Ioc_le :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {k : ℕ}, 4 ≤ k → ∀ {T : ℝ}, 0 < T →
        let c := 1 + (Real.log k)⁻¹
        ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
          (let s := (c : ℂ) + t * I;
           -logDeriv χ.LFunction s * (((k : ℂ) ^ s - ↑((k : ℝ) / 2) ^ s) / s))) -
          ∑ n ∈ Ioc (k / 2) k, χ n * (Λ n : ℂ)‖ ≤
          C * k * (Real.log k) ^ 2 / T + 2 * Real.log k := by
  obtain ⟨C, hC, htrunc⟩ := exists_norm_truncatedPerron_LSeries_halfInterval_sub_le
  refine ⟨C, hC, ?_⟩
  intro q _ χ k hk T hT c
  let f (n : ℕ) : ℂ := χ n * (Λ n : ℂ)
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr (Real.log_pos hk₁))
  have hline (t : ℝ) : 1 < ((c : ℂ) + t * I).re := by simpa using hc
  have h := htrunc hk hT (f := f) χ.norm_mul_vonMangoldt_le
  have hseries (t : ℝ) : LSeries f ((c : ℂ) + t * I) =
      -logDeriv χ.LFunction ((c : ℂ) + t * I) := by
    rw [χ.logDeriv_LFunction_eq_neg_LSeries (hline t), neg_neg]
    simp only [f, Pi.mul_def]
  dsimp only [c] at hseries
  simp only [hseries, perronIntegrand_def, ofReal_natCast, ← sub_div] at h
  -- The lower half weight is present only when the real cutoff `k / 2` is an integer.
  have hstep := tsum_mul_sub_perronStep_div f (a := (k : ℝ) / 2) (b := k)
    (by positivity) (by linarith)
  have hlo : ⌊(k : ℝ) / 2⌋₊ = k / 2 := Nat.floor_div_eq_div k 2
  rw [hlo, Nat.floor_natCast, ite_eq_left rfl] at hstep
  have hcoeff {n : ℕ} (hn : n ≤ k) : ‖f n / 2‖ ≤ Real.log k / 2 := by
    rw [norm_div, norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    obtain rfl | hn₀ := Nat.eq_zero_or_pos n
    · simpa [f] using (Real.log_pos hk₁).le
    exact (χ.norm_mul_vonMangoldt_le n).trans (ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr hn₀) (Nat.cast_le.mpr hn)))
  have hlower : ‖(if (k : ℝ) / 2 = ((k / 2 : ℕ) : ℝ) then f (k / 2) / 2 else 0)‖ ≤
      Real.log k / 2 := by
    split_ifs
    · exact hcoeff (Nat.div_le_self ..)
    · simpa using div_nonneg (Real.log_pos hk₁).le (by norm_num : (0 : ℝ) ≤ 2)
  have hcorr : ‖(∑' n : ℕ, f n * (perronStep ((k : ℝ) / n) - perronStep ((k : ℝ) / 2 / n))) -
      ∑ n ∈ Ioc (k / 2) k, f n‖ ≤ Real.log k := by
    rw [hstep, sub_right_comm, add_sub_cancel_left]
    exact (norm_sub_le _ _).trans (by linarith [hlower, hcoeff (n := k) le_rfl])
  simpa only [sub_add_sub_cancel, add_assoc, two_mul] using (norm_add_le_of_le h hcorr)

end DirichletCharacter
