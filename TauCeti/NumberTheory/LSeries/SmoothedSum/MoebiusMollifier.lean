/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.MoebiusMollifier
public import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
import TauCeti.NumberTheory.LSeries.Twist

/-!
# The smoothed Dirichlet series of a Möbius-mollified L-function

Exponential smoothing of the Möbius-mollified Dirichlet series isolates the unit coefficient
from the tail, since the intervening coefficients vanish up to the cutoff. The Mellin
representation of this tail is the starting integral for Montgomery's zero detector.

## References

* E. Bombieri, *Le grand crible dans la théorie analytique des nombres*, Astérisque 18 (1987),
  §10, proof of Théorème 20, pp. 77–78.
-/

public section

open ArithmeticFunction Complex

namespace DirichletCharacter

/-- Mellin inversion for the Möbius-mollified Dirichlet L-function, evaluated at the
shift `z`. The vertical integration line is to the right of both the gamma pole and
`Re (z + s) = 1`. -/
theorem hasSum_mul_moebiusMollifier_exp {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X : ℕ) (z : ℂ) {σ x : ℝ} (hσ : 0 < σ) (hline : 1 < σ + z.re) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ) *
      (n : ℂ) ^ (-z) * (Real.exp (-(n : ℝ) * x) : ℂ))
      (mellinInv σ (fun s ↦ Gamma s * (χ.LFunction (s + z) * χ.moebiusMollifier X (s + z))) x) := by
  let f (n : ℕ) : ℂ := χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ)
  have hsum : LSeriesSummable f (↑σ + z) :=
    (χ.LSeriesHasSum_mul_moebiusMollifier X (by simpa using hline)).summable
  have htwist := (TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff f z σ).mpr hsum
  have h := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries
    (f := fun n ↦ f n * (n : ℂ) ^ (-z)) (by simp [f]) hσ htwist hx
  convert h using 1
  refine TauCeti.mellinInv_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]
  have hst : 1 < ((σ : ℂ) + t * I + z).re := by simpa using hline
  rw [(χ.LSeriesHasSum_mul_moebiusMollifier X hst).LSeries_eq]

/-- For `X ≥ 1`, the exponentially smoothed tail of the mollified L-series is the
Mellin inverse with its unit term `exp (-x)` removed. This starts to the right of both
poles; detecting zeros uses a subsequent shift of this line. -/
theorem hasSum_mul_moebiusMollifier_exp_tail {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℕ} (hX : 1 ≤ X) (z : ℂ) {σ x : ℝ} (hσ : 0 < σ) (hline : 1 < σ + z.re)
    (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ if X < n then χ (n : ZMod N) *
      (truncatedMoebiusDivisorSum X n : ℂ) * (n : ℂ) ^ (-z) * (Real.exp (-(n : ℝ) * x) : ℂ)
      else 0)
      (mellinInv σ (fun s ↦ Gamma s * (χ.LFunction (s + z) * χ.moebiusMollifier X (s + z))) x -
        Real.exp (-x)) := by
  refine ((χ.hasSum_mul_moebiusMollifier_exp X z hσ hline hx).sub
    (hasSum_ite_eq 1 (Real.exp (-x) : ℂ))).congr_fun fun n ↦ ?_
  rcases lt_or_ge X n with hn | hn
  · have hne : n ≠ 1 := fun h ↦ (hn.not_ge (h ▸ hX))
    simp [hn, hne]
  · rw [ite_eq_right hn.not_gt, truncatedMoebiusDivisorSum_apply_of_le hn]
    rcases eq_or_ne n 1 with rfl | hne
    · simp
    · simp [hne, ArithmeticFunction.one_apply_ne]

end DirichletCharacter
