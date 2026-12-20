/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.L1SignEmbedding
public import TauCeti.Analysis.Normed.Module.TypeCotype.Sum
public import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
public import TauCeti.Probability.Distributions.Rademacher.Realization
import Mathlib.Data.Nat.Log

/-!
# Sign-grid lower bounds for type of finite supremum spaces

The isometric sign grid transfers the coordinate-vector test of real ℓ¹ to a finite
supremum space. If `2 ^ n ≤ N`, this gives a lower bound `(n + 1) ^ (1 - 1 / p)` for the
type constant at length `n + 1` on `Fin N → ℝ`. Choosing `n = Nat.log 2 N` gives the
corresponding logarithmic lower bound for the uniform type constant. The sequence exponent
and the random moment may be any positive finite real numbers, independently.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 59–62.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal

namespace TauCeti.TypeCotype

/-- A real supremum space with at least `2 ^ n` coordinates has type constant at length
`n + 1` at least `(n + 1) ^ (1 - 1 / p)`, at every positive finite random moment. -/
theorem ofReal_rpow_le_typeAt_fin_pi {n N : ℕ} (hN : 2 ^ n ≤ N)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ENNReal.ofReal ((n + 1 : ℝ) ^ (1 - 1 / p)) ≤
      typeAt (Fin N → ℝ) rademacherMeasure (.ofReal p) (.ofReal s) (n + 1) := by
  obtain ⟨J⟩ := nonempty_linearIsometry_piLp_one_fin n
  let e : Fin (2 ^ n) ↪ Fin N := Fin.castLEEmb hN
  let T := ((PiLp.equivₗᵢ (𝕜 := ℝ) _).toLinearIsometry.comp
    ((LinearIsometry.piLpExtendByZero ∞ ℝ ℝ e).comp
      (PiLp.equivₗᵢ (𝕜 := ℝ) _).symm.toLinearIsometry)).comp J
  refine le_trans ?_ (T.typeAt_le (ν := rademacherMeasure)
    (p := .ofReal p) (s := .ofReal s) (n := n + 1))
  have h := div_le_typeAt (ν := rademacherMeasure) (p := .ofReal p) (s := .ofReal s)
    (fun i : Fin (n + 1) ↦ PiLp.single 1 i (1 : ℝ))
  rw [lawNorm_rademacherMeasure hs, rademacherMoment_piLp_one_single hs.ne',
    norm_toLp_piLp_single_one hp, Fintype.card_fin] at h
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [Real.rpow_sub hn, Real.rpow_one,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hn _)]
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The uniform real-sign type constant of a nonzero finite supremum space has a logarithmic
lower bound, at every positive finite random moment and positive finite sequence exponent. -/
theorem ofReal_log_rpow_le_tau_fin_pi {N : ℕ} (hN : N ≠ 0)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ENNReal.ofReal ((Nat.log 2 N + 1 : ℝ) ^ (1 - 1 / p)) ≤
      tau (Fin N → ℝ) rademacherMeasure (.ofReal p) (.ofReal s) :=
  (ofReal_rpow_le_typeAt_fin_pi (Nat.pow_log_le_self 2 hN) hp hs).trans
    (typeAt_le_tau (Nat.log 2 N + 1))

end TauCeti.TypeCotype
