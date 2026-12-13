/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.QPochhammer.RogersRamanujan

/-!
# The Rogers–Ramanujan identities as Nahm sums

In rank one, with `A = 2` and `B = l` a natural number, the quadratic exponent is
`Q(n) = n² + l n + C`, so the Nahm summand is `e(C τ) q^(n² + l n) / (q; q)_n` with `q = e(τ)`.
For `l = 0` and `l = 1` the Nahm sums are therefore `e(C τ)` times the two Rogers–Ramanujan series,
and the Rogers–Ramanujan identities (`TauCeti.hasSum_rogersRamanujan`,
`TauCeti.hasSum_rogersRamanujanTwo`) evaluate them as infinite products:

  `f_{2,0,C}(τ) = e(C τ) / ∏_{j ≥ 0} (1 - q^(5j+1)) (1 - q^(5j+4))`,
  `f_{2,1,C}(τ) = e(C τ) / ∏_{j ≥ 0} (1 - q^(5j+2)) (1 - q^(5j+3))`.

With `C = -1/60` and `C = 11/60` these are the two normalised Rogers–Ramanujan functions, the
classical examples of modular Nahm sums.

## Main results

* `TauCeti.analyticNahmSum_eq_rogersRamanujan`: the Nahm sum of `A = 2`, `B = 0`.
* `TauCeti.analyticNahmSum_eq_rogersRamanujanTwo`: the Nahm sum of `A = 2`, `B = 1`.

## References

* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), §II.3.
* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), §1.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- In rank one, with `A = 2` and `B = l` natural, the Nahm sum is `e(C τ)` times
`∑_{m ≥ 0} q^(m² + l m) / (q; q)_m`. -/
private theorem analyticNahmSum_eq_cexp_mul_tsum (D : NahmDatum ℝ (Fin 1)) (hA : D.A = 2) (l : ℕ)
    (hB : D.B = fun _ ↦ (l : ℝ)) (τ : ℂ) :
    analyticNahmSum D τ = cexp (2 * π * I * D.C * τ) * ∑' m : ℕ,
      cexp (2 * π * I * τ) ^ (m ^ 2 + l * m) /
        qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) m := by
  rw [analyticNahmSum_def, ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hQ : quadraticExponent D.A D.B D.C (fun i ↦ ((Equiv.funUnique (Fin 1) ℕ).symm m i : ℝ)) =
      ((m ^ 2 + l * m : ℕ) : ℝ) + D.C := by
    simp [quadraticExponent_def, hA, hB, dotProduct, Matrix.mulVec, Matrix.ofNat_apply]
    ring
  rw [nahmSummand_def, hQ, mul_div_assoc', ← Complex.exp_natCast_mul, ← Complex.exp_add]
  simp only [Fin.prod_univ_one, Equiv.funUnique_symm_apply, uniqueElim_const]
  push_cast
  congr 2
  ring

/-- **The first Rogers–Ramanujan identity as a Nahm sum.** For `A = 2` and `B = 0`, with
`q = e(τ)` and `0 < im τ`, `f_{2,0,C}(τ) = e(C τ) / ∏_{j ≥ 0} (1 - q^(5j+1)) (1 - q^(5j+4))`. -/
theorem analyticNahmSum_eq_rogersRamanujan (D : NahmDatum ℝ (Fin 1)) (hA : D.A = 2) (hB : D.B = 0)
    {τ : ℂ} (hτ : 0 < τ.im) :
    analyticNahmSum D τ = cexp (2 * π * I * D.C * τ) *
      (∏' j : ℕ, (1 - cexp (2 * π * I * τ) ^ (5 * j + 1)) *
        (1 - cexp (2 * π * I * τ) ^ (5 * j + 4)))⁻¹ := by
  rw [analyticNahmSum_eq_cexp_mul_tsum D hA 0 (by simpa [funext_iff] using hB)]
  simp only [zero_mul, add_zero]
  rw [(hasSum_rogersRamanujan (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)).tsum_eq]

/-- **The second Rogers–Ramanujan identity as a Nahm sum.** For `A = 2` and `B = 1`, with
`q = e(τ)` and `0 < im τ`, `f_{2,1,C}(τ) = e(C τ) / ∏_{j ≥ 0} (1 - q^(5j+2)) (1 - q^(5j+3))`. -/
theorem analyticNahmSum_eq_rogersRamanujanTwo (D : NahmDatum ℝ (Fin 1)) (hA : D.A = 2)
    (hB : D.B = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    analyticNahmSum D τ = cexp (2 * π * I * D.C * τ) *
      (∏' j : ℕ, (1 - cexp (2 * π * I * τ) ^ (5 * j + 2)) *
        (1 - cexp (2 * π * I * τ) ^ (5 * j + 3)))⁻¹ := by
  rw [analyticNahmSum_eq_cexp_mul_tsum D hA 1 (by simpa [funext_iff] using hB)]
  simp only [one_mul]
  rw [(hasSum_rogersRamanujanTwo (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)).tsum_eq]

end TauCeti
