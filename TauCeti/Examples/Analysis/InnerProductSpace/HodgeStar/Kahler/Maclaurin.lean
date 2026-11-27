/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Maclaurin

/-!
# Checks: the Maclaurin form inequality

On a complex inner product space `E` of dimension `n`, with `ω` the Kähler form of
multiplication by `i`, the Maclaurin form inequality
`(β ^ n / ω ^ n) ^ (1 / n) ≤ (β ^ k ∧ ω ^ (n - k) / ω ^ n) ^ (1 / k)`
(`TauCeti.AlmostComplexStructure.wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow`) is
checked in two cases, on a tuple `v` with `ω ^ n (v) ≠ 0`:

* `n = 2`, `k = 1` and `λ[β] = (4, 1)`: the left side is `(4 · 1) ^ (1 / 2) = 2` and the right
  side is `(4 + 1) / 2 = 5 / 2` (`wedgePow_two_div_rpow_eq_two`,
  `wedge_wedgePow_one_wedgePow_one_div_eq`, `two_le_five_div_two`);
* `β = ω`, any `1 ≤ k ≤ n`: both sides are `1`, so the inequality is an equality
  (`wedgePow_kahlerForm_div_rpow_eq_one`, `wedge_wedgePow_kahlerForm_wedgePow_div_rpow_eq_one`).
-/

public section

open Module ContinuousAlternatingMap Complex TauCeti.AlmostComplexStructure

namespace TauCeti.Examples.KahlerMaclaurin

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

section FourOne

variable {β : E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ∀ u v : E, β ![I • u, I • v] = β ![u, v])
  (hE : finrank ℂ E = 2)
  (hev : (isSymm_hermitianSesqForm hβ).relEigenvalues hE = ![4, 1])
  (v : Fin (2 * 2) → E)
  (hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v ≠ 0)
include hβ hev hv

/-- For `λ[β] = (4, 1)` in complex dimension two, `(β ^ 2 / ω ^ 2) ^ (1 / 2) = 2`. -/
theorem wedgePow_two_div_rpow_eq_two :
    (β.wedgePow 2 v /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v) ^
        (1 / ((2 : ℕ) : ℝ)) = 2 := by
  rw [wedgePow_ofComplexModule hβ hE, hev, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mul_div_assoc, div_self hv, mul_one, Fin.prod_univ_two]
  rw [show ((![4, 1] : Fin 2 → ℝ) 0 * ![4, 1] 1) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- For `λ[β] = (4, 1)` in complex dimension two, `β ∧ ω / ω ^ 2 = 5 / 2`. -/
theorem wedge_wedgePow_one_wedgePow_one_div_eq :
    wedge (β.wedgePow 1) ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 1)
        (v ∘ Fin.cast (by omega)) /
      (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v = 5 / 2 := by
  rw [wedge_wedgePow_wedgePow_ofComplexModule hβ hE (by omega) v, hev, mul_div_assoc,
    div_self hv, mul_one, MvPolynomial.esymm_one]
  simp [Fin.sum_univ_two, Nat.factorial]
  norm_num

/-- **The Maclaurin form inequality at `λ[β] = (4, 1)`, `k = 1`, `n = 2`** reads `2 ≤ 5 / 2`. -/
theorem two_le_five_div_two :
    (β.wedgePow 2 v /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v) ^
        (1 / ((2 : ℕ) : ℝ)) = 2 ∧
      (wedge (β.wedgePow 1)
          ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 1)
          (v ∘ Fin.cast (by omega)) /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v) ^
        (1 / ((1 : ℕ) : ℝ)) = 5 / 2 ∧
      (2 : ℝ) ≤ 5 / 2 := by
  refine ⟨wedgePow_two_div_rpow_eq_two hβ hE hev v hv, ?_, by norm_num⟩
  rw [wedge_wedgePow_one_wedgePow_one_div_eq hβ hE hev v hv]
  norm_num

end FourOne

section KahlerForm

variable {n : ℕ} (hn : finrank ℂ E = n) (v : Fin (2 * n) → E)
  (hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v ≠ 0)
include hv

/-- For `β = ω`, the left side `(ω ^ n / ω ^ n) ^ (1 / n)` of the Maclaurin form inequality is
`1`. -/
theorem wedgePow_kahlerForm_div_rpow_eq_one :
    ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^
        (1 / (n : ℝ)) = 1 := by
  rw [div_self hv, Real.one_rpow]

include hn in
/-- For `β = ω`, the right side `(ω ^ k ∧ ω ^ l / ω ^ n) ^ (1 / k)` of the Maclaurin form
inequality is `1`, so the inequality is an equality. -/
theorem wedge_wedgePow_kahlerForm_wedgePow_div_rpow_eq_one {k l : ℕ} (hkl : k + l = n) :
    (wedge ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow k)
          ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
          (v ∘ Fin.cast (by omega)) /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^
        (1 / (k : ℝ)) = 1 := by
  rw [wedge_wedgePow_wedgePow_ofComplexModule alternatingFormEquiv_kahlerForm_apply_I_smul hn
      hkl v, relEigenvalues_alternatingFormEquiv_kahlerForm, mul_div_assoc, div_self hv,
    mul_one]
  have h1 : MvPolynomial.eval (1 : Fin n → ℝ) (MvPolynomial.esymm (Fin n) ℝ k) =
      (n.choose k : ℝ) := by
    simp [MvPolynomial.esymm, Finset.card_powersetCard]
  rw [h1]
  have hc : ((n.choose k : ℕ) : ℝ) * k.factorial * l.factorial = n.factorial := by
    rw [show l = n - k by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show (k.factorial : ℝ) * l.factorial / n.factorial * n.choose k = 1 by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hn0, ← hc]; ring, Real.one_rpow]

end KahlerForm

end TauCeti.Examples.KahlerMaclaurin
