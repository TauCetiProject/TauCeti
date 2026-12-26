/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.PartitionFunction
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Boltzmann

/-!
# Checks: the torus partition function from four determinants

The formula `Z = (ε₀₀ det K₀₀ + ε₀₁ det K₀₁ + ε₁₀ det K₁₀ + ε₁₁ det K₁₁) / 2`, with `ε_{ab} = −1`
exactly when `(a, b) ≡ (n₁, n₂)` modulo `2`, on small tori:

* `n₁ = n₂ = 1`, type weights: `ε₁₁ = −1` and the formula gives
  `((w₃+w₁+w₂) + (w₃−w₁+w₂) + (w₃+w₁−w₂) − (w₃−w₁−w₂)) / 2 = w₁ + w₂ + w₃`. Giving the sign `−1`
  to `det K₀₀` instead, as is right on even tori, would give `w₃ − w₁ − w₂`.
* `n₁ = n₂ = 2`, unit weights: `ε₀₀ = −1` and the formula gives `(3 + 5 + 5 + 5) / 2 = 9`, the
  number of torus tilings.
* `n₁ = 1`, `n₂ = 2`, all weights `1` except `w((0,0), 3) = −1`: `ε₁₀ = −1` and the determinants of
  `K₀₀`, `K₀₁`, `K₁₀`, `K₁₁` are `−1, 1, −1, 1`, so the formula gives `(−1 + 1 + 1 + 1) / 2 = 1`.
  The sum over the direction choices has the terms `1, 1, 1, −1, −1`, so the partition function is
  `1`: the formula holds for weights of any signs.
-/

public section

namespace TauCeti.Examples.TorusPartitionFunctionChecks

open TauCeti TauCeti.Examples.TorusKasteleynChecks TauCeti.Examples.TorusBoltzmannChecks Matrix

/-! ### The `1 × 1` torus -/

/-- On the `1 × 1` torus `det K_{ab} = w₃ + (−1)^b w₁ + (−1)^a w₂`. -/
theorem det_twistedKasteleyn_one_one (w₁ w₂ w₃ : ℝ) (a b : Fin 2) :
    (twistedKasteleyn 1 1 (typeWeight w₁ w₂ w₃) a b).det =
      w₃ + (-1) ^ (b : ℕ) * w₁ + (-1) ^ (a : ℕ) * w₂ := by
  rw [det_eq_elem_of_subsingleton _ 0, twistedKasteleyn_one_one]

/-- On the `1 × 1` torus the combination of the four determinants is `w₁ + w₂ + w₃`, the
partition function computed directly in `torusPartitionFunction_one_one`. -/
example (w₁ w₂ w₃ : ℝ) :
    (∑ a, ∑ b, torusDetSign 1 1 a b *
      (twistedKasteleyn 1 1 (typeWeight w₁ w₂ w₃) a b).det) / 2 = w₁ + w₂ + w₃ := by
  simp +decide only [det_twistedKasteleyn_one_one, torusDetSign_of_modEq,
    torusDetSign_of_not_modEq, Fin.sum_univ_two]
  norm_num
  ring

/-- The signs depend on the parities of `n₁` and `n₂`: on the `1 × 1` torus the combination with
the signs of the `2 × 2` torus is `w₃ − w₁ − w₂`. -/
example (w₁ w₂ w₃ : ℝ) :
    (∑ a, ∑ b, torusDetSign 2 2 a b *
      (twistedKasteleyn 1 1 (typeWeight w₁ w₂ w₃) a b).det) / 2 = w₃ - w₁ - w₂ := by
  simp +decide only [det_twistedKasteleyn_one_one, torusDetSign_of_modEq,
    torusDetSign_of_not_modEq, Fin.sum_univ_two]
  norm_num
  ring

/-! ### The `2 × 2` torus at unit weights -/

/-- On the `2 × 2` torus at unit weights `(3 + 5 + 5 + 5) / 2 = 9`, the number of torus tilings
counted directly in `ncard_setOf_isTorusTiling_two_two`. -/
example : (∑ a, ∑ b, torusDetSign 2 2 a b * (twistedKasteleyn 2 2 (fun _ => 1) a b).det) / 2 =
    ({M : Set TriEdge | IsTorusTiling 2 2 M}.ncard : ℝ) := by
  rw [ncard_setOf_isTorusTiling_two_two]
  simp +decide only [Fin.sum_univ_two, det_twistedKasteleyn_two_two_zero_zero,
    det_twistedKasteleyn_two_two_one_zero, det_twistedKasteleyn_two_two_zero_one,
    det_twistedKasteleyn_two_two_one_one, torusDetSign_of_modEq, torusDetSign_of_not_modEq]
  norm_num

/-! ### A signed weight on the `1 × 2` torus -/

/-- The periodic weight on the `1 × 2` torus equal to `−1` on the translates of the edge
`((0, 0), 3)` and to `1` on all other edges. -/
def signedWeight (e : TriEdge) : ℝ :=
  if e.k = 2 ∧ Even e.v.2 then -1 else 1

theorem signedWeight_vadd (m₁ m₂ : ℤ) (e : TriEdge) :
    signedWeight ((m₁ * (1 : ℕ), m₂ * (2 : ℕ)) +ᵥ e) = signedWeight e := by
  simp [signedWeight, Int.even_add]

/-- For the signed weight the determinants of `K₀₀`, `K₀₁`, `K₁₀`, `K₁₁` are `−1, 1, −1, 1`. -/
theorem det_twistedKasteleyn_signedWeight (a b : Fin 2) :
    (twistedKasteleyn 1 2 signedWeight a b).det = -(-1) ^ (b : ℕ) := by
  rw [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 1 * 2 = 2))),
    det_fin_two]
  fin_cases a <;> fin_cases b <;>
    simp +decide [twistedKasteleyn_apply, finProdFinEquiv, signedWeight, torusPoint_def]

/-- The formula gives `1` for the signed weight. -/
example : (∑ a, ∑ b, torusDetSign 1 2 a b * (twistedKasteleyn 1 2 signedWeight a b).det) / 2 =
    1 := by
  simp +decide only [det_twistedKasteleyn_signedWeight, torusDetSign_of_modEq,
    torusDetSign_of_not_modEq, Fin.sum_univ_two]
  norm_num

/-- The sum over the direction choices of the `1 × 2` torus of the products of the signs of the
signed weight, with the columns `u − e₂`, `u + e₁`, `u` written out. -/
private theorem sum_choice_one_two :
    ∑ f : Fin 1 × Fin 2 → Fin 3 with
        Function.Bijective fun u => (![(u.1, u.2 - 1), (u.1 + 1, u.2), u] (f u) : Fin 1 × Fin 2),
      ∏ u, (if f u = 2 ∧ u.2 = 0 then -1 else 1 : ℤ) = 1 := by
  decide

/-- Computed directly, as a sum over direction choices, the partition function of the signed weight
is `1 + 1 + 1 − 1 − 1 = 1`. -/
example : torusPartitionFunction 1 2 signedWeight = 1 := by
  classical
  have hcol (u : Fin 1 × Fin 2) (k : Fin 3) :
      torusColumn u k = ![(u.1, u.2 - 1), (u.1 + 1, u.2), u] k := by
    fin_cases k <;> simp
  have hwt (u : Fin 1 × Fin 2) (k : Fin 3) :
      signedWeight ((⟨torusPoint u, true⟩ : TriFace).edge k) =
        ((if k = 2 ∧ u.2 = 0 then -1 else 1 : ℤ) : ℝ) := by
    obtain ⟨x, y⟩ := u
    fin_cases k <;> fin_cases y <;> simp [signedWeight, torusPoint_def]
  rw [torusPartitionFunction_eq_sum_choice signedWeight_vadd]
  simp only [hcol, hwt]
  exact_mod_cast sum_choice_one_two

end TauCeti.Examples.TorusPartitionFunctionChecks
