/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Cusp.Modular

/-!
# Examples for the cusps of Nahm sums

* For `A = 2`, `B = -3` and `C = 5` in rank one the exponents are `Q(n) = n² - 3 n + 5`. The least
  one is `3`, at `n = 1` and `n = 2`, so the expansion at `∞` starts with `2 q³` and not with `q⁵`.
* In rank zero the Nahm sum is `e(C τ)`. If it is invariant under a finite-index subgroup of
  `SL(2, ℤ)`, then `C = 0`.
* If a Nahm sum with `A = 2` in rank one is modular, as are the two Rogers–Ramanujan functions, then
  it has order `-1/60` at the cusp `0`, and its constant is at least `-1/60`.
-/

public section

open Matrix UpperHalfPlane
open scoped Real MatrixGroups

namespace TauCeti.Examples

/-! ### A Nahm sum whose order at infinity is not `C` -/

section LeadingTerm

private theorem three_le (m : ℕ) : (3 : ℝ) ≤ ((m : ℝ) - 1) * (m - 2) + 3 := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · push_cast
    nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

variable (D : NahmDatum ℝ (Fin 1)) (hA : D.A = 2) (hB : D.B = fun _ ↦ -3) (hC : D.C = 5)

include hA hB hC

/-- For `A = 2`, `B = -3` and `C = 5` the exponents are `Q(n) = (n - 1) (n - 2) + 3`. -/
theorem quadraticExponent_two_neg_three_five (n : Fin 1 → ℕ) :
    (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = ((n 0 : ℝ) - 1) * (n 0 - 2) + 3 := by
  simp [quadraticExponent_def, hA, hB, hC, dotProduct, mulVec, Matrix.ofNat_apply]
  ring

/-- For `A = 2`, `B = -3` and `C = 5` the least exponent is `3`. -/
theorem minExponent_two_neg_three_five : D.minExponent = 3 := by
  refine le_antisymm ?_ (D.le_minExponent_iff.2 fun n ↦ ?_)
  · exact (D.minExponent_le fun _ ↦ 1).trans_eq
      ((quadraticExponent_two_neg_three_five D hA hB hC _).trans (by norm_num))
  · rw [quadraticExponent_two_neg_three_five D hA hB hC]
    exact three_le _

/-- The order at `∞` is `3`, although `C = 5`. -/
example : orderAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) = (3 : ℝ) := by
  rw [orderAtInfty_analyticNahmSum, minExponent_two_neg_three_five D hA hB hC]

/-- The leading coefficient is `2`: the least exponent is taken at `n = 1` and at `n = 2`. -/
example : TauCeti.UpperHalfPlane.leadingCoeffAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) = 2 := by
  have h : {n : Fin 1 → ℕ | (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = D.minExponent} =
      {fun _ ↦ 1, fun _ ↦ 2} := by
    ext n
    simp only [quadraticExponent_two_neg_three_five D hA hB hC,
      minExponent_two_neg_three_five D hA hB hC, add_eq_right, mul_eq_zero, sub_eq_zero,
      Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
    norm_cast
  rw [leadingCoeffAtInfty_analyticNahmSum, h, Set.ncard_pair fun h ↦ by simpa using congrFun h 0]
  norm_num

end LeadingTerm

/-! ### Rank zero -/

open _root_.Complex in
/-- The rank-zero sum with `C = 1/2` changes sign over the same value of `q`. -/
example (D : NahmDatum ℝ (Fin 0)) (hC : D.C = 1 / 2) (τ : ℂ) :
    analyticNahmSum D (τ + 1) = -analyticNahmSum D τ := by
  simp only [analyticNahmSum_of_isEmpty, hC, ofReal_div, ofReal_one, ofReal_ofNat]
  rw [mul_add, mul_one,
    show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring,
    exp_add_pi_mul_I]

/-- In rank zero a modular Nahm sum is constant: the bound at the cusps for `D` gives `C ≥ 0`, and
the bound for the datum with constant `-C`, whose Nahm sum is the inverse, gives `C ≤ 0`. -/
example {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (D : NahmDatum ℝ (Fin 0))
    (h : ∀ γ ∈ Γ, ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ) : D.C = 0 := by
  have hneg (D : NahmDatum ℝ (Fin 0))
      (h : ∀ γ ∈ Γ, ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ) : 0 ≤ D.C := by
    simpa [nahmRogersValue_def] using neg_nahmRogersValue_div_le_minExponent D h
  refine le_antisymm (neg_nonneg.1 (hneg ⟨D.A, D.B, -D.C, D.posDef⟩ fun γ hγ τ ↦ ?_)) (hneg D h)
  have hinv := congrArg (·⁻¹) (h γ hγ τ)
  simpa [analyticNahmSum_of_isEmpty, ← Complex.exp_neg] using hinv

/-! ### The Rogers–Ramanujan matrix -/

section RogersRamanujan

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (D : NahmDatum ℝ (Fin 1)) (hA : D.A = 2)
  (h : ∀ γ ∈ Γ, ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ)

include hA h

/-- A modular Nahm sum with `A = 2` has order `-1/60` at the cusp `0`. -/
example : orderAtInfty (fun τ : ℍ ↦ analyticNahmSum D (ModularGroup.S • τ : ℍ)) =
    (-1 / 60 : ℝ) := by
  rw [orderAtInfty_analyticNahmSum_S_smul D h, hA, nahmRogersValue_two]
  congr 1
  simp
  field_simp
  norm_num

/-- The constant of a modular Nahm sum with `A = 2` is at least `-1/60`, the constant of the first
Rogers–Ramanujan function. -/
example : -1 / 60 ≤ D.C := by
  refine le_trans (le_of_eq ?_)
    ((neg_nahmRogersValue_div_le_minExponent D h).trans D.minExponent_le_C)
  rw [hA, nahmRogersValue_two]
  simp
  field_simp
  norm_num

end RogersRamanujan

end TauCeti.Examples
