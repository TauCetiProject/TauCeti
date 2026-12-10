/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Richardson extrapolation

For values `A j = A(h_j)` of a quantity computed on the geometric steps `h_j = q^j h₀` and
exponents `p 0, p 1, …`, the *Richardson tableau* is `T_{j,0} = A j` and
`T_{j,k+1} = T_{j,k} + (T_{j,k} - T_{j-1,k}) / (q^{-p k} - 1)`. Column `k + 1` eliminates the
term `h^{p k}` from column `k`: if `A j` has the asymptotic expansion
`a₀ + Σ_{i<k} c_i h_j^{p i} + O(h_j^{p k})` for every `k ≤ K`, then
`T_{j+k,k} - a₀ = O(h_j^{p k})` for every `k ≤ K`. This implies convergence to `a₀` when
`0 < q < 1` and `p k > 0`.

The proof follows the surviving terms: in column `k` the coefficient of `h^{p i}` is multiplied by
`∏_{l<k} (q^{-p l} - q^{-p i}) / (q^{-p l} - 1)`, which vanishes for `i < k`. No ordering of the
exponents and no bound `q < 1` is needed for the error bound, only `q > 0` and `p k ≠ 0` for the
columns that are formed.

## Main definitions

* `TauCeti.richardsonTableau A q p j k`: the Richardson tableau `T_{j,k}`.

## Main statements

* `TauCeti.richardsonTableau_sub_sum_isBigO`: column `k` of the tableau has the expansion of `A`
  with the terms `h^{p i}`, `i < k`, removed and the others rescaled.
* `TauCeti.richardsonTableau_sub_isBigO`: column `k ≤ K` has error `O(h_j^{p k})` relative to `a₀`.

## References

* W. Gautschi, *Numerical Analysis*, 2nd ed., Birkhäuser, 2012: §3.2.7, (3.84) and (3.87),
  and Theorem 3.2.2, p. 191.
-/

public section

open Filter Asymptotics Finset

namespace TauCeti

/-- The **Richardson tableau** of a sequence `A j = A(h_j)` on the geometric steps
`h_j = q^j h₀`, eliminating the exponents `p 0, p 1, …` in turn: `T_{j,0} = A j` and
`T_{j,k+1} = T_{j,k} + (T_{j,k} - T_{j-1,k}) / (q^{-p k} - 1)`. It is used for `j ≥ k`. -/
noncomputable def richardsonTableau (A : ℕ → ℝ) (q : ℝ) (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | j, 0 => A j
  | j, k + 1 => richardsonTableau A q p j k +
      (richardsonTableau A q p j k - richardsonTableau A q p (j - 1) k) / (q ^ (-p k) - 1)

variable (A : ℕ → ℝ) (q : ℝ) (p : ℕ → ℝ)

/-- Column `0` of the Richardson tableau is the sequence itself. -/
@[simp]
theorem richardsonTableau_zero (j : ℕ) : richardsonTableau A q p j 0 = A j := by
  rw [richardsonTableau]

/-- The recursion of the Richardson tableau. -/
theorem richardsonTableau_succ (j k : ℕ) :
    richardsonTableau A q p j (k + 1) = richardsonTableau A q p j k +
      (richardsonTableau A q p j k - richardsonTableau A q p (j - 1) k) / (q ^ (-p k) - 1) := by
  rw [richardsonTableau]

/-- For `q = 1` every denominator `1 ^ (-p k) - 1` is `0`, so every column of the tableau is the
sequence itself. -/
@[simp]
theorem richardsonTableau_one (j k : ℕ) : richardsonTableau A 1 p j k = A j := by
  induction k with
  | zero => exact richardsonTableau_zero A 1 p j
  | succ k ih => simp [richardsonTableau_succ, ih]

variable {A q p}

/-- **The surviving terms of the Richardson tableau.** Let `q > 0` and `q^{-p l} ≠ 1` for `l < k`,
and let `A j - (a₀ + Σ_{i<m} c_i (q^j)^{p i}) = O((q^j)^{p m})`. Then for
`k ≤ m`, `T_{j+k,k} - a₀` equals `Σ_{k≤i<m} c_i ρ_{k,i} (q^{j+k})^{p i} + O((q^j)^{p m})`
with `ρ_{k,i} = ∏_{l<k} (q^{-p l} - q^{-p i}) / (q^{-p l} - 1)`. -/
theorem richardsonTableau_sub_sum_isBigO (hq0 : 0 < q) {a₀ : ℝ} {c : ℕ → ℝ} {k m : ℕ}
    (hp : ∀ l < k, q ^ (-p l) ≠ 1)
    (hA : (fun j ↦ A j - (a₀ + ∑ i ∈ range m, c i * (q ^ j) ^ p i)) =O[atTop]
      fun j ↦ (q ^ j) ^ p m) (hkm : k ≤ m) :
    (fun j ↦ richardsonTableau A q p (j + k) k - a₀ - ∑ i ∈ Ico k m,
      c i * (∏ l ∈ range k, (q ^ (-p l) - q ^ (-p i)) / (q ^ (-p l) - 1)) *
        (q ^ (j + k)) ^ p i) =O[atTop] fun j ↦ (q ^ j) ^ p m := by
  -- `(q^{j+1})^s = q^s (q^j)^s` and `q^{-s} q^s = 1`.
  have hshift (j : ℕ) (s : ℝ) : (q ^ (j + 1)) ^ s = q ^ s * (q ^ j) ^ s := by
    rw [pow_succ, Real.mul_rpow (by positivity) hq0.le, mul_comm]
  have hinv (s : ℝ) : q ^ (-s) * q ^ s = 1 := by
    rw [Real.rpow_neg hq0.le, inv_mul_cancel₀ (by positivity)]
  revert hp hkm
  induction k with
  | zero =>
    intro _ _
    simpa [sub_sub, Nat.Ico_zero_eq_range] using hA
  | succ k ih =>
    intro hp hkm
    have hr : q ^ (-p k) - 1 ≠ 0 := sub_ne_zero.2 (hp k (by omega))
    set E : ℕ → ℝ := fun j ↦ richardsonTableau A q p (j + k) k - a₀ - ∑ i ∈ Ico k m,
      c i * (∏ l ∈ range k, (q ^ (-p l) - q ^ (-p i)) / (q ^ (-p l) - 1)) * (q ^ (j + k)) ^ p i
    have hE : E =O[atTop] fun j ↦ (q ^ j) ^ p m :=
      ih (fun l hl ↦ hp l (by omega)) (by omega)
    have hE1 : (fun j ↦ E (j + 1)) =O[atTop] fun j ↦ (q ^ j) ^ p m := by
      refine (hE.comp_tendsto (tendsto_add_atTop_nat 1)).trans ?_
      simp only [Function.comp_def, hshift]
      exact isBigO_const_mul_self _ _ _
    refine (hE1.add ((hE1.sub hE).const_mul_left (q ^ (-p k) - 1)⁻¹)).congr_left fun j ↦ ?_
    -- Each term `c_i ρ_{k,i} (q^{j+k})^{p i}` of column `k` becomes the corresponding term of
    -- column `k + 1`; the term `i = k` vanishes.
    have hterm (i : ℕ) (ρ : ℝ) : c i * ρ * (q ^ (j + 1 + k)) ^ p i +
        (c i * ρ * (q ^ (j + 1 + k)) ^ p i - c i * ρ * (q ^ (j + k)) ^ p i) / (q ^ (-p k) - 1) =
        c i * (ρ * ((q ^ (-p k) - q ^ (-p i)) / (q ^ (-p k) - 1))) * (q ^ (j + 1 + k)) ^ p i := by
      rw [add_right_comm j 1 k, hshift]
      have key : 1 + (1 - q ^ (-p i)) / (q ^ (-p k) - 1) =
          (q ^ (-p k) - q ^ (-p i)) / (q ^ (-p k) - 1) := by
        field_simp
        ring
      linear_combination (c i * ρ * q ^ p i * (q ^ (j + k)) ^ p i) * key +
        (c i * ρ * (q ^ (j + k)) ^ p i / (q ^ (-p k) - 1)) * hinv (p i)
    have hsum := sum_congr rfl fun i (_ : i ∈ Ico k m) ↦
      hterm i (∏ l ∈ range k, (q ^ (-p l) - q ^ (-p i)) / (q ^ (-p l) - 1))
    rw [sum_eq_sum_Ico_succ_bot (by omega : k < m) (fun i ↦ c i * _ * _)] at hsum
    simp only [sub_self, zero_div, mul_zero, zero_mul, zero_add] at hsum
    rw [sum_add_distrib, ← sum_div, sum_sub_distrib] at hsum
    rw [(by omega : j + (k + 1) = j + 1 + k), richardsonTableau_succ,
      (by omega : j + 1 + k - 1 = j + k)]
    simp only [prod_range_succ, ← hsum, E]
    ring

/-- **Repeated Richardson extrapolation** (Gautschi, *Numerical Analysis*, Theorem 3.2.2): if
`A j` has the asymptotic expansion `a₀ + Σ_i c_i h_j^{p i}` through the exponent `p K`, with
`h_j = q^j`, `q > 0` and `p k ≠ 0` for `k < K`, then column `k ≤ K` has error
`T_{j+k,k} - a₀ = O(h_j^{p k})`. Thus it converges to `a₀` with that order when `0 < q < 1`
and `p k > 0`. -/
theorem richardsonTableau_sub_isBigO (hq0 : 0 < q) {a₀ : ℝ} {c : ℕ → ℝ} {K : ℕ}
    (hp : ∀ k < K, p k ≠ 0)
    (hA : ∀ k ≤ K, (fun j ↦ A j - (a₀ + ∑ i ∈ range k, c i * (q ^ j) ^ p i)) =O[atTop]
      fun j ↦ (q ^ j) ^ p k) :
    ∀ k ≤ K, (fun j ↦ richardsonTableau A q p (j + k) k - a₀) =O[atTop]
      fun j ↦ (q ^ j) ^ p k := by
  intro k hk
  rcases eq_or_ne q 1 with rfl | hq1
  · -- For `q = 1` the tableau is constant in `k` and every bound is `O(1)`.
    simpa [Function.comp_def] using
      (hA 0 (Nat.zero_le _)).comp_tendsto (tendsto_add_atTop_nat k)
  have hp' (l : ℕ) (hl : l < K) : q ^ (-p l) ≠ 1 := by
    rw [Ne, ← Real.rpow_zero q, Real.rpow_right_inj hq0 hq1]
    simpa using hp l hl
  simpa using richardsonTableau_sub_sum_isBigO hq0
    (fun l hl ↦ hp' l (by omega)) (hA k hk) le_rfl

end TauCeti
