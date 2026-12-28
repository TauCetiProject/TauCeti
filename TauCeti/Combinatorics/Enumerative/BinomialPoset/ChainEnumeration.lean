/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Indicator
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reduced
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Chain enumeration in binomial posets

Let `P` be a binomial poset with factorial function `B`, and let `F = ∑ i, X ^ i / B i` over `ℚ`.
The numbers of elements, of multichains and chains with a given number of steps, of all chains, and
of chains with prescribed step lengths in an interval `[s, t]` of `P` are the values at `(s, t)` of
reduced incidence functions, and the values of the zeta polynomial of `[s, t]` are linear
combinations of the numbers of chains. So they all depend only on the length `n` of `[s, t]`, and
the isomorphism `TauCeti.IsBinomialPoset.reducedEquivPowerSeries` computes their generating
functions.

A generating function `∑ n, a n * X ^ n / B n = G`, where `a n` is the number attached to the
intervals of length `n`, is stated here as the equality of `a n / B n` with the coefficient of
`X ^ n` in `G`, for every interval `[s, t]` of length `n`. This includes that the number depends
only on the length. A binomial poset has intervals of every length
(`TauCeti.IsBinomialPoset.exists_grade_eq`), so these equalities determine `G`.

For `P = ℕ`, where `F = 1 / (1 - X)`, the chains from `s` to `t` are the compositions of `t - s`;
for the finite subsets of an infinite set, where `F = exp X`, they are the ordered set partitions
of `t \ s`.

## Main results

Here `[s, t]` is an interval of length `n`.

* `TauCeti.IsBinomialPoset.numMultichains_div_eq_coeff`: the number of multichains with `m` steps
  from `s` to `t` has the generating function `F ^ m`.
* `TauCeti.IsBinomialPoset.card_Icc_div_eq_coeff`: the number of elements of `[s, t]` has the
  generating function `F ^ 2`.
* `TauCeti.IsBinomialPoset.numChains_div_eq_coeff`: the number of chains of length `k` from `s` to
  `t` has the generating function `(F - 1) ^ k`.
* `TauCeti.IsBinomialPoset.eval_zetaPoly_div_eq_coeff`,
  `TauCeti.IsBinomialPoset.eval_intCast_zetaPoly_div_eq_coeff`: the value at `r` of the zeta
  polynomial of `[s, t]` has the generating function `F ^ r`, for rational and for integral `r`.
* `TauCeti.IsBinomialPoset.card_chainsBetween_div_eq_coeff`: the number of all chains from `s` to
  `t` has the generating function `(2 - F)⁻¹`.
* `TauCeti.IsBinomialPoset.natCard_relSeries_div_eq_coeff`: for a set `S` of positive integers, the
  number of chains from `s` to `t` all of whose steps have length in `S` has the generating function
  `(1 - ∑ i ∈ S, X ^ i / B i)⁻¹`.
  `TauCeti.IsBinomialPoset.natCard_relSeries_two_le_div_eq_coeff` is the case of steps of length at
  least `2`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18: Examples 3.18.6 and
  3.18.8–3.18.11, and (3.92).
* R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*, J. Combin. Theory
  Ser. A 20 (1976), 336–356.
-/

public section

open Finset PowerSeries IncidenceAlgebra
open scoped Ring

namespace TauCeti.IsBinomialPoset

variable {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P]
  {B : ℕ → ℕ} {s t : P}

/-- The series `∑ i, X ^ i / B i` has constant coefficient `1`, so it is a unit. -/
theorem constantCoeff_mk_inv_factorial (h : IsBinomialPoset P B) :
    constantCoeff (.mk fun n ↦ (B n : ℚ)⁻¹ : ℚ⟦X⟧) = 1 := by
  rw [constantCoeff_mk, h.factorial_zero, Nat.cast_one, inv_one]

/-- If a reduced function has the value `a` on an interval of length `n` and the power series `G`,
then `a / B n` is the coefficient of `X ^ n` in `G`. -/
private theorem div_eq_coeff [DecidableEq P] (h : IsBinomialPoset P B)
    (f : h.reducedIncidenceAlgebra ℚ) (hst : s ≤ t) {a : ℚ} {G : ℚ⟦X⟧}
    (ha : (f : IncidenceAlgebra ℚ P) s t = a) (hG : h.reducedEquivPowerSeries ℚ f = G) :
    a / B (grade ℕ t - grade ℕ s) = coeff (grade ℕ t - grade ℕ s) G := by
  rw [← hG, h.coeff_reducedEquivPowerSeries f hst, ha, smul_eq_mul, div_eq_inv_mul]

/-- The reduced incidence algebra contains `ζ`, with the power series `∑ i, X ^ i / B i`. -/
private theorem exists_coe_eq_zeta [DecidableEq P] [DecidableLE P] (h : IsBinomialPoset P B) :
    ∃ Z : h.reducedIncidenceAlgebra ℚ, (Z : IncidenceAlgebra ℚ P) = zeta ℚ ∧
      h.reducedEquivPowerSeries ℚ Z = .mk fun n ↦ (B n : ℚ)⁻¹ :=
  ⟨_, rfl, h.reducedEquivPowerSeries_zeta⟩

/-- **The number of multichains with `m` steps** in a binomial poset: if `[s, t]` has length `n`,
then the number of multichains `s = t₀ ≤ t₁ ≤ ⋯ ≤ tₘ = t`, divided by `B n`, is the coefficient of
`X ^ n` in `F ^ m`, where `F = ∑ i, X ^ i / B i`. -/
theorem numMultichains_div_eq_coeff (h : IsBinomialPoset P B) (m : ℕ) (hst : s ≤ t) :
    (numMultichains m s t : ℚ) / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) ((.mk fun n ↦ (B n : ℚ)⁻¹) ^ m) := by
  classical
  obtain ⟨Z, hZ, hφ⟩ := h.exists_coe_eq_zeta
  refine h.div_eq_coeff (Z ^ m) hst ?_ ?_
  · rw [SubmonoidClass.coe_pow, hZ, zeta_pow_apply]
  · rw [map_pow, hφ]

/-- **The number of elements of an interval** of a binomial poset: if `[s, t]` has length `n`, then
`#[s, t] / B n` is the coefficient of `X ^ n` in `F ^ 2`, where `F = ∑ i, X ^ i / B i`. -/
theorem card_Icc_div_eq_coeff (h : IsBinomialPoset P B) (hst : s ≤ t) :
    (#(Icc s t) : ℚ) / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) ((.mk fun n ↦ (B n : ℚ)⁻¹) ^ 2) := by
  classical
  rw [← h.numMultichains_div_eq_coeff 2 hst, ← zeta_pow_apply, sq, zeta_mul_zeta]

/-- **The number of chains of length `k`** in a binomial poset: if `[s, t]` has length `n`, then the
number of chains `s = t₀ < t₁ < ⋯ < tₖ = t`, divided by `B n`, is the coefficient of `X ^ n` in
`(F - 1) ^ k`, where `F = ∑ i, X ^ i / B i`. -/
theorem numChains_div_eq_coeff [DecidableEq P] (h : IsBinomialPoset P B) (k : ℕ) (hst : s ≤ t) :
    (numChains k s t : ℚ) / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) (((.mk fun n ↦ (B n : ℚ)⁻¹) - 1) ^ k) := by
  classical
  obtain ⟨Z, hZ, hφ⟩ := h.exists_coe_eq_zeta
  refine h.div_eq_coeff ((Z - 1) ^ k) hst ?_ ?_
  · simp [hZ, zeta_sub_one_pow_apply]
  · rw [map_pow, map_sub, map_one, hφ]

/-- **The number of all chains** in a binomial poset: if `[s, t]` has length `n`, then the number of
chains from `s` to `t`, divided by `B n`, is the coefficient of `X ^ n` in `(2 - F)⁻¹`, where
`F = ∑ i, X ^ i / B i`. -/
theorem card_chainsBetween_div_eq_coeff [DecidableEq P] (h : IsBinomialPoset P B) (hst : s ≤ t) :
    (#(chainsBetween s t) : ℚ) / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) (2 - .mk fun n ↦ (B n : ℚ)⁻¹)⁻¹ʳ := by
  classical
  obtain ⟨Z, hZ, hφ⟩ := h.exists_coe_eq_zeta
  have h2 : ((2 - Z : h.reducedIncidenceAlgebra ℚ) : IncidenceAlgebra ℚ P) =
      2 - zeta ℚ := by
    simp [← one_add_one_eq_two, hZ]
  refine h.div_eq_coeff (2 - Z)⁻¹ʳ hst ?_ ?_
  · rw [coe_ringInverse_reducedIncidenceAlgebra, h2, inverse_two_sub_zeta_apply]
  · rw [map_ringInverse, map_sub, map_ofNat, hφ]

/-- **Chains with prescribed step lengths** in a binomial poset: let `S` be a set of positive
integers. If `[s, t]` has length `n`, then the number of chains `s = t₀ < t₁ < ⋯ < tₖ = t`, of any
length `k`, for which all the intervals `[tᵢ, tᵢ₊₁]` have length in `S`, divided by `B n`, is the
coefficient of `X ^ n` in `(1 - ∑ i ∈ S, X ^ i / B i)⁻¹`. -/
theorem natCard_relSeries_div_eq_coeff (h : IsBinomialPoset P B) {S : Set ℕ} (hS : 0 ∉ S)
    (hst : s ≤ t) :
    (Nat.card ({p : RelSeries {(x, y) : P × P | x ≤ y ∧ grade ℕ y - grade ℕ x ∈ S} |
        p.head = s ∧ p.last = t} : Set _) : ℚ) / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) (1 - .mk (S.indicator fun n ↦ (B n : ℚ)⁻¹))⁻¹ʳ := by
  classical
  have hr (x y : P) (hxy : x ≤ y ∧ grade ℕ y - grade ℕ x ∈ S) : x < y :=
    hxy.1.lt_of_ne fun he ↦ hS (by simpa [he] using hxy.2)
  -- The indicator of the steps has the value `1` on the intervals with length in `S`.
  have hκ (x y : P) (hxy : x ≤ y) :
      indicator ℚ _ hr x y = S.indicator 1 (grade ℕ y - grade ℕ x) := by
    simp [Set.indicator_apply, hxy]
  let κ : h.reducedIncidenceAlgebra ℚ := ⟨indicator ℚ _ hr,
    h.mem_reducedIncidenceAlgebra.2 (isReducedFun_iff_exists.2 ⟨_, hκ⟩)⟩
  have hφ : h.reducedEquivPowerSeries ℚ κ = .mk (S.indicator fun n ↦ (B n : ℚ)⁻¹) := by
    rw [h.reducedEquivPowerSeries_eq_mk hκ]
    ext n
    simp [Set.indicator_apply]
  refine h.div_eq_coeff (1 - κ)⁻¹ʳ hst ?_ ?_
  · simp [κ, inverse_one_sub_indicator_apply_eq_natCard_relSeries]
  · rw [map_ringInverse, map_sub, map_one, hφ]

/-- **Chains without steps of length one** in a binomial poset: if `[s, t]` has length `n`, then the
number of chains `s = t₀ < t₁ < ⋯ < tₖ = t`, of any length `k`, for which all the intervals
`[tᵢ, tᵢ₊₁]` have length at least `2`, divided by `B n`, is the coefficient of `X ^ n` in
`(2 + X - F)⁻¹`, where `F = ∑ i, X ^ i / B i`. Since `B 0 = B 1 = 1`, this series is
`(1 - ∑ i ≥ 2, X ^ i / B i)⁻¹`. -/
theorem natCard_relSeries_two_le_div_eq_coeff (h : IsBinomialPoset P B) (hst : s ≤ t) :
    (Nat.card ({p : RelSeries {(x, y) : P × P | x ≤ y ∧ 2 ≤ grade ℕ y - grade ℕ x} |
        p.head = s ∧ p.last = t} : Set _) : ℚ) / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) (2 + X - .mk fun n ↦ (B n : ℚ)⁻¹)⁻¹ʳ := by
  have hF : (.mk ((Set.Ici 2).indicator fun n ↦ (B n : ℚ)⁻¹) : ℚ⟦X⟧) =
      (.mk fun n ↦ (B n : ℚ)⁻¹) - 1 - X := by
    ext n
    match n with
    | 0 => simp [h.factorial_zero]
    | 1 => simp [h.factorial_one, coeff_one]
    | n + 2 => simp [coeff_one, coeff_X]
  have hsub (F : ℚ⟦X⟧) : 2 + X - F = 1 - (F - 1 - X) := by ring
  rw [hsub, ← hF]
  -- Membership in `Set.Ici 2` is by definition `2 ≤ _`; the relation occurs in the type of `p`.
  exact h.natCard_relSeries_div_eq_coeff (S := Set.Ici 2) (by simp) hst

/-- **The zeta polynomial** of an interval of a binomial poset: if `[s, t]` has length `n` and `r`
is rational, then the value at `r` of the zeta polynomial of `[s, t]`, divided by `B n`, is the
coefficient of `X ^ n` in `F ^ r = ∑ k, (r choose k) (F - 1) ^ k`, where `F = ∑ i, X ^ i / B i`. -/
theorem eval_zetaPoly_div_eq_coeff [DecidableEq P] (h : IsBinomialPoset P B) (r : ℚ)
    (hst : s ≤ t) :
    (zetaPoly s t).eval r / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) (binomialPow (.mk fun n ↦ (B n : ℚ)⁻¹) r) := by
  -- Both sides are sums over `k`, of which only the terms with `k < #[s, t]` or `k ≤ n` matter.
  set N := #(Icc s t) + (grade ℕ t - grade ℕ s) + 1
  rw [eval_zetaPoly_eq_sum_range r (N := N) (by lia), sum_div, binomialPow_def,
    coeff_subst_eq_sum_range_of_lt _ (by simp [h.constantCoeff_mk_inv_factorial])
      (show grade ℕ t - grade ℕ s < N by lia)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_assoc, h.numChains_div_eq_coeff k hst, binomialSeries_coeff, smul_eq_mul, smul_eq_mul,
    mul_one]

/-- **The zeta polynomial at the integers** in a binomial poset: let `u` be the series
`F = ∑ i, X ^ i / B i` as a unit. If `[s, t]` has length `n`, then the value at the integer `z` of
the zeta polynomial of `[s, t]`, divided by `B n`, is the coefficient of `X ^ n` in `F ^ z`. -/
theorem eval_intCast_zetaPoly_div_eq_coeff [DecidableEq P] (h : IsBinomialPoset P B) {u : ℚ⟦X⟧ˣ}
    (hu : (u : ℚ⟦X⟧) = .mk fun n ↦ (B n : ℚ)⁻¹) (z : ℤ) (hst : s ≤ t) :
    (zetaPoly s t).eval (z : ℚ) / B (grade ℕ t - grade ℕ s) =
      coeff (grade ℕ t - grade ℕ s) (u ^ z : ℚ⟦X⟧ˣ).val := by
  have hu1 : constantCoeff (u : ℚ⟦X⟧) = 1 := hu ▸ h.constantCoeff_mk_inv_factorial
  rw [h.eval_zetaPoly_div_eq_coeff z hst, ← hu, binomialPow_intCast hu1]

end TauCeti.IsBinomialPoset
