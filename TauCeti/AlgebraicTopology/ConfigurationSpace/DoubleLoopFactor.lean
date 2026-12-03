/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
public import TauCeti.AlgebraicTopology.ConfigurationSpace.WeightedSquarefree
import TauCeti.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.InvOneSubPow
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Double-loop factors and the weighted diagonal of the squarefree Euler product

For `n ≥ 4` and `r ≥ 1`, the `r`-th double-loop factor is the formal power series
`(1 - (-t) ^ (r (n - 2) - 1)) ^ (-e_r(n, N))` over `ℚ`, where `e_r(n, N)` are the signed Euler
exponents. The product `∏_{r ≥ 1}` of these factors is the generating function of the stable
twisted cohomology of the configuration spaces of `ℂ` in Browning–Sawin, Corollary 7.5; the same
product is the rational Poincaré series of the double loop space of a wedge of `N` spheres of
dimension `n - 1` (op. cit., §7).

The exponents `r (n - 2) - 1` are positive, so the product converges coefficientwise, and the
coefficient of `t ^ j` only involves the first `j` factors. This file identifies that coefficient
with the weighted diagonal `i = m (n - 2) - j` of the bivariate squarefree Euler product
`∏_{r ≥ 1} (1 - q U ^ r) ^ (-e_r(n, N))`: substituting `q = (-t)⁻¹` and `U = (-t) ^ (n - 2)` sends
`q U ^ r` to `(-t) ^ (r (n - 2) - 1)`, and the monomial `q ^ i U ^ m` to `(-t) ^ (m (n - 2) - i)`.
Every monomial of the bivariate product has `i ≤ m`, so only `m` with `m (n - 3) ≤ j` contribute.

## Main definitions

* `TauCeti.doubleLoopFactor n N r hn hr`: the factor `(1 - (-t) ^ (r (n - 2) - 1)) ^ (-e_r(n, N))`.

## Main results

* `TauCeti.doubleLoopExponent_ne_zero`: the exponent `r (n - 2) - 1` is positive.
* `TauCeti.doubleLoopFactor_eq_expand`, `TauCeti.doubleLoopFactor_mul_one_sub_neg_X_pow_pow`: the
  factor is the integer power of `1 - (-t) ^ (r (n - 2) - 1)` with exponent `-e_r(n, N)`.
* `TauCeti.constantCoeff_doubleLoopFactor`, `TauCeti.X_pow_dvd_doubleLoopFactor_sub_one`: the
  factor is `1` modulo `t ^ (r (n - 2) - 1)`.
* `TauCeti.multipliable_doubleLoopFactor`, `TauCeti.coeff_tprod_doubleLoopFactor`: the infinite
  product converges coefficientwise, and its coefficient of `t ^ j` is that of the first `j`
  factors.
* `TauCeti.coeff_prod_doubleLoopFactor`: the coefficient of `t ^ j` is `(-1) ^ j` times the sum
  over `m ≤ d` of the coefficients of `q ^ (m (n - 2) - j)` in the squarefree count polynomials
  `TauCeti.weightedSquarefreeCountPolynomial n N m`, whenever `j ≤ d (n - 3)`.

## References

* T. Browning, W. Sawin, *A geometric version of the circle method*, Ann. of Math. 191 (2020),
  Lemma 7.4, Corollary 7.5 and equation (7.3).
-/

public section

open Finset PowerSeries

namespace TauCeti

/-- The exponent `r (n - 2) - 1` of `-t` in the `r`-th double-loop factor is positive for `n ≥ 4`
and `r ≥ 1`. -/
theorem doubleLoopExponent_ne_zero {n r : ℕ} (hn : 4 ≤ n) (hr : 0 < r) :
    r * (n - 2) - 1 ≠ 0 := by
  have := Nat.mul_le_mul hr (show 2 ≤ n - 2 by omega)
  omega

/-- The `r`-th **double-loop factor** `(1 - (-t) ^ (r (n - 2) - 1)) ^ (-e_r(n, N))` for `n ≥ 4`
and `r ≥ 1`: the binomial series `(1 + X) ^ (-e_r(n, N))` with the monomial
`(-1) ^ (r (n - 2)) t ^ (r (n - 2) - 1)` substituted for `X`. The hypotheses make the substituted
degree `r (n - 2) - 1` positive. -/
noncomputable def doubleLoopFactor (n N r : ℕ) (_hn : 4 ≤ n) (_hr : 0 < r) : ℚ⟦X⟧ :=
  subst (C ((-1 : ℚ) ^ (r * (n - 2))) * X ^ (r * (n - 2) - 1))
    (binomialSeries ℚ (-eulerExponent n N r))

/-- The double-loop factor is the integer power `(1 - Y) ^ (-e_r(n, N))`, written as the unit
`(1 - Y)⁻¹ ^ e_r(n, N)`, evaluated at `Y = (-t) ^ (r (n - 2) - 1)`. -/
theorem doubleLoopFactor_eq_expand (n N r : ℕ) (hn : 4 ≤ n) (hr : 0 < r) :
    doubleLoopFactor n N r hn hr =
      expand (r * (n - 2) - 1) (doubleLoopExponent_ne_zero hn hr)
        (rescale ((-1 : ℚ) ^ (r * (n - 2) - 1))
          ↑(invOneSubPow ℚ 1 ^ eulerExponent n N r)) := by
  have hsign : (-1 : ℚ) * (-1) ^ (r * (n - 2)) = (-1) ^ (r * (n - 2) - 1) := by
    obtain ⟨w, hw⟩ : ∃ w, r * (n - 2) = w + 1 :=
      ⟨r * (n - 2) - 1, by have := doubleLoopExponent_ne_zero hn hr; omega⟩
    rw [hw, Nat.add_sub_cancel, pow_succ', neg_one_mul, neg_one_mul, neg_neg]
  rw [doubleLoopFactor, subst_C_mul_X_pow _ (doubleLoopExponent_ne_zero hn hr),
    ← rescale_neg_one_invOneSubPow_zpow, ← RingHom.comp_apply, ← rescale_mul, hsign]

/-- The double-loop factor is the formal power `(1 - (-t) ^ (r (n - 2) - 1)) ^ (-e)` with
`e = e_r(n, N)`, for exponents of either sign: multiplying it by the `e⁺`-th power of
`1 - (-t) ^ (r (n - 2) - 1)` gives the `e⁻`-th power. -/
theorem doubleLoopFactor_mul_one_sub_neg_X_pow_pow (n N r : ℕ) (hn : 4 ≤ n) (hr : 0 < r) :
    doubleLoopFactor n N r hn hr * (1 - (-X) ^ (r * (n - 2) - 1)) ^ (eulerExponent n N r).toNat =
      (1 - (-X) ^ (r * (n - 2) - 1)) ^ (-eulerExponent n N r).toNat := by
  set e := eulerExponent n N r
  set u := invOneSubPow ℚ 1
  have hkey : (↑(u ^ e) : ℚ⟦X⟧) * (↑u⁻¹ : ℚ⟦X⟧) ^ e.toNat = (↑u⁻¹ : ℚ⟦X⟧) ^ (-e).toNat := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow', ← zpow_add]
    congr 2
    omega
  have hX : rescale (-1 : ℚ) (expand (r * (n - 2) - 1) (doubleLoopExponent_ne_zero hn hr)
      (↑u⁻¹ : ℚ⟦X⟧)) =
      1 - (-X) ^ (r * (n - 2) - 1) := by
    rw [val_inv_invOneSubPow, pow_one, map_sub, map_one, expand_X, map_sub, map_one, map_pow,
      rescale_X, map_neg, map_one, neg_one_mul]
  rw [doubleLoopFactor_eq_expand, ← rescale_expand, ← hX, ← map_pow, ← map_pow, ← map_mul,
    ← map_mul, hkey, map_pow, map_pow]

/-- The double-loop factors have constant coefficient `1`. -/
@[simp]
theorem constantCoeff_doubleLoopFactor (n N r : ℕ) (hn : 4 ≤ n) (hr : 0 < r) :
    constantCoeff (doubleLoopFactor n N r hn hr) = 1 := by
  simp [doubleLoopFactor_eq_expand, constantCoeff_expand, constantCoeff_rescale]

/-- The `r`-th double-loop factor is `1` modulo `t ^ (r (n - 2) - 1)`: its first possible
positive degree is `r (n - 2) - 1`. -/
theorem X_pow_dvd_doubleLoopFactor_sub_one (n N r : ℕ) (hn : 4 ≤ n) (hr : 0 < r) :
    X ^ (r * (n - 2) - 1) ∣ doubleLoopFactor n N r hn hr - 1 := by
  rw [doubleLoopFactor_eq_expand]
  simpa [constantCoeff_rescale] using
    X_pow_dvd_expand_sub_C_constantCoeff (R := ℚ) _ _ (rescale ((-1 : ℚ) ^ (r * (n - 2) - 1))
      ↑(invOneSubPow ℚ 1 ^ eulerExponent n N r))

/-- The expansion degree `r (n - 2) - 1` of the `r`-th double-loop factor, as a positive
integer. -/
private def doubleLoopDegree (n : ℕ) (hn : 4 ≤ n) (r : ℕ+) : ℕ+ :=
  ⟨r * (n - 2) - 1, Nat.pos_of_ne_zero (doubleLoopExponent_ne_zero hn r.pos)⟩

private theorem coe_doubleLoopDegree (n : ℕ) (hn : 4 ≤ n) (r : ℕ+) :
    (doubleLoopDegree n hn r : ℕ) = r * (n - 2) - 1 :=
  (rfl)

private theorem two_mul_le_mul_sub_two {n : ℕ} (hn : 4 ≤ n) (r : ℕ) : 2 * r ≤ r * (n - 2) := by
  have := Nat.mul_le_mul_left r (show 2 ≤ n - 2 by omega)
  omega

-- The coercion of `doubleLoopDegree n hn r` is `r * (n - 2) - 1` by definition.
private theorem doubleLoopFactor_eq_expand_pnat (n N : ℕ) (hn : 4 ≤ n) (r : ℕ+) :
    doubleLoopFactor n N r hn r.pos =
      expand (doubleLoopDegree n hn r) (doubleLoopDegree n hn r).ne_zero
        (rescale ((-1 : ℚ) ^ (r * (n - 2) - 1)) ↑(invOneSubPow ℚ 1 ^ eulerExponent n N r)) :=
  doubleLoopFactor_eq_expand n N r hn r.pos

section Product

open scoped PowerSeries.WithPiTopology

/-- Only the factors with `r ≤ j + 1` have expansion degree at most `j`. -/
private theorem finite_doubleLoopDegree_le (n : ℕ) (hn : 4 ≤ n) (j : ℕ) :
    {r : ℕ+ | (doubleLoopDegree n hn r : ℕ) ≤ j}.Finite := by
  refine ((Set.finite_Iic (j + 1)).preimage PNat.coe_injective.injOn).subset fun r hr ↦ ?_
  simp only [Set.mem_ofPred_eq, coe_doubleLoopDegree] at hr
  simp only [Set.mem_preimage, Set.mem_Iic]
  have := two_mul_le_mul_sub_two hn r
  omega

/-- The double-loop factors have an infinite product in the coefficientwise topology. -/
theorem multipliable_doubleLoopFactor (n N : ℕ) (hn : 4 ≤ n) :
    Multipliable fun r : ℕ+ ↦ doubleLoopFactor n N r hn r.pos := by
  simp_rw [doubleLoopFactor_eq_expand_pnat]
  exact multipliable_expand (finite_doubleLoopDegree_le n hn) fun r ↦ by
    simp [constantCoeff_rescale]

/-- The coefficient of `t ^ j` in the infinite product of the double-loop factors is that of the
product of the first `j` factors. -/
theorem coeff_tprod_doubleLoopFactor (n N : ℕ) (hn : 4 ≤ n) (j : ℕ) :
    coeff j (∏' r : ℕ+, doubleLoopFactor n N r hn r.pos) =
      coeff j (∏ r ∈ range j, doubleLoopFactor n N (r + 1) hn r.succ_pos) := by
  have himage : ∏ r ∈ range j, doubleLoopFactor n N (r + 1) hn r.succ_pos =
      ∏ r ∈ (range j).map ⟨Nat.succPNat, Nat.succPNat_injective⟩,
        doubleLoopFactor n N r hn r.pos := by
    simp [prod_map]
  simp_rw [himage, doubleLoopFactor_eq_expand_pnat]
  refine coeff_tprod_expand (finite_doubleLoopDegree_le n hn)
    (fun r ↦ by simp [constantCoeff_rescale]) fun r hr ↦ ?_
  rw [coe_doubleLoopDegree] at hr
  have := two_mul_le_mul_sub_two hn r
  have := r.natPred_add_one
  exact mem_map.2 ⟨r.natPred, mem_range.2 (by omega), r.succPNat_natPred⟩

end Product

/-- The coefficient of `t ^ j` in the product of the first `j` double-loop factors, as a signed
sum over the exponent assignments `l` of the factors `k + 1`, `k ∈ s`, of double-loop degree `j`.
-/
private theorem coeff_prod_doubleLoopFactor_eq_sum (n N : ℕ) (hn : 4 ≤ n) {j : ℕ}
    {s : Finset ℕ} (hs : range j ⊆ s) :
    coeff j (∏ r ∈ range j, doubleLoopFactor n N (r + 1) hn r.succ_pos) =
      (-1) ^ j * ∑ l ∈ s.weightedFinsuppAntidiag (fun k ↦ doubleLoopDegree n hn k.succPNat) j,
        ((∏ k ∈ s, coeff (l k) (↑(invOneSubPow ℤ 1 ^ eulerExponent n N (k + 1)) : ℤ⟦X⟧) : ℤ) :
          ℚ) := by
  set g : ℕ → ℤ⟦X⟧ := fun k ↦ ↑(invOneSubPow ℤ 1 ^ eulerExponent n N (k + 1))
  set w : ℕ → ℕ+ := fun k ↦ doubleLoopDegree n hn k.succPNat
  have hfac (k : ℕ) : doubleLoopFactor n N (k + 1) hn k.succ_pos =
      expand (w k) (w k).ne_zero
        (rescale ((-1 : ℚ) ^ (w k : ℕ)) (PowerSeries.map (Int.castRingHom ℚ) (g k))) := by
    rw [map_invOneSubPow_zpow]
    simpa only [w, coe_doubleLoopDegree, Nat.succPNat_coe, Nat.succ_eq_add_one] using
      doubleLoopFactor_eq_expand_pnat n N hn k.succPNat
  rw [prod_congr rfl fun k _ ↦ hfac k, ← coeff_prod_expand_of_subset hs (fun k _ hk ↦ by
      simp only [mem_range, not_lt] at hk
      have := two_mul_le_mul_sub_two hn (k + 1)
      simp only [w, coe_doubleLoopDegree, Nat.succPNat_coe, Nat.succ_eq_add_one]
      omega)
    (fun k _ _ ↦ by simp [g, constantCoeff_rescale]), coeff_prod_expand, mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  simp only [g, coeff_rescale, coeff_map, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum,
    eq_intCast, Int.cast_prod, (mem_weightedFinsuppAntidiag.1 hl).2]

/-- Regrouping the exponent assignments of double-loop degree `j` by their squarefree degree
`m = ∑ (k + 1) l k`: the double-loop degree is `m (n - 2) - ∑ l k`, and `m ≤ d` once
`j ≤ d (n - 3)`. -/
private theorem sum_weightedFinsuppAntidiag_doubleLoopDegree {M : Type*} [AddCommMonoid M]
    (n : ℕ) (hn : 4 ≤ n) {j d : ℕ} (hd : j ≤ d * (n - 3)) (s : Finset ℕ)
    (F : (ℕ →₀ ℕ) → M) :
    ∑ l ∈ s.weightedFinsuppAntidiag (fun k ↦ doubleLoopDegree n hn k.succPNat) j, F l =
      ∑ m ∈ range (d + 1), if j ≤ m * (n - 2) then
        ∑ l ∈ s.weightedFinsuppAntidiag Nat.succPNat m with ∑ k ∈ s, l k = m * (n - 2) - j,
          F l
      else 0 := by
  -- The double-loop degree plus the number of factors is the squarefree degree times `n - 2`.
  have hkey (l : ℕ →₀ ℕ) : ∑ k ∈ s, (doubleLoopDegree n hn k.succPNat : ℕ) * l k +
      ∑ k ∈ s, l k = (∑ k ∈ s, (Nat.succPNat k : ℕ) * l k) * (n - 2) := by
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    have h1 : l k ≤ (k + 1) * (n - 2) * l k :=
      Nat.le_mul_of_pos_left _ (by have := two_mul_le_mul_sub_two hn (k + 1); omega)
    simp only [coe_doubleLoopDegree, Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.sub_one_mul,
      Nat.sub_add_cancel h1]
    ring
  rw [← sum_fiberwise_of_maps_to (g := fun l ↦ ∑ k ∈ s, (Nat.succPNat k : ℕ) * l k)
    (t := range (d + 1)) fun l hl ↦ ?_]
  · refine sum_congr rfl fun m _ ↦ ?_
    split_ifs with hjm
    · refine sum_congr (Finset.ext fun l ↦ ?_) fun _ _ ↦ rfl
      simp only [mem_filter, mem_weightedFinsuppAntidiag]
      have := hkey l
      constructor
      · rintro ⟨⟨hsupp, hw⟩, rfl⟩
        exact ⟨⟨hsupp, rfl⟩, by omega⟩
      · rintro ⟨⟨hsupp, rfl⟩, hsum⟩
        exact ⟨⟨hsupp, by omega⟩, rfl⟩
    · refine sum_eq_zero fun l hl ↦ absurd ?_ hjm
      obtain ⟨hlw, hG⟩ := mem_filter.1 hl
      subst hG
      have := hkey l
      have := (mem_weightedFinsuppAntidiag.1 hlw).2
      omega
  · have h1 := hkey l
    have h2 : ∑ k ∈ s, l k ≤ ∑ k ∈ s, (Nat.succPNat k : ℕ) * l k :=
      sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_left _ (Nat.succPNat k).pos
    have h3 := (mem_weightedFinsuppAntidiag.1 hl).2
    set G := ∑ k ∈ s, (Nat.succPNat k : ℕ) * l k
    have h4 : G * (n - 2) = G * (n - 3) + G := by
      rw [show n - 2 = n - 3 + 1 by omega, mul_add_one]
    have h5 : G * (n - 3) ≤ d * (n - 3) := by omega
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right h5 (by omega)))

/-- **The weighted diagonal of the squarefree Euler product.** For `n ≥ 4` and `j ≤ d (n - 3)`,
the coefficient of `t ^ j` in the product of the first `j` double-loop factors is `(-1) ^ j` times
the sum over `m ≤ d` of the coefficients of `q ^ (m (n - 2) - j) U ^ m` in
`∏_{r ≥ 1} (1 - q U ^ r) ^ (-e_r(n, N))`, the summands with `m (n - 2) < j` being zero. These
coefficients also vanish when `m (n - 3) > j`, by
`TauCeti.natDegree_weightedSquarefreeCountPolynomial_le`, so the sum does not depend on `d`. -/
theorem coeff_prod_doubleLoopFactor (n N : ℕ) (hn : 4 ≤ n) {j d : ℕ} (hd : j ≤ d * (n - 3)) :
    coeff j (∏ r ∈ range j, doubleLoopFactor n N (r + 1) hn r.succ_pos) =
      (-1) ^ j * ∑ m ∈ range (d + 1), if j ≤ m * (n - 2) then
        ((weightedSquarefreeCountPolynomial n N m).coeff (m * (n - 2) - j) : ℚ) else 0 := by
  rw [coeff_prod_doubleLoopFactor_eq_sum n N hn (s := range (j + d))
    (range_subset_range.2 (by omega)), sum_weightedFinsuppAntidiag_doubleLoopDegree n hn hd]
  refine congrArg _ (sum_congr rfl fun m hm ↦ ?_)
  split_ifs
  · rw [coeff_weightedSquarefreeCountPolynomial n N (s := range (j + d))
      (range_subset_range.2 (by simp at hm; omega)), Int.cast_sum]
  · rfl

end TauCeti
