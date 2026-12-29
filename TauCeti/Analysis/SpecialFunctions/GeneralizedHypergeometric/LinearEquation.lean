/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.LinearEquation
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerOperator
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Equation

/-!
# The generalized hypergeometric equation in powers of `d/dz`

With `ϑ = z d/dz`, the generalized hypergeometric equation (DLMF 16.8.3) with `p ≤ q + 1` is

```text
ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0.
```

This file expands the products in powers of `D = d/dz`. Let `Aⱼ` and `Bⱼ` be the coefficients of
`zʲ Dʲ` in `(ϑ + a₁) ⋯ (ϑ + a_p)` and in `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)`, that is
`Complex.thetaCoeff` of the two lists of shifts. Then the equation is (DLMF 16.8.4 and 16.8.5)

```text
z^q D^{q+1} w       + ∑_{j=1}^{q} z^{j−1} (−Aⱼ z + Bⱼ) Dʲ w − a₁ ⋯ a_p w = 0      (p ≤ q),
z^q (1 − z) D^{q+1} w + ∑_{j=1}^{q} z^{j−1} (−Aⱼ z + Bⱼ) Dʲ w − a₁ ⋯ a_p w = 0    (p = q + 1).
```

Dividing by the leading coefficient gives a monic linear equation of order `q + 1`, on every open
set that avoids `0`, and also `1` when `p = q + 1`. As a `TauCeti.LinearEquation` it is
`Complex.generalizedHypergeometricLinearEquation`, to which Abel's identity and the spanning
criterion for solutions of linear equations apply.

## Main definitions

* `Complex.generalizedHypergeometricLinearEquation`: the monic form of the equation.

## Main results

* `AnalyticAt.thetaShift_foldr_sub_eq_mul`: for any function analytic at `z`, the left side of
  16.8.3 is `z` times the left side of 16.8.4, respectively 16.8.5.
* `Complex.regularizedGeneralizedHypergeometric_equation_16_8_4`,
  `Complex.generalizedHypergeometric_equation_16_8_4`: `𝐅(𝐚; 𝐛; ·)` and `F(𝐚; 𝐛; ·)` satisfy
  16.8.4 and 16.8.5 on their domain, including at `0`.
* `Complex.thetaCoeff_cons_zero_map_sub_one_card`: `B_q = b₁ + ⋯ + b_q + q(q − 1)/2`.
* `Complex.isSolution_generalizedHypergeometricLinearEquation_iff`: the solutions of the monic
  equation are the holomorphic functions that satisfy 16.8.3.

## References

* NIST Digital Library of Mathematical Functions, §16.8(ii), equations 16.8.3–16.8.5,
  <https://dlmf.nist.gov/16.8.ii>.
* R. Beals and R. Wong, *Special Functions and Orthogonal Polynomials*, Cambridge University Press,
  2016, §8.1, pp. 265–267.
-/

public section

noncomputable section

open Filter Finset TopologicalSpace
open scoped Topology

namespace Complex

/-! ### The coefficients -/

/-- The coefficient of `z^q (d/dz)^q` in `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)` is
`b₁ + ⋯ + b_q + q(q − 1)/2`; this is the number `β_q` of DLMF 16.8.4. -/
theorem thetaCoeff_cons_zero_map_sub_one_card (b : Multiset ℂ) :
    thetaCoeff (0 ::ₘ b.map (· - 1)) b.card = b.sum + b.card * (b.card - 1) / 2 := by
  rw [thetaCoeff_of_card_eq_succ (by simp), Multiset.sum_cons, Multiset.sum_map_sub]
  simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  ring

/-- For `p ≤ q + 1`, the coefficient of `z^{q+1} (d/dz)^{q+1}` in `(ϑ + a₁) ⋯ (ϑ + a_p)` is `1` if
`p = q + 1` and `0` otherwise. -/
theorem thetaCoeff_add_one_of_card_le {a : Multiset ℂ} {q : ℕ} (h : a.card ≤ q + 1) :
    thetaCoeff a (q + 1) = if a.card = q + 1 then 1 else 0 := by
  split_ifs with h'
  · rw [← h', thetaCoeff_card]
  · exact thetaCoeff_of_card_lt (lt_of_le_of_ne h h')

/-! ### The expanded equation -/

/-- The left side of DLMF 16.8.3 in powers of `d/dz`, for a function analytic at the point. -/
theorem _root_.AnalyticAt.thetaShift_foldr_sub_eq_sum {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    {a b : List ℂ} (h : a.length ≤ b.length + 1) :
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) f) z -
        z * a.foldr (fun c g => thetaShift c g) f z =
      ∑ j ∈ range (b.length + 2), z ^ j *
        (thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j - thetaCoeff a j * z) *
          iteratedDeriv j f z := by
  have hb := hf.foldr_thetaShift_eq_sum (0 :: b.map (· - 1))
  rw [List.foldr_cons, List.foldr_map, List.length_cons, List.length_map, ← Multiset.cons_coe,
    ← Multiset.map_coe] at hb
  rw [hb, hf.foldr_thetaShift_eq_sum a, sum_subset (range_subset_range.2 (by omega : a.length + 1 ≤
    b.length + 2)) fun j _ hj => by rw [thetaCoeff_of_card_lt (by simpa using hj)]; simp, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **The generalized hypergeometric operator in powers of `D = d/dz`**: for `p ≤ q + 1` and `f`
analytic at `z`, the left side of DLMF 16.8.3 is `z` times the left side of DLMF 16.8.4 (`p ≤ q`)
or 16.8.5 (`p = q + 1`). -/
theorem _root_.AnalyticAt.thetaShift_foldr_sub_eq_mul {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    {a b : List ℂ} (h : a.length ≤ b.length + 1) :
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) f) z -
        z * a.foldr (fun c g => thetaShift c g) f z =
      z * ((if a.length = b.length + 1 then z ^ b.length * (1 - z) else z ^ b.length) *
          iteratedDeriv (b.length + 1) f z +
        ∑ j ∈ Icc 1 b.length, z ^ (j - 1) * (-thetaCoeff a j * z +
          thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j) * iteratedDeriv j f z -
        a.prod * f z) := by
  have hB : thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) (b.length + 1) = 1 := by
    simpa only [Multiset.card_cons, Multiset.card_map, Multiset.coe_card] using
      thetaCoeff_card (0 ::ₘ (b : Multiset ℂ).map (· - 1))
  have hIcc (g : ℕ → ℂ) : ∑ j ∈ Icc 1 b.length, g j = ∑ i ∈ range b.length, g (i + 1) := by
    rw [range_eq_Ico, sum_Ico_add' g 0 b.length 1]
    rfl
  -- The terms of orders `1, …, q` have a factor `z`.
  have hsum : ∑ i ∈ range b.length, z ^ (i + 1) *
      (thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) (i + 1) - thetaCoeff a (i + 1) * z) *
        iteratedDeriv (i + 1) f z =
      z * ∑ i ∈ range b.length, z ^ (i + 1 - 1) * (-thetaCoeff a (i + 1) * z +
        thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) (i + 1)) * iteratedDeriv (i + 1) f z := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel]
    ring
  rw [hf.thetaShift_foldr_sub_eq_sum h, sum_range_succ, sum_range_succ', hB, hIcc, hsum,
    thetaCoeff_add_one_of_card_le (by simpa using h), thetaCoeff_zero_right, thetaCoeff_zero_right,
    Multiset.prod_cons, zero_mul, Multiset.coe_card, Multiset.prod_coe, iteratedDeriv_zero]
  split_ifs <;> ring

/-- If `f` is analytic at `z` and satisfies DLMF 16.8.3 near `z`, then it satisfies DLMF 16.8.4
(`p ≤ q`) or 16.8.5 (`p = q + 1`) at `z`, also for `z = 0`. -/
theorem _root_.AnalyticAt.hypergeometric_equation_16_8_4_of_eventually {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {a b : List ℂ} (h : a.length ≤ b.length + 1)
    (he : ∀ᶠ w in 𝓝 z, thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) f) w -
      w * a.foldr (fun c g => thetaShift c g) f w = 0) :
    (if a.length = b.length + 1 then z ^ b.length * (1 - z) else z ^ b.length) *
          iteratedDeriv (b.length + 1) f z +
        ∑ j ∈ Icc 1 b.length, z ^ (j - 1) * (-thetaCoeff a j * z +
          thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j) * iteratedDeriv j f z -
        a.prod * f z = 0 := by
  have hD (j : ℕ) : ContinuousAt (iteratedDeriv j f) z := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.iterated_deriv j).continuousAt
  have hL : ContinuousAt
      (fun w : ℂ => if a.length = b.length + 1 then w ^ b.length * (1 - w) else w ^ b.length)
      z := by
    split_ifs <;> fun_prop
  -- The left side is continuous at `z` and vanishes at the nearby points other than `z` and `0`.
  refine ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (g := fun _ => (0 : ℂ))
    (((hL.mul (hD (b.length + 1))).add (tendsto_finsetSum (Icc 1 b.length) fun j _ =>
      ContinuousAt.mul (f := fun w => w ^ (j - 1) * (-thetaCoeff a j * w +
        thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j)) (by fun_prop) (hD j))).sub
      ((continuousAt_const (y := a.prod)).mul hf.continuousAt)) continuousAt_const).1 ?_).eq_of_nhds
  have hne : ∀ᶠ w in 𝓝[≠] z, w ≠ 0 := by
    rcases ne_or_eq z 0 with hz | rfl
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)
    · exact self_mem_nhdsWithin
  filter_upwards [hne, nhdsWithin_le_nhds he, nhdsWithin_le_nhds hf.eventually_analyticAt]
    with w hw0 hw hfw
  rw [hfw.thetaShift_foldr_sub_eq_mul h] at hw
  exact (mul_eq_zero.1 hw).resolve_left hw0

/-- **The generalized hypergeometric equation in powers of `d/dz`** (DLMF 16.8.4 for `p ≤ q` and
16.8.5 for `p = q + 1`): for all parameters with `p ≤ q + 1`, the function `w = 𝐅(𝐚; 𝐛; ·)`
satisfies, on its domain,
`z^q w⁽q⁺¹⁾ + ∑_{j=1}^{q} z^{j−1} (αⱼ z + βⱼ) w⁽ʲ⁾ + α₀ w = 0`, with the leading coefficient
`z^q (1 − z)` in place of `z^q` when `p = q + 1`. Here `αⱼ` and `βⱼ` are the coefficients of
`zʲ (d/dz)ʲ` in `−(ϑ + a₁) ⋯ (ϑ + a_p)` and in `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)`; in particular
`α₀ = −a₁ ⋯ a_p`. -/
theorem regularizedGeneralizedHypergeometric_equation_16_8_4 {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : z ∈ hgDomain a b) :
    (if a.card = b.card + 1 then z ^ b.card * (1 - z) else z ^ b.card) *
          iteratedDeriv (b.card + 1) (regularizedGeneralizedHypergeometric a b) z +
        ∑ j ∈ Icc 1 b.card, z ^ (j - 1) *
          (-thetaCoeff a j * z + thetaCoeff (0 ::ₘ b.map (· - 1)) j) *
            iteratedDeriv j (regularizedGeneralizedHypergeometric a b) z -
        a.prod * regularizedGeneralizedHypergeometric a b z = 0 := by
  obtain ⟨a, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = a := ⟨a.toList, a.coe_toList⟩
  obtain ⟨b, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = b := ⟨b.toList, b.coe_toList⟩
  simp only [Multiset.coe_card, Multiset.prod_coe] at h ⊢
  have hA := analyticOnNhd_regularizedGeneralizedHypergeometric (a := a) (b := b)
    (by simpa using h) z hz
  exact hA.hypergeometric_equation_16_8_4_of_eventually h
    (eventually_of_mem ((isOpen_hgDomain _ _).mem_nhds hz) fun _ hw =>
      regularizedGeneralizedHypergeometric_equation a b h hw)

/-- **The generalized hypergeometric equation in powers of `d/dz`** (DLMF 16.8.4 for `p ≤ q` and
16.8.5 for `p = q + 1`) for `F(𝐚; 𝐛; ·)`; see
`Complex.regularizedGeneralizedHypergeometric_equation_16_8_4` for the coefficients. When some `bⱼ`
lies in `{0, −1, −2, …}` this is trivial, since the function is then `0` by convention. -/
theorem generalizedHypergeometric_equation_16_8_4 {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : z ∈ hgDomain a b) :
    (if a.card = b.card + 1 then z ^ b.card * (1 - z) else z ^ b.card) *
          iteratedDeriv (b.card + 1) (generalizedHypergeometric a b) z +
        ∑ j ∈ Icc 1 b.card, z ^ (j - 1) *
          (-thetaCoeff a j * z + thetaCoeff (0 ::ₘ b.map (· - 1)) j) *
            iteratedDeriv j (generalizedHypergeometric a b) z -
        a.prod * generalizedHypergeometric a b z = 0 := by
  obtain ⟨a, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = a := ⟨a.toList, a.coe_toList⟩
  obtain ⟨b, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = b := ⟨b.toList, b.coe_toList⟩
  simp only [Multiset.coe_card, Multiset.prod_coe] at h ⊢
  have hA := analyticOnNhd_generalizedHypergeometric (a := a) (b := b)
    (by simpa using h) z hz
  exact hA.hypergeometric_equation_16_8_4_of_eventually h
    (eventually_of_mem ((isOpen_hgDomain _ _).mem_nhds hz) fun _ hw =>
      generalizedHypergeometric_equation a b h hw)

/-! ### The monic equation -/

/-- The leading coefficient `z^{q+1} (1 − A_{q+1} z)` of the expanded equation does not vanish off
`0`, and off `1` when `p = q + 1`. -/
private theorem pow_mul_one_sub_thetaCoeff_mul_ne_zero {a : Multiset ℂ} {q : ℕ} {z : ℂ}
    (h : a.card ≤ q + 1) (hz : z ≠ 0 ∧ (a.card = q + 1 → z ≠ 1)) :
    z ^ (q + 1) * (1 - thetaCoeff a (q + 1) * z) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ hz.1) ?_
  rw [thetaCoeff_add_one_of_card_le h]
  split_ifs with h'
  · rw [one_mul]
    exact sub_ne_zero.2 (hz.2 h').symm
  · simp

/-- **The monic generalized hypergeometric equation** of order `q + 1`, for `p ≤ q + 1`, on an open
set that avoids `0`, and also `1` when `p = q + 1`: the equation DLMF 16.8.4, respectively 16.8.5,
divided by its leading coefficient. The coefficient of `w⁽ʲ⁾` is
`Complex.extend_coeff_generalizedHypergeometricLinearEquation`. -/
def generalizedHypergeometricLinearEquation (a b : Multiset ℂ) {U : Opens ℂ}
    (h : a.card ≤ b.card + 1) (hU : ∀ z ∈ U, z ≠ 0 ∧ (a.card = b.card + 1 → z ≠ 1)) :
    TauCeti.LinearEquation U (b.card + 1) where
  order_pos := b.card.succ_pos
  coeff j := TauCeti.HolomorphicFunctions.of U
    (fun z => z ^ (j : ℕ) * (thetaCoeff (0 ::ₘ b.map (· - 1)) j - thetaCoeff a j * z) /
      (z ^ (b.card + 1) * (1 - thetaCoeff a (b.card + 1) * z)))
    (DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz =>
      pow_mul_one_sub_thetaCoeff_mul_ne_zero h (hU z hz))

/-- The coefficient of `w⁽ʲ⁾`, `j ≤ q`, in the monic generalized hypergeometric equation is
`zʲ (Bⱼ − Aⱼ z)/(z^{q+1} (1 − A_{q+1} z))`, with `Aⱼ` and `Bⱼ` the coefficients of `zʲ (d/dz)ʲ` in
`(ϑ + a₁) ⋯ (ϑ + a_p)` and `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)`. -/
theorem extend_coeff_generalizedHypergeometricLinearEquation {a b : Multiset ℂ} {U : Opens ℂ}
    (h : a.card ≤ b.card + 1) (hU : ∀ z ∈ U, z ≠ 0 ∧ (a.card = b.card + 1 → z ≠ 1))
    (j : Fin (b.card + 1)) {z : ℂ} (hz : z ∈ U) :
    TauCeti.HolomorphicFunctions.extend
        ((generalizedHypergeometricLinearEquation a b h hU).coeff j) z =
      z ^ (j : ℕ) * (thetaCoeff (0 ::ₘ b.map (· - 1)) j - thetaCoeff a j * z) /
        (z ^ (b.card + 1) * (1 - thetaCoeff a (b.card + 1) * z)) :=
  TauCeti.HolomorphicFunctions.extend_of _ hz

/-- A function is a solution of the monic generalized hypergeometric equation on `U` if and only if
it is holomorphic on `U` and satisfies DLMF 16.8.3 at every point of `U`. -/
theorem isSolution_generalizedHypergeometricLinearEquation_iff {a b : List ℂ} {U : Opens ℂ}
    (h : (a : Multiset ℂ).card ≤ (b : Multiset ℂ).card + 1)
    (hU : ∀ z ∈ U, z ≠ 0 ∧ ((a : Multiset ℂ).card = (b : Multiset ℂ).card + 1 → z ≠ 1))
    {w : ℂ → ℂ} :
    (generalizedHypergeometricLinearEquation (a : Multiset ℂ) b h hU).IsSolution w ↔
      AnalyticOnNhd ℂ w U ∧ ∀ z ∈ U,
        thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) w) z -
          z * a.foldr (fun c g => thetaShift c g) w z = 0 := by
  rw [TauCeti.LinearEquation.isSolution_iff]
  refine and_congr_right fun hw => forall₂_congr fun z hz => ?_
  have hL := pow_mul_one_sub_thetaCoeff_mul_ne_zero h (hU z hz)
  have hB : thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) (b.length + 1) = 1 := by
    simpa only [Multiset.card_cons, Multiset.card_map, Multiset.coe_card] using
      thetaCoeff_card (0 ::ₘ (b : Multiset ℂ).map (· - 1))
  rw [(hw z hz).thetaShift_foldr_sub_eq_sum (by simpa using h), sum_range_succ, hB,
    ← mul_right_inj' hL, mul_zero, mul_add, mul_sum, add_comm]
  simp only [extend_coeff_generalizedHypergeometricLinearEquation h hU _ hz]
  rw [← Fin.sum_univ_eq_sum_range (fun j => z ^ j *
    (thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j - thetaCoeff a j * z) *
      iteratedDeriv j w z)]
  refine Eq.congr (congrArg₂ _ (sum_congr rfl fun j _ => ?_) rfl) rfl
  rw [← mul_assoc, mul_div_cancel₀ _ hL]

end Complex
