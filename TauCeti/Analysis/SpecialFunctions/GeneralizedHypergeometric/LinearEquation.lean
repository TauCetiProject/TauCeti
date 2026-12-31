/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.ThetaShift.Product
public import TauCeti.Analysis.ODE.Complex.LinearEquation
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Equation
import TauCeti.Topology.Separation.Hausdorff

/-!
# The generalized hypergeometric equation in powers of `d/dz`

With `ϑ = z d/dz`, the generalized hypergeometric equation (DLMF 16.8.3) with `p ≤ q + 1` is

```text
ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0.
```

This file expands the products in powers of `D = d/dz`. Let `Aⱼ` and `Bⱼ` be the coefficients of
`zʲ Dʲ` in `(ϑ + a₁) ⋯ (ϑ + a_p)` and in `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)`, that is
`Multiset.thetaCoeff` of the two lists of shifts. Then the equation is (DLMF 16.8.4 and 16.8.5)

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
* `Multiset.thetaCoeff_cons_zero_map_sub_one_card`: `B_q = b₁ + ⋯ + b_q + q(q − 1)/2`.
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
open Multiset (thetaCoeff thetaCoeff_card thetaCoeff_of_card_le thetaCoeff_of_card_lt
  thetaCoeff_zero_right)
open scoped Topology

namespace Complex

/-! ### The coefficients -/

/-- The coefficient of `z^q (d/dz)^q` in `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)` is
`b₁ + ⋯ + b_q + q(q − 1)/2`; this is the number `β_q` of DLMF 16.8.4. -/
theorem _root_.Multiset.thetaCoeff_cons_zero_map_sub_one_card {K : Type*} [Field K]
    [NeZero (2 : K)] (b : Multiset K) :
    thetaCoeff (0 ::ₘ b.map (· - 1)) b.card = b.sum + b.card * (b.card - 1) / 2 := by
  rw [Multiset.thetaCoeff_of_card_eq_succ (by simp), Multiset.sum_cons, Multiset.sum_map_sub,
    Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_choose_two]
  simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  ring

/-- The product `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)` has order `q + 1` and leading coefficient `1`. -/
private theorem thetaCoeff_cons_zero_map_sub_one_card_add_one (b : Multiset ℂ) :
    thetaCoeff (0 ::ₘ b.map (· - 1)) (b.card + 1) = 1 := by
  simpa using thetaCoeff_card (0 ::ₘ b.map (· - 1))

/-! ### The expanded equation -/

/-- The left side of DLMF 16.8.3 in powers of `d/dz`, for a function analytic at the point. -/
theorem _root_.AnalyticAt.thetaShift_foldr_sub_eq_sum {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    {a b : List ℂ} (h : a.length ≤ b.length + 1) :
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) f) z -
        z * a.foldr (fun c g => thetaShift c g) f z =
      ∑ j ∈ range (b.length + 2), z ^ j *
        (thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j - thetaCoeff (a : Multiset ℂ) j * z) *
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
        ∑ j ∈ Icc 1 b.length, z ^ (j - 1) * (-thetaCoeff (a : Multiset ℂ) j * z +
          thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j) * iteratedDeriv j f z -
        a.prod * f z) := by
  have hB := thetaCoeff_cons_zero_map_sub_one_card_add_one (b : Multiset ℂ)
  rw [Multiset.coe_card] at hB
  have hA : thetaCoeff (a : Multiset ℂ) (b.length + 1) = if a.length = b.length + 1 then 1 else 0 :=
    (thetaCoeff_of_card_le (by simpa using h)).trans (if_congr (by simp) rfl rfl)
  -- The terms of orders `1, …, q` have a factor `z`.
  have hsum : ∑ i ∈ range b.length, z ^ (i + 1) *
      (thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) (i + 1) -
        thetaCoeff (a : Multiset ℂ) (i + 1) * z) * iteratedDeriv (i + 1) f z =
      z * ∑ i ∈ range b.length, z ^ (i + 1 - 1) * (-thetaCoeff (a : Multiset ℂ) (i + 1) * z +
        thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) (i + 1)) * iteratedDeriv (i + 1) f z := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel]
    ring
  -- Split off the terms of orders `q + 1` and `0`.
  rw [hf.thetaShift_foldr_sub_eq_sum h, sum_range_succ, sum_range_succ', hsum,
    sum_Icc_one_eq_sum_range, hB, hA]
  simp only [thetaCoeff_zero_right, Multiset.prod_cons, zero_mul, Multiset.prod_coe,
    iteratedDeriv_zero]
  split_ifs <;> ring

/-- If `f` is analytic at `z` and satisfies DLMF 16.8.3 at the points near `z`
other than `z`, then it satisfies DLMF 16.8.4
(`p ≤ q`) or 16.8.5 (`p = q + 1`) at `z`, also for `z = 0`. -/
theorem _root_.AnalyticAt.hypergeometric_equation_16_8_4_of_eventually {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {a b : List ℂ} (h : a.length ≤ b.length + 1)
    (he : ∀ᶠ w in 𝓝[≠] z, thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) f) w -
      w * a.foldr (fun c g => thetaShift c g) f w = 0) :
    (if a.length = b.length + 1 then z ^ b.length * (1 - z) else z ^ b.length) *
          iteratedDeriv (b.length + 1) f z +
        ∑ j ∈ Icc 1 b.length, z ^ (j - 1) * (-thetaCoeff (a : Multiset ℂ) j * z +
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
  have hcont := ((hL.mul (hD (b.length + 1))).add (tendsto_finsetSum (Icc 1 b.length) fun j _ =>
    ContinuousAt.mul (f := fun w => w ^ (j - 1) * (-thetaCoeff (a : Multiset ℂ) j * w +
      thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j)) (by fun_prop) (hD j))).sub
    ((continuousAt_const (y := a.prod)).mul hf.continuousAt)
  refine hcont.eq_of_eventuallyEq_nhdsNE (g := fun _ => (0 : ℂ)) continuousAt_const ?_
  filter_upwards [(eventually_cofinite_ne (0 : ℂ)).filter_mono (nhdsNE_le_cofinite z), he,
    nhdsWithin_le_nhds hf.eventually_analyticAt] with w hw0 hw hfw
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
    (eventually_of_mem (mem_nhdsWithin_of_mem_nhds ((isOpen_hgDomain _ _).mem_nhds hz)) fun _ hw =>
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
  have hF := regularizedGeneralizedHypergeometric_equation_16_8_4 h hz
  rw [funext (generalizedHypergeometric_def a b)]
  simp only [iteratedDeriv_const_mul_field]
  -- Every term carries the constant factor `Γ(b₁) ⋯ Γ(b_q)`.
  have hsum : ∑ j ∈ Icc 1 b.card, z ^ (j - 1) *
      (-thetaCoeff a j * z + thetaCoeff (0 ::ₘ b.map (· - 1)) j) *
        ((b.map Gamma).prod * iteratedDeriv j (regularizedGeneralizedHypergeometric a b) z) =
      (b.map Gamma).prod * ∑ j ∈ Icc 1 b.card, z ^ (j - 1) *
        (-thetaCoeff a j * z + thetaCoeff (0 ::ₘ b.map (· - 1)) j) *
          iteratedDeriv j (regularizedGeneralizedHypergeometric a b) z := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [hsum]
  linear_combination (b.map Gamma).prod * hF

/-! ### The monic equation -/

/-- The leading coefficient `z^{q+1} (B_{q+1} − A_{q+1} z)`, `B_{q+1} = 1`, of the expanded equation
does not vanish off `0`, and off `1` when `p = q + 1`. -/
private theorem pow_mul_thetaCoeff_sub_thetaCoeff_mul_ne_zero {a b : Multiset ℂ} {z : ℂ}
    (h : a.card ≤ b.card + 1) (hz : z ≠ 0 ∧ (a.card = b.card + 1 → z ≠ 1)) :
    z ^ (b.card + 1) * (thetaCoeff (0 ::ₘ b.map (· - 1)) (b.card + 1) -
      thetaCoeff a (b.card + 1) * z) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ hz.1) ?_
  rw [thetaCoeff_cons_zero_map_sub_one_card_add_one, thetaCoeff_of_card_le h]
  split_ifs with h'
  · rw [one_mul]
    exact sub_ne_zero.2 (hz.2 h').symm
  · simp

/-- **The monic generalized hypergeometric equation** of order `q + 1`, for `p ≤ q + 1`, on an open
set that avoids `0`, and also `1` when `p = q + 1`: the equation DLMF 16.8.4, respectively 16.8.5,
divided by its leading coefficient. The coefficient of `w⁽ʲ⁾` is
`Complex.coeff_generalizedHypergeometricLinearEquation_apply`. -/
def generalizedHypergeometricLinearEquation (a b : Multiset ℂ) {U : Opens ℂ}
    (h : a.card ≤ b.card + 1) (hU : ∀ z ∈ U, z ≠ 0 ∧ (a.card = b.card + 1 → z ≠ 1)) :
    TauCeti.LinearEquation U (b.card + 1) :=
  .ofLeadingNeZero b.card.succ_pos
    (fun j z => z ^ (j : ℕ) * (thetaCoeff (0 ::ₘ b.map (· - 1)) j - thetaCoeff a j * z))
    (fun _ => by fun_prop) fun z hz => pow_mul_thetaCoeff_sub_thetaCoeff_mul_ne_zero h (hU z hz)

/-- The coefficient of `w⁽ʲ⁾`, `j ≤ q`, in the monic generalized hypergeometric equation is
`zʲ (Bⱼ − Aⱼ z)/(z^{q+1} (1 − A_{q+1} z))`, with `Aⱼ` and `Bⱼ` the coefficients of `zʲ (d/dz)ʲ` in
`(ϑ + a₁) ⋯ (ϑ + a_p)` and `ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1)`. -/
@[simp]
theorem coeff_generalizedHypergeometricLinearEquation_apply {a b : Multiset ℂ} {U : Opens ℂ}
    (h : a.card ≤ b.card + 1) (hU : ∀ z ∈ U, z ≠ 0 ∧ (a.card = b.card + 1 → z ≠ 1))
    (j : Fin (b.card + 1)) (z : U) :
    ((generalizedHypergeometricLinearEquation a b h hU).coeff j).val z =
      (z : ℂ) ^ (j : ℕ) * (thetaCoeff (0 ::ₘ b.map (· - 1)) j - thetaCoeff a j * z) /
        ((z : ℂ) ^ (b.card + 1) * (1 - thetaCoeff a (b.card + 1) * z)) := by
  rw [generalizedHypergeometricLinearEquation, TauCeti.LinearEquation.ofLeadingNeZero_coeff_apply,
    Fin.val_last, thetaCoeff_cons_zero_map_sub_one_card_add_one, Fin.val_castSucc]

/-- The coefficients of the monic generalized hypergeometric equation, as functions on `ℂ`, at the
points of `U`; see `Complex.coeff_generalizedHypergeometricLinearEquation_apply`. -/
@[simp]
theorem extend_coeff_generalizedHypergeometricLinearEquation {a b : Multiset ℂ} {U : Opens ℂ}
    (h : a.card ≤ b.card + 1) (hU : ∀ z ∈ U, z ≠ 0 ∧ (a.card = b.card + 1 → z ≠ 1))
    (j : Fin (b.card + 1)) {z : ℂ} (hz : z ∈ U) :
    TauCeti.HolomorphicFunctions.extend
        ((generalizedHypergeometricLinearEquation a b h hU).coeff j) z =
      z ^ (j : ℕ) * (thetaCoeff (0 ::ₘ b.map (· - 1)) j - thetaCoeff a j * z) /
        (z ^ (b.card + 1) * (1 - thetaCoeff a (b.card + 1) * z)) := by
  rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hz⟩,
    coeff_generalizedHypergeometricLinearEquation_apply]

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
  rw [generalizedHypergeometricLinearEquation,
    TauCeti.LinearEquation.isSolution_ofLeadingNeZero_iff]
  refine and_congr_right fun hw => forall₂_congr fun z hz => ?_
  rw [(hw z hz).thetaShift_foldr_sub_eq_sum (by simpa using h),
    Fin.sum_univ_eq_sum_range (fun j => z ^ j *
      (thetaCoeff (0 ::ₘ (b : Multiset ℂ).map (· - 1)) j - thetaCoeff (a : Multiset ℂ) j * z) *
        iteratedDeriv j w z), Multiset.coe_card]

end Complex
