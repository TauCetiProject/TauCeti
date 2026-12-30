/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Data.Nat.Cast.Field

/-!
# Cubic transformations of the Gauss function near the origin

A cubic transformation relates a Gauss function `F(a, b; c; z)` to a Gauss function of an
argument of degree three in `z`. This file proves two of them as identities of germs at `z = 0`,
for Mathlib's series `₂F₁`:

* `F(3a, 3a + 1/2; 4a + 2/3; z) = (1 − 9z/8)^{−2a} F(a, a + 1/2; 2a + 5/6; ζ)` with
  `ζ = 27z²(z − 1)/(9z − 8)²` (DLMF 15.8.31);
* Ramanujan's transformation
  `F(1/3, 2/3; 1; 1 − ((1 − z)/(1 + 2z))³) = (1 + 2z) F(1/3, 2/3; 1; z³)` (DLMF 15.8.33).

For DLMF 15.8.31 both sides are analytic at `0`, take the value `1` there, and solve the same
hypergeometric equation near `0`: the change of variable `z ↦ ζ`, for which
`1 − ζ = (4 − 3z)³/(8 − 9z)²`, carries the equation of `F(·; ζ)` into a multiple of the equation
in `z`, and the factor `(1 − 9z/8)^{−2a}` shifts the exponents as required
(`mul_comp_eventuallyEq_ordinaryHypergeometric`).

For DLMF 15.8.33 the argument `w(z) = 1 − ((1 − z)/(1 + 2z))³` of the left side has the inverse
branch `R(v) = (1 − s)/(1 + 2s)`, `s = (1 − v)^{1/3}`, near `0`, because `z ↦ (1 − z)/(1 + 2z)` is
an involution. The function `v ↦ (1 + 2R(v)) F(1/3, 2/3; 1; R(v)³)` solves the hypergeometric
equation of `F(1/3, 2/3; 1; v)` near `0` and takes the value `1` at `0`, so it agrees with that
function near `0`; composing with `w` gives the identity. The derivatives of `R` are found from
those of the rational map `w` (`deriv_deriv_comp_of_comp_eventuallyEq_id`).

By the identity theorem, each identity then holds on every connected open set containing `0` on
which both sides have holomorphic continuations.

## Main results

* `TauCeti.ordinaryHypergeometric_cubic_15_8_31_eventuallyEq`: DLMF 15.8.31 near `0`.
* `TauCeti.ordinaryHypergeometric_ramanujan_eventuallyEq`: DLMF 15.8.33 near `0`.

## References

* NIST Digital Library of Mathematical Functions, §15.8(v), <https://dlmf.nist.gov/15.8.v>.
* J. M. Borwein and P. B. Borwein, *A cubic counterpart of Jacobi's identity and the AGM*,
  Trans. Amer. Math. Soc. 323 (1991), 691–701.
* B. C. Berndt, S. Bhargava and F. G. Garvan, *Ramanujan's theories of elliptic functions to
  alternative bases*, Trans. Amer. Math. Soc. 347 (1995), 4163–4244.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, the formal proofs of DLMF
  15.8.31 and 15.8.33 on which these proofs are modelled.
-/

public section

open Filter Complex
open scoped Real Topology

namespace TauCeti

/-- The cubic map `ζ(z) = 27z²(z − 1)/(9z − 8)²` has derivative `27z(3z − 4)²/(9z − 8)³` at
`z ≠ 8/9`. -/
private theorem hasDerivAt_cubicMap {z : ℂ} (hz : 9 * z - 8 ≠ 0) :
    HasDerivAt (fun y : ℂ => 27 * y ^ 2 * (y - 1) / (9 * y - 8) ^ 2)
      (27 * z * (3 * z - 4) ^ 2 / (9 * z - 8) ^ 3) z := by
  have h := ((((hasDerivAt_id' z).pow 2).const_mul 27).mul ((hasDerivAt_id' z).sub_const 1)).div
    ((((hasDerivAt_id' z).const_mul 9).sub_const 8).pow 2) (pow_ne_zero 2 hz)
  convert h using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- The cubic map `ζ(z) = 27z²(z − 1)/(9z − 8)²` has second derivative
`864(3z − 4)/(9z − 8)⁴` at `z ≠ 8/9`. -/
private theorem deriv_deriv_cubicMap {z : ℂ} (hz : 9 * z - 8 ≠ 0) :
    deriv (deriv fun y : ℂ => 27 * y ^ 2 * (y - 1) / (9 * y - 8) ^ 2) z =
      864 * (3 * z - 4) / (9 * z - 8) ^ 4 := by
  have hev : deriv (fun y : ℂ => 27 * y ^ 2 * (y - 1) / (9 * y - 8) ^ 2) =ᶠ[𝓝 z]
      fun y => 27 * y * (3 * y - 4) ^ 2 / (9 * y - 8) ^ 3 := by
    have hc : Continuous fun y : ℂ => 9 * y - 8 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (isOpen_ne.mem_nhds hz)] with y hy
    exact (hasDerivAt_cubicMap hy).deriv
  have h := (((hasDerivAt_id' z).const_mul 27).mul
    ((((hasDerivAt_id' z).const_mul 3).sub_const 4).pow 2)).div
    ((((hasDerivAt_id' z).const_mul 9).sub_const 8).pow 3) (pow_ne_zero 3 hz)
  rw [(h.congr_of_eventuallyEq hev).deriv]
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- Admissibility of the left lower parameter in DLMF 15.8.31 implies admissibility
of the right lower parameter. -/
theorem natCast_ne_neg_two_mul_add_five_sixths {a : ℂ} (ha : ∀ k : ℕ, (k : ℂ) ≠ -(4 * a + 2 / 3)) :
    ∀ k : ℕ, (k : ℂ) ≠ -(2 * a + 5 / 6) := by
  have hab : ∀ k : ℕ, (k : ℂ) ≠ -(2 * (2 * a) + 2 * (1 / 3)) := by
    convert ha using 1
    ring_nf
  convert natCast_ne_neg_add_add_half hab using 1
  ring_nf

/-- **A cubic transformation of the Gauss function** (DLMF 15.8.31), near `0`: if `4a + 2/3` is
not a nonpositive integer, then
`F(3a, 3a + 1/2; 4a + 2/3; z) = (1 − 9z/8)^{−2a} F(a, a + 1/2; 2a + 5/6; 27z²(z − 1)/(9z − 8)²)`
for `z` near `0`. -/
theorem ordinaryHypergeometric_cubic_15_8_31_eventuallyEq {a : ℂ}
    (ha : ∀ k : ℕ, (k : ℂ) ≠ -(4 * a + 2 / 3)) :
    (₂F₁ (3 * a) (3 * a + 1 / 2) (4 * a + 2 / 3) : ℂ → ℂ) =ᶠ[𝓝 0] fun z =>
      (1 - 9 / 8 * z) ^ (-(2 * a)) *
        ₂F₁ a (a + 1 / 2) (2 * a + 5 / 6) (27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2) := by
  refine (mul_comp_eventuallyEq_ordinaryHypergeometric (a := a) (b := a + 1 / 2)
    (c := 2 * a + 5 / 6) (A := 3 * a) (B := 3 * a + 1 / 2)
    (p := fun z => (1 - 9 / 8 * z) ^ (-(2 * a)))
    (φ := fun y => 27 * y ^ 2 * (y - 1) / (9 * y - 8) ^ 2) ha
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
      (by simp)) (by simp) (by fun_prop (disch := norm_num)) (by simp) ?_).symm
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz₁ hz
  rw [mem_ball_zero_iff] at hz₁
  have h9 : 9 * z - 8 ≠ 0 := fun h => by
    norm_num [show z = 8 / 9 by linear_combination h / 9] at hz₁
  have hF := ordinaryHypergeometric_gaussEquation_of_norm_lt_one a (a + 1 / 2) (2 * a + 5 / 6)
    (natCast_ne_neg_two_mul_add_five_sixths ha) hz
  have hs : 1 - 9 / 8 * z ∈ slitPlane := one_sub_mem_slitPlane_of_norm_lt_one <| by
    rw [norm_mul, show ‖(9 / 8 : ℂ)‖ = 9 / 8 by norm_num]
    linarith
  have hp₁ := (hasDerivAt_one_sub_mul_cpow (μ := -(2 * a)) hs).deriv
  have hp₂ := deriv_deriv_one_sub_mul_cpow (μ := -(2 * a)) hs
  -- Write the powers of `1 - 9z/8` through `Q = (1 - 9z/8)^{−2a−2}`.
  have hne : 1 - 9 / 8 * z ≠ 0 := slitPlane_ne_zero hs
  have hq₁ : (1 - 9 / 8 * z) ^ (-(2 * a) - 1) =
      (1 - 9 / 8 * z) ^ (-(2 * a) - 2) * (1 - 9 / 8 * z) := by
    rw [← cpow_add_one_of_ne_zero hne, show -(2 * a) - 2 + 1 = -(2 * a) - 1 by ring]
  have hq₀ : (1 - 9 / 8 * z) ^ (-(2 * a)) =
      (1 - 9 / 8 * z) ^ (-(2 * a) - 1) * (1 - 9 / 8 * z) := by
    rw [← cpow_add_one_of_ne_zero hne, show -(2 * a) - 1 + 1 = -(2 * a) by ring]
  rw [hp₁, hp₂, hq₀, hq₁, deriv_deriv_cubicMap h9, (hasDerivAt_cubicMap h9).deriv]
  -- The equation of `F` at `ζ`, where `1 − ζ = (4 − 3z)³/(8 − 9z)²`, times
  -- `27z(3z − 4)(1 − 9z/8)^{−2a}/(9z − 8)²`; the remainder is an identity of rational functions.
  generalize (1 - 9 / 8 * z) ^ (-(2 * a) - 2) = Q
  generalize deriv (deriv (₂F₁ a (a + 1 / 2) (2 * a + 5 / 6)))
    (27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2) = F₂ at hF ⊢
  generalize deriv (₂F₁ a (a + 1 / 2) (2 * a + 5 / 6))
    (27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2) = F₁ at hF ⊢
  generalize ₂F₁ a (a + 1 / 2) (2 * a + 5 / 6) (27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2) = F₀
    at hF ⊢
  have h9' : z * 9 - 8 ≠ 0 := by rwa [mul_comm]
  linear_combination (norm := skip) 27 * z * (3 * z - 4) / (9 * z - 8) ^ 2 *
    Q * (1 - 9 / 8 * z) ^ 2 * hF
  field_simp
  ring

/-- The map `z ↦ (1 − z)/(1 + 2z)` is an involution: `(1 − s)/(1 + 2s)` is sent back to `s`. -/
private theorem one_sub_div_one_add_two_mul_involutive {s : ℂ} (hs : 1 + 2 * s ≠ 0) :
    (1 - (1 - s) / (1 + 2 * s)) / (1 + 2 * ((1 - s) / (1 + 2 * s))) = s := by
  have hs' : 1 + s * 2 ≠ 0 := by rwa [mul_comm]
  have h₁ : 1 - (1 - s) / (1 + 2 * s) = 3 * s / (1 + 2 * s) := by
    field_simp
    ring
  have h₂ : 1 + 2 * ((1 - s) / (1 + 2 * s)) = 3 / (1 + 2 * s) := by
    field_simp
    ring
  rw [h₁, h₂]
  field_simp

/-- The map `w(z) = 1 − ((1 − z)/(1 + 2z))³` has derivative `9(1 − z)²/(1 + 2z)⁴` at
`z ≠ −1/2`. -/
private theorem hasDerivAt_ramanujanMap {z : ℂ} (hz : 1 + 2 * z ≠ 0) :
    HasDerivAt (fun y : ℂ => 1 - ((1 - y) / (1 + 2 * y)) ^ 3)
      (9 * (1 - z) ^ 2 / (1 + 2 * z) ^ 4) z := by
  have h := ((((hasDerivAt_id' z).const_sub 1).div
    (((hasDerivAt_id' z).const_mul 2).const_add 1) hz).pow 3).const_sub 1
  convert h using 1
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one]
  field_simp
  ring

/-- The map `w(z) = 1 − ((1 − z)/(1 + 2z))³` has second derivative
`−18(1 − z)(5 − 2z)/(1 + 2z)⁵` at `z ≠ −1/2`. -/
private theorem deriv_deriv_ramanujanMap {z : ℂ} (hz : 1 + 2 * z ≠ 0) :
    deriv (deriv fun y : ℂ => 1 - ((1 - y) / (1 + 2 * y)) ^ 3) z =
      -(18 * (1 - z) * (5 - 2 * z)) / (1 + 2 * z) ^ 5 := by
  have hev : deriv (fun y : ℂ => 1 - ((1 - y) / (1 + 2 * y)) ^ 3) =ᶠ[𝓝 z]
      fun y => 9 * (1 - y) ^ 2 / (1 + 2 * y) ^ 4 := by
    have hc : Continuous fun y : ℂ => 1 + 2 * y := by fun_prop
    filter_upwards [hc.continuousAt.eventually (isOpen_ne.mem_nhds hz)] with y hy
    exact (hasDerivAt_ramanujanMap hy).deriv
  have h := ((((hasDerivAt_id' z).const_sub 1).pow 2).const_mul 9).div
    ((((hasDerivAt_id' z).const_mul 2).const_add 1).pow 4) (pow_ne_zero 4 hz)
  rw [(h.congr_of_eventuallyEq hev).deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- The function `y ↦ (1 + 2y) F(a, b; c; y³)` at a point `z` with `‖z³‖ < 1`: it is analytic
there, and its first and second derivatives are given through those of `F` at `z³`. -/
private theorem analyticAt_deriv_one_add_two_mul_ordinaryHypergeometric_cube {a b c z : ℂ}
    (hz : ‖z ^ 3‖ < 1) :
    AnalyticAt ℂ (fun y => (1 + 2 * y) * ₂F₁ a b c (y ^ 3)) z ∧
      deriv (fun y => (1 + 2 * y) * ₂F₁ a b c (y ^ 3)) z =
        2 * ₂F₁ a b c (z ^ 3) + (1 + 2 * z) * (deriv (₂F₁ a b c) (z ^ 3) * (3 * z ^ 2)) ∧
      deriv (deriv fun y => (1 + 2 * y) * ₂F₁ a b c (y ^ 3)) z =
        2 * 2 * (deriv (₂F₁ a b c) (z ^ 3) * (3 * z ^ 2)) +
          (1 + 2 * z) * (deriv (deriv (₂F₁ a b c)) (z ^ 3) * (3 * z ^ 2) ^ 2 +
            deriv (₂F₁ a b c) (z ^ 3) * (6 * z)) := by
  have hp : AnalyticAt ℂ (fun y : ℂ => 1 + 2 * y) z := by fun_prop
  have hφ : AnalyticAt ℂ (fun y : ℂ => y ^ 3) z := by fun_prop
  have hF := analyticOnNhd_ordinaryHypergeometric ℂ a b c _ (mem_ball_zero_iff.mpr hz)
  have hp₁ : deriv (fun y : ℂ => 1 + 2 * y) = fun _ => 2 := funext fun y => by simp
  have hφ₁ : deriv (fun y : ℂ => y ^ 3) = fun y => 3 * y ^ 2 := funext fun y => by simp
  have hφ₂ : deriv (fun y : ℂ => 3 * y ^ 2) z = 6 * z := by
    simp only [deriv_const_mul_field', deriv_pow_field]
    ring
  refine ⟨hp.mul (hF.comp (f := fun y : ℂ => y ^ 3) hφ), ?_, ?_⟩
  · rw [(hp.deriv_mul_comp_eventuallyEq hφ hF).self_of_nhds, hp₁, hφ₁]
  · rw [(hp.hasDerivAt_deriv_mul_comp hφ hF).deriv, hp₁, hφ₁, hφ₂, deriv_const', zero_mul,
      zero_add]

/-- Let `R` be analytic at `x`, with `‖R x‖ < 1/2`, and a local right inverse near `x` of the map
`w(z) = 1 − ((1 − z)/(1 + 2z))³`. Then `v ↦ (1 + 2R(v)) F(1/3, 2/3; 1; R(v)³)` satisfies the
hypergeometric equation of `F(1/3, 2/3; 1; v)` at `x`. -/
private theorem gaussEquation_ramanujan_comp {R : ℂ → ℂ} {x : ℂ} (hR : AnalyticAt ℂ R x)
    (hwR : ∀ᶠ y in 𝓝 x, 1 - ((1 - R y) / (1 + 2 * R y)) ^ 3 = y) (hx : ‖R x‖ < 1 / 2) :
    x * (1 - x) *
        deriv (deriv ((fun z => (1 + 2 * z) * ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 3)) ∘ R)) x +
      (1 - (1 / 3 + 2 / 3 + 1) * x) *
        deriv ((fun z => (1 + 2 * z) * ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 3)) ∘ R) x -
      1 / 3 * (2 / 3) * ((fun z => (1 + 2 * z) * ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 3)) ∘ R) x =
      0 := by
  set G : ℂ → ℂ := fun z => (1 + 2 * z) * ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 3) with hG
  set w : ℂ → ℂ := fun y => 1 - ((1 - y) / (1 + 2 * y)) ^ 3 with hw
  set z := R x with hz
  have h12 : 1 + 2 * z ≠ 0 := fun h => by
    norm_num [show z = -1 / 2 by linear_combination h / 2] at hx
  have h1 : 1 - z ≠ 0 := fun h => by norm_num [show z = 1 by linear_combination -h] at hx
  have hz3 : ‖z ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (by linarith) three_ne_zero
  obtain ⟨hGa, hG₁, hG₂⟩ :=
    analyticAt_deriv_one_add_two_mul_ordinaryHypergeometric_cube (a := 1 / 3) (b := 2 / 3)
      (c := 1) hz3
  have hwa : AnalyticAt ℂ w z := by fun_prop (disch := exact h12)
  -- First and second derivatives of `G ∘ R`, through those of `w`, from `w ∘ R = id` near `x`.
  have hwR' : w ∘ R =ᶠ[𝓝 x] id := hwR
  have key := deriv_deriv_comp_of_comp_eventuallyEq_id hwa.contDiffAt hR.contDiffAt
    hGa.contDiffAt hwR'
  have hρ := deriv_mul_deriv_eq_one_of_eventually_leftInverse (f := R) (g := w) hwR
    hwa.differentiableAt hR.differentiableAt
  have hD₁ := deriv_comp x hGa.differentiableAt hR.differentiableAt
  have hxz : w z = x := hwR.self_of_nhds
  have hode := ordinaryHypergeometric_gaussEquation_of_norm_lt_one (1 / 3 : ℂ) (2 / 3) 1
    (fun k hk => k.succ_ne_zero (by exact_mod_cast eq_neg_iff_add_eq_zero.mp hk)) hz3
  rw [← hz] at key hρ hD₁
  rw [hD₁] at key ⊢
  rw [hG₁] at key ⊢
  rw [hG₂] at key
  simp only [hw, (hasDerivAt_ramanujanMap h12).deriv,
    deriv_deriv_ramanujanMap h12, Function.comp_apply, ← hz] at key hρ ⊢
  generalize deriv (deriv (G ∘ R)) x = D₂ at key ⊢
  generalize deriv R x = ρ at key hρ ⊢
  clear_value z
  subst hxz
  simp only [hw, hG]
  generalize deriv (deriv (₂F₁ (1 / 3 : ℂ) (2 / 3) 1)) (z ^ 3) = F₂ at key hode ⊢
  generalize deriv (₂F₁ (1 / 3 : ℂ) (2 / 3) 1) (z ^ 3) = F₁ at key hode ⊢
  generalize ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 3) = F₀ at key hode ⊢
  obtain rfl := eq_one_div_of_mul_eq_one_right hρ
  linear_combination (norm := skip) (1 - ((1 - z) / (1 + 2 * z)) ^ 3) *
      ((1 - z) / (1 + 2 * z)) ^ 3 / (9 * (1 - z) ^ 2 / (1 + 2 * z) ^ 4) ^ 2 * key +
    z ^ 2 * (1 + 2 * z) ^ 3 / (1 - z) ^ 2 * hode
  have h12' : 1 + z * 2 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- The branch `v ↦ (1 − s)/(1 + 2s)`, `s = (1 − v)^{1/3}`, undoes the map
`w(z) = 1 − ((1 − z)/(1 + 2z))³` near `0`. -/
private theorem eventually_ramanujanBranch_comp :
    ∀ᶠ z in 𝓝 (0 : ℂ), (1 - (1 - (1 - ((1 - z) / (1 + 2 * z)) ^ 3)) ^ (3⁻¹ : ℂ)) /
      (1 + 2 * (1 - (1 - ((1 - z) / (1 + 2 * z)) ^ 3)) ^ (3⁻¹ : ℂ)) = z := by
  have hr : ContinuousAt (fun z : ℂ => (1 - z) / (1 + 2 * z)) 0 := by fun_prop (disch := norm_num)
  -- Near `0`, `(1 − z)/(1 + 2z)` is near `1`, where the principal cube root inverts the cube.
  have harg : ∀ᶠ z in 𝓝 (0 : ℂ), arg ((1 - z) / (1 + 2 * z)) ∈ Set.Ioo (-(π / 3)) (π / 3) :=
    ((continuousAt_arg (by simp)).comp hr).eventually_mem
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [harg, (by fun_prop : ContinuousAt (fun z : ℂ => 1 + 2 * z) 0).eventually_ne
    (by norm_num : (1 : ℂ) + 2 * 0 ≠ 0)] with z hz h12
  rw [sub_sub_cancel, pow_cpow_ofNat_inv hz.1 hz.2.le,
    one_sub_div_one_add_two_mul_involutive h12]

/-- **Ramanujan's cubic transformation of the Gauss function** (DLMF 15.8.33), near `0`:
`F(1/3, 2/3; 1; 1 − ((1 − z)/(1 + 2z))³) = (1 + 2z) F(1/3, 2/3; 1; z³)` for `z` near `0`. -/
theorem ordinaryHypergeometric_ramanujan_eventuallyEq :
    (fun z : ℂ => ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (1 - ((1 - z) / (1 + 2 * z)) ^ 3)) =ᶠ[𝓝 0]
      fun z => (1 + 2 * z) * ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 3) := by
  set G : ℂ → ℂ := fun z => (1 + 2 * z) * ₂F₁ (1 / 3 : ℂ) (2 / 3) 1 (z ^ 3) with hG
  set w : ℂ → ℂ := fun y => 1 - ((1 - y) / (1 + 2 * y)) ^ 3 with hw
  -- The branch `R(v) = (1 − s)/(1 + 2s)`, `s = (1 − v)^{1/3}`, of the inverse of `w` near `0`.
  set S : ℂ → ℂ := fun v => (1 - v) ^ (3⁻¹ : ℂ) with hS
  set R : ℂ → ℂ := fun v => (1 - S v) / (1 + 2 * S v) with hR
  have hS0 : S 0 = 1 := by simp [hS]
  have hSa : AnalyticAt ℂ S 0 :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (by simp)
  have hRa : AnalyticAt ℂ R 0 := (analyticAt_const.sub hSa).div
    (analyticAt_const.add (analyticAt_const.mul hSa)) (by rw [hS0]; norm_num)
  have hR0 : R 0 = 0 := by simp [hR, hS0]
  have hwR : ∀ᶠ v in 𝓝 0, 1 - ((1 - R v) / (1 + 2 * R v)) ^ 3 = v := by
    filter_upwards [((hSa.continuousAt.const_mul 2).const_add 1).eventually_ne
      (by rw [hS0]; norm_num : (1 : ℂ) + 2 * S 0 ≠ 0)] with v hv
    simp only [hR]
    rw [one_sub_div_one_add_two_mul_involutive hv]
    simp [hS]
  -- `F = G ∘ R` near `0`, by uniqueness for the hypergeometric equation.
  have hGR : AnalyticAt ℂ (G ∘ R) 0 := by
    refine AnalyticAt.comp_of_eq ?_ hRa hR0
    exact (by fun_prop : AnalyticAt ℂ (fun y : ℂ => 1 + 2 * y) 0).mul
      ((analyticOnNhd_ordinaryHypergeometric ℂ (1 / 3 : ℂ) (2 / 3) 1 _ (by simp)).comp
        (f := fun y : ℂ => y ^ 3) (by fun_prop))
  have h₁ := hGR.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation (a := 1 / 3)
    (b := 2 / 3) (c := 1)
    (fun k hk => k.succ_ne_zero (by exact_mod_cast eq_neg_iff_add_eq_zero.mp hk)) <| by
    filter_upwards [hRa.eventually_analyticAt, hwR.eventually_nhds,
      hRa.continuousAt.norm.eventually_lt continuousAt_const (by simp [hR0] : ‖R 0‖ < 1 / 2)]
      with x hRx hwRx hx
    exact gaussEquation_ramanujan_comp hRx hwRx hx
  have hRw : ∀ᶠ z in 𝓝 0, R (w z) = z := eventually_ramanujanBranch_comp
  have hwt : Tendsto w (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt w 0 := by fun_prop (disch := norm_num)
    simpa [hw] using hc.tendsto
  filter_upwards [hwt.eventually h₁, hRw] with z hz₁ hz₂
  have hG0 : G 0 = 1 := by simp [hG]
  simp only [Function.comp_apply, hR0, hz₂, hG0, one_mul] at hz₁
  exact hz₁.symm

end TauCeti
