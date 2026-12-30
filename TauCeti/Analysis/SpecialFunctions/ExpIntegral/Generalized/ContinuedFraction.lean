/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction

/-!
# The generalized exponential integral: continued fraction

For `z ∈ slitPlane` and `p ∉ {0, −1, −2, …}`, the generalized exponential integral has the
continued fraction (DLMF 8.19.17)

`E_p(z) = e^{−z} (1/(z + p/(1 + 1/(z + (p + 1)/(1 + 2/(z + ⋯))))))`,

with partial numerators `1, p, 1, p + 1, 2, p + 2, …` and partial denominators `z, 1, z, 1, …`.
It is Legendre's continued fraction for `z^{−a} e^z Γ(a, z)` (DLMF 8.9.2) at `a = 1 − p`, after
the equivalence transformation that multiplies the odd levels by `z`. On the positive real axis
the fraction converges for every `p`.

## Main definitions

* `TauCeti.expIntegralEContFracPartNum p n`: the partial numerators `1, p, 1, p + 1, 2, …` of
  DLMF 8.19.17.

## Main results

* `TauCeti.expIntegralEContFracPartNum_one`, `TauCeti.expIntegralEContFracPartNum_two_mul_add_two`,
  `TauCeti.expIntegralEContFracPartNum_two_mul_add_three`: the values `1`, `p + k`, `k + 1`, and
  `TauCeti.mul_upperIncompleteGammaContFracPartNum_one_sub`: for `z ≠ 0` they are `z` times the
  partial numerators of Legendre's fraction at `a = 1 − p`.
* `TauCeti.tendsto_convs_expIntegralE`, `TauCeti.tendsto_convs_expIntegralE_ofReal`: the continued
  fraction DLMF 8.19.17 on `slitPlane` for `p ∉ {0, −1, −2, …}`, and at `x > 0` for every `p`.
* `TauCeti.contFrac_convs_expIntegralE_neg_natCast`: at order `−m`, convergent `2m + 1`
  equals `e^z E_{−m}(z)` for every `z`.
* `TauCeti.contFrac_dens_expIntegralE_neg_natCast` has denominator `z^{m+1}` at index `2m + 1`.

## References

* NIST Digital Library of Mathematical Functions, [§8.19](https://dlmf.nist.gov/8.19),
  equation 8.19.17.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland and W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, (14.1.19), p. 278.
* The equivalence transformation follows B. Braams, `lean-DLMF`,
  <https://github.com/bjbraams/lean-DLMF>,
  `DLMF/IncompleteGamma/ExponentialIntegral/RepresentationsAndContinuation.lean`.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace TauCeti

/-! ### The continued fraction DLMF 8.19.17 -/

/-- The partial numerators of the continued fraction DLMF 8.19.17 for `e^z E_p(z)`: `a₁ = 1`,
`a_{2k} = p + k − 1` and `a_{2k+1} = k` for `k ≥ 1`. They are paired with the partial denominators
`z, 1, z, 1, …` and the head `0`; the value at `n = 0` is not used. -/
def expIntegralEContFracPartNum (p : ℂ) (n : ℕ) : ℂ :=
  upperIncompleteGammaContFracPartNum (1 - p) 1 n

/-- DLMF 8.19.17 uses the numerators of Legendre's fraction at `a = 1 − p`, `z = 1`. -/
theorem expIntegralEContFracPartNum_def (p : ℂ) (n : ℕ) :
    expIntegralEContFracPartNum p n = upperIncompleteGammaContFracPartNum (1 - p) 1 n :=
  (rfl)

/-- The first partial numerator of DLMF 8.19.17 is `1`. -/
@[simp]
theorem expIntegralEContFracPartNum_one (p : ℂ) : expIntegralEContFracPartNum p 1 = 1 := by
  simp [expIntegralEContFracPartNum_def]

/-- The partial numerator `a_{2k+2}` of DLMF 8.19.17 is `p + k`. -/
@[simp]
theorem expIntegralEContFracPartNum_two_mul_add_two (p : ℂ) (k : ℕ) :
    expIntegralEContFracPartNum p (2 * k + 2) = p + k := by
  rw [expIntegralEContFracPartNum_def, upperIncompleteGammaContFracPartNum_two_mul_add_two,
    inv_one, mul_one]
  ring

/-- The partial numerator `a_{2k+3}` of DLMF 8.19.17 is `k + 1`. -/
@[simp]
theorem expIntegralEContFracPartNum_two_mul_add_three (p : ℂ) (k : ℕ) :
    expIntegralEContFracPartNum p (2 * k + 3) = k + 1 := by
  simp [expIntegralEContFracPartNum_def]

/-- For `z ≠ 0`, the partial numerators of DLMF 8.19.17 are `z` times those of Legendre's
continued fraction for `z^{p−1} e^z Γ(1 − p, z)`. -/
theorem mul_upperIncompleteGammaContFracPartNum_one_sub (p : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    z * upperIncompleteGammaContFracPartNum (1 - p) z n = expIntegralEContFracPartNum p n := by
  rw [upperIncompleteGammaContFracPartNum_eq_mul_inv, expIntegralEContFracPartNum_def,
    mul_left_comm, mul_inv_cancel₀ hz, mul_one]

/-- For `z ≠ 0`, DLMF 8.19.17 is the equivalence transform of Legendre's fraction at
`a = 1 − p` with scaling factors `1, z, 1, z, …`. -/
private theorem contFrac_expIntegralE_eq (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    contFrac (expIntegralEContFracPartNum p) (fun n => if Odd n then z else 1) =
      contFrac (fun n => (if Odd (n - 1) then z else 1) * (if Odd n then z else 1) *
          upperIncompleteGammaContFracPartNum (1 - p) z n)
        fun n => (if Odd n then z else 1) * 1 := by
  refine contFrac_congr (fun n hn => ?_) fun n _ => (mul_one _).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : (if Odd m then z else 1) * (if Odd (m + 1) then z else 1) = z := by
    by_cases h : Odd m <;> simp [h, Nat.odd_add_one]
  rw [Nat.add_sub_cancel, hc, mul_upperIncompleteGammaContFracPartNum_one_sub p hz]

/-- At order `−m`, the denominator of convergent `2m + 1` is `z^{m+1}`. -/
@[simp]
theorem contFrac_dens_expIntegralE_neg_natCast (m : ℕ) (z : ℂ) :
    (contFrac (expIntegralEContFracPartNum (-m)) fun n => if Odd n then z else 1).dens
      (2 * m + 1) = z ^ (m + 1) := by
  by_cases hz : z = 0
  · subst z
    rw [zero_pow (by omega : m + 1 ≠ 0), contFrac_dens_eq]
    generalize expIntegralEContFracPartNum (-↑m) = a
    induction m with
    | zero => simp [GenContFract.contsAux_recurrence (contFrac_s_get? a _ 0) rfl rfl]
    | succ m ih =>
      rw [Nat.mul_succ, GenContFract.contsAux_recurrence (contFrac_s_get? a _ (2 * m + 2)) rfl rfl]
      simp [ih, Nat.odd_add_one]
  rw [contFrac_expIntegralE_eq _ hz,
    contFrac_dens_mul_mul (b := fun _ => 1) (c := fun n => if Odd n then z else 1),
    sub_neg_eq_add, add_comm (1 : ℂ),
    contFrac_dens_upperIncompleteGammaContFracPartNum_natCast_add_one, mul_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), pow_succ _ (m + 1)]
    simp [ih, Nat.odd_add_one]

/-- **DLMF 8.19.17** at order `−m`. For every `z`, the convergent of index `2m + 1`
equals `e^z E_{−m}(z)`. At `z = 0` both sides have the junk value zero, since the denominator
vanishes and `expIntegralE_zero_right` applies. -/
theorem contFrac_convs_expIntegralE_neg_natCast (m : ℕ) (z : ℂ) :
    (contFrac (expIntegralEContFracPartNum (-m)) fun n => if Odd n then z else 1).convs
      (2 * m + 1) = cexp z * expIntegralE (-m) z := by
  by_cases hz : z = 0
  · subst z
    simp [GenContFract.conv_eq_num_div_den]
  rw [contFrac_expIntegralE_eq _ hz,
    contFrac_convs_mul_mul (b := fun _ => 1) (c := fun n => if Odd n then z else 1)
      (fun k _ _ => by split_ifs <;> simp [hz]), ite_eq_right (by simp : ¬ Odd 0), one_mul,
    expIntegralE_def, sub_neg_eq_add, add_comm (1 : ℂ),
    contFrac_convs_upperIncompleteGammaContFracPartNum_natCast_add_one, neg_add, sub_eq_add_neg]
  ring

/-- Convergence of Legendre's fraction for `z^{p−1} e^z Γ(1 − p, z)` transfers to the fraction
DLMF 8.19.17 for `e^z E_p(z)`. -/
private theorem tendsto_convs_expIntegralE_of_upperIncompleteGamma {p z : ℂ} (hz : z ≠ 0)
    (h : (∀ᶠ n in atTop,
        (contFrac (upperIncompleteGammaContFracPartNum (1 - p) z) fun _ => 1).dens n ≠ 0) ∧
      Tendsto (contFrac (upperIncompleteGammaContFracPartNum (1 - p) z) fun _ => 1).convs atTop
        (𝓝 (z ^ (-(1 - p)) * cexp z * upperIncompleteGamma (1 - p) z))) :
    (∀ᶠ n in atTop,
        (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).dens n ≠ 0) ∧
      Tendsto (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).convs
        atTop (𝓝 (cexp z * expIntegralE p z)) := by
  have hc0 : (if Odd 0 then z else 1) = 1 := by simp
  have hc (k : ℕ) : (if Odd k then z else 1) ≠ 0 := by split_ifs <;> simp [hz]
  have hv :
      z ^ (-(1 - p)) * cexp z * upperIncompleteGamma (1 - p) z = cexp z * expIntegralE p z := by
    rw [neg_sub, expIntegralE_def]
    ring
  rw [contFrac_expIntegralE_eq p hz, ← hv]
  refine ⟨h.1.mono fun n hn => ?_, h.2.congr fun n => ?_⟩
  · have hd := contFrac_dens_mul_mul (a := upperIncompleteGammaContFracPartNum (1 - p) z)
      (b := fun _ => 1) (c := fun n => if Odd n then z else 1) n
    rw [hd]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hc k) hn
  · simpa only [hc0, one_mul] using
      (contFrac_convs_mul_mul (a := upperIncompleteGammaContFracPartNum (1 - p) z)
        (b := fun _ => 1) (c := fun n => if Odd n then z else 1) (n := n) fun k _ _ => hc k).symm

/-- **DLMF 8.19.17**: for `z ∈ slitPlane` and `p ∉ {0, −1, −2, …}`, the continued fraction
`1/(z + p/(1 + 1/(z + (p + 1)/(1 + 2/(z + ⋯)))))` has eventually nonzero denominators, and its
convergents tend to `e^z E_p(z)`. -/
theorem tendsto_convs_expIntegralE {p : ℂ} (hp : ∀ m : ℕ, p ≠ -m) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (∀ᶠ n in atTop,
        (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).dens n ≠ 0) ∧
      Tendsto (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).convs
        atTop (𝓝 (cexp z * expIntegralE p z)) :=
  tendsto_convs_expIntegralE_of_upperIncompleteGamma (slitPlane_ne_zero hz)
    (tendsto_convs_upperIncompleteGamma (fun m h => hp m (by linear_combination -h)) hz)

/-- **DLMF 8.19.17 at a positive real argument**: for `x > 0` and every `p`, the continued
fraction `1/(x + p/(1 + 1/(x + (p + 1)/(1 + 2/(x + ⋯)))))` has eventually nonzero denominators,
and its convergents tend to `e^x E_p(x)`. -/
theorem tendsto_convs_expIntegralE_ofReal (p : ℂ) {x : ℝ} (hx : 0 < x) :
    (∀ᶠ n in atTop,
        (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then (x : ℂ) else 1).dens n ≠
          0) ∧
      Tendsto (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then (x : ℂ) else 1).convs
        atTop (𝓝 (cexp x * expIntegralE p x)) :=
  tendsto_convs_expIntegralE_of_upperIncompleteGamma (ofReal_ne_zero.2 hx.ne')
    (tendsto_convs_upperIncompleteGamma_ofReal (1 - p) hx)

end TauCeti
