/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Lommel function `s_{μ,ν}`

The Lommel function `s_{μ,ν}` is the power-series particular solution of the inhomogeneous Bessel
equation with power forcing,

`w′′ + w′/z + (1 − ν²/z²) w = z^{μ−1}`

(DLMF 11.9.1). With `a = ½(μ − ν + 1)`, `b = ½(μ + ν + 1)` and the regularized hypergeometric
series `𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x = ∑ₖ xᵏ / (Γ(b₁ + k) Γ(b₂ + k))`,
it is

`s_{μ,ν}(z) = 2^{μ−1} Γ(a) Γ(b) (z/2)^{μ+1} 𝐅₁₂(a + 1, b + 1; −(z/2)²)`,

with principal powers, so that it is holomorphic on the slit plane. At the regular parameters,
where neither `a` nor `b` is a pole of `Γ` (that is, `μ ± ν ∉ {−1, −3, −5, …}`), this is DLMF's
series 11.9.3; at the other parameters DLMF leaves `s_{μ,ν}` undefined, and the definition takes
the junk value `0` of Mathlib's `Γ` at its poles.

This file defines `Complex.lommelSmallS` and proves:

* the power series `s_{μ,ν}(z) = z^{μ+1} ∑ₖ (−1)ᵏ z^{2k} / a_{k+1}(μ, ν)` with
  `a_k(μ, ν) = ∏_{m=1}^{k} ((μ + 2m − 1)² − ν²)` at regular parameters
  (`Complex.hasSum_lommelSmallS`, DLMF 11.9.3–11.9.4);
* holomorphy on the slit plane and the symmetry `s_{μ,−ν} = s_{μ,ν}` (DLMF 11.9.6);
* Lommel's equation at regular parameters (`Complex.lommelSmallS_ode`, DLMF 11.9.1);
* the recurrence `s_{μ+2,ν} = z^{μ+1} − ((μ + 1)² − ν²) s_{μ,ν}` and the derivative identities
  `s′_{μ,ν} + (ν/z) s_{μ,ν} = (μ + ν − 1) s_{μ−1,ν−1}`,
  `s′_{μ,ν} − (ν/z) s_{μ,ν} = (μ − ν − 1) s_{μ−1,ν+1}` with their sum and difference
  (Gradshteyn–Ryzhik 8.575);
* the Struve function as a Lommel function, `s_{ν,ν} = 2^{ν−1} √π Γ(ν + ½) 𝐇_ν`
  (`Complex.lommelSmallS_self`), and `s_{1,0} = 1 − J₀` (`Complex.lommelSmallS_one_zero`).

The derivative identities come from the lowering relation of `𝐅₁₂` in a lower parameter
(`Complex.sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right`), and the recurrence from the
shift of both lower parameters (`Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`); Lommel's
equation follows from the two, as Bessel's equation does from DLMF 10.6.2, along the lines of the
Struve functions in `TauCeti.Analysis.SpecialFunctions.Struve.Basic`. The derivative identities
need no regularity, only `μ ∓ ν ≠ 1` (where the coefficient `μ ∓ ν − 1` vanishes): at the
irregular parameters both sides take the junk value `0`.

## References

* *NIST Digital Library of Mathematical Functions*, §11.9, <https://dlmf.nist.gov/11.9>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §3.10.1.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  8.570–8.577.
-/

public section

noncomputable section

open scoped Real Topology

namespace Complex

/-- The Lommel function `s_{μ,ν}(z) = 2^{μ−1} Γ(a) Γ(b) (z/2)^{μ+1} 𝐅₁₂(a + 1, b + 1; −(z/2)²)`
with `a = ½(μ − ν + 1)`, `b = ½(μ + ν + 1)` (DLMF 11.9.3), where
`𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x`. It is DLMF's `s_{μ,ν}` when neither
`a` nor `b` is a pole of `Γ`, and `0` otherwise. -/
def lommelSmallS (μ ν z : ℂ) : ℂ :=
  2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) * (z / 2) ^ (μ + 1) *
    regularizedHGFun {1} {(μ - ν + 3) / 2, (μ + ν + 3) / 2} (-(z / 2) ^ 2)

/-- The defining formula of the Lommel function `s_{μ,ν}`. -/
theorem lommelSmallS_def (μ ν z : ℂ) :
    lommelSmallS μ ν z =
      2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) * (z / 2) ^ (μ + 1) *
        regularizedHGFun {1} {(μ - ν + 3) / 2, (μ + ν + 3) / 2} (-(z / 2) ^ 2) :=
  (rfl)

/-- The symmetry `s_{μ,−ν} = s_{μ,ν}` of the Lommel function (DLMF 11.9.6). -/
@[simp]
theorem lommelSmallS_neg (μ ν z : ℂ) : lommelSmallS μ (-ν) z = lommelSmallS μ ν z := by
  rw [lommelSmallS_def, lommelSmallS_def, sub_neg_eq_add, ← sub_eq_add_neg, Multiset.pair_comm]
  ring

/-! ### The functions `(z/2)^{a+b} 𝐅₁₂(a + 1, b + 1; −(z/2)²)` -/

/-- The series `𝐅₁₂(b₁, b₂; ·)`. -/
local notation "𝐅" b₁ ", " b₂ => regularizedHGFun {1} {b₁, b₂}

private theorem card_le_pair (b₁ b₂ : ℂ) :
    Multiset.card ({1} : Multiset ℂ) ≤ Multiset.card ({b₁, b₂} : Multiset ℂ) := by
  simp

/-- The normalized Lommel function `(z/2)^{a+b} 𝐅₁₂(a + 1, b + 1; −(z/2)²)`; the Lommel function
`s_{μ,ν}` is `2^{μ−1} Γ(a) Γ(b)` times it at `a = ½(μ − ν + 1)`, `b = ½(μ + ν + 1)`. -/
private def lommelAux (a b z : ℂ) : ℂ := (z / 2) ^ (a + b) * (𝐅 a + 1, b + 1) (-(z / 2) ^ 2)

private theorem lommelAux_comm (a b : ℂ) : lommelAux a b = lommelAux b a := by
  ext z
  rw [lommelAux, lommelAux, add_comm a b, Multiset.pair_comm]

/-- The Lommel function `s_{μ,ν}` as `2^{μ−1} Γ(a) Γ(b)` times the normalized Lommel function, for
parameters `a`, `b` given in any form equal to `½(μ − ν + 1)`, `½(μ + ν + 1)`. -/
private theorem lommelSmallS_eq_mul_lommelAux {μ ν a b : ℂ} (ha : (μ - ν + 1) / 2 = a)
    (hb : (μ + ν + 1) / 2 = b) (z : ℂ) :
    lommelSmallS μ ν z = 2 ^ (μ - 1) * Gamma a * Gamma b * lommelAux a b z := by
  have hab : a + b = μ + 1 := by rw [← ha, ← hb]; ring
  have ha' : a + 1 = (μ - ν + 3) / 2 := by rw [← ha]; ring
  have hb' : b + 1 = (μ + ν + 3) / 2 := by rw [← hb]; ring
  rw [lommelSmallS_def, lommelAux, hab, ha', hb', ha, hb]
  ring

private theorem lommelSmallS_eq_lommelAux (μ ν : ℂ) :
    lommelSmallS μ ν = fun z => 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) *
      Gamma ((μ + ν + 1) / 2) * lommelAux ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z :=
  funext (lommelSmallS_eq_mul_lommelAux rfl rfl)

/-- `2^v = 2^w · 4` for `w + 2 = v`, the normalization of the powers of two in the Lommel
constants. -/
private theorem two_cpow_eq_mul_four {v w : ℂ} (h : w + 2 = v) : (2 : ℂ) ^ v = 2 ^ w * 4 := by
  rw [← h, cpow_add _ _ two_ne_zero]
  norm_num

private theorem analyticAt_lommelAux (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lommelAux a b) z := by
  have hF : AnalyticAt ℂ (fun w => (𝐅 a + 1, b + 1) (-(w / 2) ^ 2)) z :=
    (analyticAt_regularizedHGFun_of_card_le (card_le_pair _ _) _).comp (by fun_prop)
  have hp : AnalyticAt ℂ (fun w : ℂ => (w / 2) ^ (a + b)) z := by
    fun_prop (disch := exact TauCeti.div_ofReal_mem_slitPlane hz two_pos)
  exact hp.mul hF

/-- The derivative of the normalized Lommel function lowers `a`:
`L_{a,b}′(z) = ((b − a)/z) L_{a,b}(z) + L_{a−1,b}(z)`. -/
private theorem hasDerivAt_lommelAux (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelAux a b) ((b - a) / z * lommelAux a b z + lommelAux (a - 1) b z) z := by
  have hs : z / 2 ∈ slitPlane := TauCeti.div_ofReal_mem_slitPlane hz two_pos
  have hs0 : z / 2 ≠ 0 := slitPlane_ne_zero hs
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := (hasDerivAt_id' z).div_const 2
  have hpow : HasDerivAt (fun w : ℂ => (w / 2) ^ (a + b))
      ((a + b) * (z / 2) ^ (a + b - 1) * (1 / 2)) z := hd.cpow_const hs
  have hx : HasDerivAt (fun w : ℂ => -(w / 2) ^ 2) (-(2 * (z / 2) ^ 1 * (1 / 2))) z :=
    (hd.pow 2).neg
  have hF : HasDerivAt (fun w => (𝐅 a + 1, b + 1) (-(w / 2) ^ 2))
      (deriv (𝐅 a + 1, b + 1) (-(z / 2) ^ 2) * (-(2 * (z / 2) ^ 1 * (1 / 2)))) z :=
    ((differentiable_regularizedHGFun_of_card_le (card_le_pair _ _) _).hasDerivAt).comp z hx
  refine (hpow.mul hF).congr_deriv ?_
  -- the lowering relation `a 𝐅(a + 1, b + 1; x) + x 𝐅′(a + 1, b + 1; x) = 𝐅(a, b + 1; x)`
  have h := sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right (card_le_pair (a + 1) (b + 1))
    (Multiset.mem_cons_self (a + 1) {b + 1}) (-(z / 2) ^ 2)
  rw [Multiset.insert_eq_cons, Multiset.erase_cons_head, add_sub_cancel_right] at h
  simp only [← Multiset.insert_eq_cons] at h
  have he : a - 1 + b = a + b - 1 := by ring
  have hp : (z / 2) ^ (a + b) = (z / 2) ^ (a + b - 1) * (z / 2) := by
    rw [← TauCeti.cpow_add_one_of_ne_zero hs0, sub_add_cancel]
  rw [lommelAux, lommelAux, sub_add_cancel, he, hp, ← h]
  field_simp
  ring

/-- The derivative of the normalized Lommel function lowers `b`:
`L_{a,b}′(z) = ((a − b)/z) L_{a,b}(z) + L_{a,b−1}(z)`. -/
private theorem hasDerivAt_lommelAux' (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelAux a b) ((a - b) / z * lommelAux a b z + lommelAux a (b - 1) z) z := by
  rw [lommelAux_comm a b, lommelAux_comm a (b - 1)]
  exact hasDerivAt_lommelAux b a hz

/-- Lowering both parameters: `L_{a−1,b−1}(z) = (z/2)^{a+b−2} (Γ(a) Γ(b))⁻¹ − L_{a,b}(z)`. -/
private theorem lommelAux_sub_one_sub_one (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    lommelAux (a - 1) (b - 1) z =
      (z / 2) ^ (a + b - 2) * ((Gamma a)⁻¹ * (Gamma b)⁻¹) - lommelAux a b z := by
  have hs0 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h := regularizedHGFun_one_left_eq_inv_prod_add_mul (b := {a, b}) (by simp) (-(z / 2) ^ 2)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, mul_inv] at h
  simp only [← Multiset.insert_eq_cons] at h
  have hp : (z / 2) ^ (a + b) = (z / 2) ^ (a + b - 2) * (z / 2) ^ 2 := by
    rw [pow_two, ← mul_assoc, ← TauCeti.cpow_add_one_of_ne_zero hs0,
      ← TauCeti.cpow_add_one_of_ne_zero hs0]
    ring_nf
  have he : a - 1 + (b - 1) = a + b - 2 := by ring
  rw [lommelAux, lommelAux, sub_add_cancel, sub_add_cancel, h, he, hp]
  ring

/-- The inhomogeneous Bessel equation of the normalized Lommel function. -/
private theorem lommelAux_ode (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelAux a b) z + deriv (lommelAux a b) z / z +
      (1 - (b - a) ^ 2 / z ^ 2) * lommelAux a b z =
        (z / 2) ^ (a + b - 2) * ((Gamma a)⁻¹ * (Gamma b)⁻¹) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hd : deriv (lommelAux a b) =ᶠ[𝓝 z] fun w =>
      (b - a) / w * lommelAux a b w + lommelAux (a - 1) b w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_lommelAux a b hw).deriv
  have h2 : HasDerivAt (fun w => (b - a) / w * lommelAux a b w + lommelAux (a - 1) b w)
      ((0 * z - (b - a) * 1) / z ^ 2 * lommelAux a b z +
        (b - a) / z * ((b - a) / z * lommelAux a b z + lommelAux (a - 1) b z) +
        ((a - 1 - b) / z * lommelAux (a - 1) b z + lommelAux (a - 1) (b - 1) z)) z :=
    (((hasDerivAt_const z (b - a)).div (hasDerivAt_id' z) hz0).mul
      (hasDerivAt_lommelAux a b hz)).add (hasDerivAt_lommelAux' (a - 1) b hz)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, h2.deriv,
    (hasDerivAt_lommelAux a b hz).deriv, lommelAux_sub_one_sub_one a b hz0]
  field_simp
  ring

/-! ### Holomorphy and the power series -/

/-- The Lommel function `s_{μ,ν}` is analytic on the slit plane. -/
theorem analyticAt_lommelSmallS (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lommelSmallS μ ν) z := by
  rw [lommelSmallS_eq_lommelAux]
  exact analyticAt_const.mul (analyticAt_lommelAux _ _ hz)

/-- The Lommel function `s_{μ,ν}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_lommelSmallS (μ ν : ℂ) : AnalyticOnNhd ℂ (lommelSmallS μ ν) slitPlane :=
  fun _ hz => analyticAt_lommelSmallS μ ν hz

/-- The power series of the Lommel function (DLMF 11.9.3–11.9.4): at the regular parameters
`μ ± ν ∉ {−1, −3, −5, …}`, for every `z`,
`s_{μ,ν}(z) = z^{μ+1} ∑ₖ (−1)ᵏ z^{2k} / a_{k+1}(μ, ν)` with
`a_k(μ, ν) = ∏_{m=1}^{k} ((μ + 2m − 1)² − ν²)`, and the principal power `z^{μ+1}`. -/
theorem hasSum_lommelSmallS {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) (z : ℂ) :
    HasSum (fun k : ℕ => z ^ (μ + 1) * ((-1) ^ k * z ^ (2 * k) /
      ∏ m ∈ Finset.range (k + 1), ((μ + 2 * m + 1) ^ 2 - ν ^ 2))) (lommelSmallS μ ν z) := by
  have ha : ∀ n : ℕ, (μ - ν + 1) / 2 ≠ -n := fun n h => h₁ n (by linear_combination 2 * h)
  have hb : ∀ n : ℕ, (μ + ν + 1) / 2 ≠ -n := fun n h => h₂ n (by linear_combination 2 * h)
  have h2 : (2 : ℂ) ^ (μ + 1) = 2 ^ (μ - 1) * 4 := two_cpow_eq_mul_four (by ring)
  have hpow : (z / 2) ^ (μ + 1) = z ^ (μ + 1) / 2 ^ (μ + 1) := by
    simpa using TauCeti.div_ofReal_cpow (r := 2) zero_le_two z (μ + 1)
  have h2ne : (2 : ℂ) ^ (μ - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hx : -(z / 2) ^ 2 = -z ^ 2 / 4 := by ring
  rw [lommelSmallS_def, hx]
  refine ((hasSum_regularizedHGFun_one_pair _ _ z).mul_left _).congr_fun fun k => ?_
  have hA := Gamma_add_natCast_eq_ascPochhammer_eval_mul ha (k + 1)
  have hB := Gamma_add_natCast_eq_ascPochhammer_eval_mul hb (k + 1)
  have hpa : (ascPochhammer ℂ (k + 1)).eval ((μ - ν + 1) / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, -, hm⟩
    exact ha m (by rw [hm, neg_neg])
  have hpb : (ascPochhammer ℂ (k + 1)).eval ((μ + ν + 1) / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, -, hm⟩
    exact hb m (by rw [hm, neg_neg])
  have h4 : (2 : ℂ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have hka : (k : ℂ) + (μ - ν + 3) / 2 = (μ - ν + 1) / 2 + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have hkb : (k : ℂ) + (μ + ν + 3) / 2 = (μ + ν + 1) / 2 + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hka, hkb, hA, hB, TauCeti.prod_range_sq_sub_sq_eq_ascPochhammer_eval_mul, hpow, h2, div_pow,
    h4]
  have hGa := Gamma_ne_zero ha
  have hGb := Gamma_ne_zero hb
  field_simp
  ring

/-! ### Lommel's equation -/

/-- At regular parameters the constant `2^{μ−1} Γ(a) Γ(b)` cancels the reciprocal Gamma factors of
the forcing term of the normalized Lommel function. -/
private theorem two_cpow_mul_Gamma_mul_Gamma_mul_cpow {μ ν : ℂ}
    (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) (z : ℂ) :
    2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
      ((z / 2) ^ ((μ - ν + 1) / 2 + (μ + ν + 1) / 2 - 2) *
        ((Gamma ((μ - ν + 1) / 2))⁻¹ * (Gamma ((μ + ν + 1) / 2))⁻¹)) = z ^ (μ - 1) := by
  have hGa : Gamma ((μ - ν + 1) / 2) ≠ 0 :=
    Gamma_ne_zero fun n h => h₁ n (by linear_combination 2 * h)
  have hGb : Gamma ((μ + ν + 1) / 2) ≠ 0 :=
    Gamma_ne_zero fun n h => h₂ n (by linear_combination 2 * h)
  have h2 : (2 : ℂ) ^ (μ - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hpow : (z / 2) ^ (μ - 1) = z ^ (μ - 1) / 2 ^ (μ - 1) := by
    simpa using TauCeti.div_ofReal_cpow (r := 2) zero_le_two z (μ - 1)
  have he : (μ - ν + 1) / 2 + (μ + ν + 1) / 2 - 2 = μ - 1 := by ring
  rw [he, hpow]
  field_simp

/-- Lommel's equation (DLMF 11.9.1): at the regular parameters `μ ± ν ∉ {−1, −3, −5, …}`, the
Lommel function `s_{μ,ν}` solves `w′′ + w′/z + (1 − ν²/z²) w = z^{μ−1}` on the slit plane. -/
theorem lommelSmallS_ode {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelSmallS μ ν) z + deriv (lommelSmallS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelSmallS μ ν z = z ^ (μ - 1) := by
  have h := lommelAux_ode ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) hz
  have hν : (μ + ν + 1) / 2 - (μ - ν + 1) / 2 = ν := by ring
  rw [hν] at h
  rw [lommelSmallS_eq_lommelAux, Function.iterate_succ_apply', Function.iterate_one,
    deriv_const_mul_field', deriv_const_mul_field']
  beta_reduce
  rw [← two_cpow_mul_Gamma_mul_Gamma_mul_cpow h₁ h₂ z, ← h, Function.iterate_succ_apply',
    Function.iterate_one]
  ring

/-! ### Recurrences and derivative identities -/

/-- `2^{μ−1} Γ(a) = (μ − ν − 1) 2^{μ−2} Γ(a − 1)` for `a = ½(μ − ν + 1) ≠ 1`, with Mathlib's
functional equation of `Γ`, valid also at the poles. -/
private theorem two_cpow_mul_Gamma_eq {μ ν : ℂ} (h : μ - ν ≠ 1) :
    2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) =
      (μ - ν - 1) * (2 ^ (μ - 1 - 1) * Gamma ((μ - ν + 1) / 2 - 1)) := by
  have ha : (μ - ν + 1) / 2 - 1 ≠ 0 := fun h0 => h (by linear_combination 2 * h0)
  have hΓ := Gamma_add_one _ ha
  rw [sub_add_cancel] at hΓ
  have h2 : (2 : ℂ) ^ (μ - 1) = 2 ^ (μ - 1 - 1) * 2 := by
    rw [← TauCeti.cpow_add_one_of_ne_zero two_ne_zero, sub_add_cancel]
  rw [hΓ, h2]
  ring

/-- The derivative identity `s′_{μ,ν}(z) = (ν/z) s_{μ,ν}(z) + (μ − ν − 1) s_{μ−1,ν+1}(z)` of the
Lommel function on the slit plane, for `μ − ν ≠ 1` (Gradshteyn–Ryzhik 8.575). -/
theorem hasDerivAt_lommelSmallS {μ ν : ℂ} (h : μ - ν ≠ 1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelSmallS μ ν)
      (ν / z * lommelSmallS μ ν z + (μ - ν - 1) * lommelSmallS (μ - 1) (ν + 1) z) z := by
  rw [lommelSmallS_eq_mul_lommelAux (μ := μ - 1) (ν := ν + 1) (a := (μ - ν + 1) / 2 - 1)
    (b := (μ + ν + 1) / 2) (by ring) (by ring)]
  simp only [lommelSmallS_eq_lommelAux]
  refine ((hasDerivAt_lommelAux _ _ hz).const_mul _).congr_deriv ?_
  rw [two_cpow_mul_Gamma_eq h]
  ring

/-- The derivative identity `s′_{μ,ν}(z) = (μ + ν − 1) s_{μ−1,ν−1}(z) − (ν/z) s_{μ,ν}(z)` of the
Lommel function on the slit plane, for `μ + ν ≠ 1` (Gradshteyn–Ryzhik 8.575). -/
theorem hasDerivAt_lommelSmallS' {μ ν : ℂ} (h : μ + ν ≠ 1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelSmallS μ ν)
      ((μ + ν - 1) * lommelSmallS (μ - 1) (ν - 1) z - ν / z * lommelSmallS μ ν z) z := by
  have h' := hasDerivAt_lommelSmallS (ν := -ν) (by rwa [sub_neg_eq_add]) hz
  have hfun : lommelSmallS μ (-ν) = lommelSmallS μ ν := funext (lommelSmallS_neg μ ν)
  have hν : -ν + 1 = -(ν - 1) := by ring
  rw [hfun, hν, lommelSmallS_neg] at h'
  refine h'.congr_deriv ?_
  ring

/-- `2 s′_{μ,ν}(z) = (μ + ν − 1) s_{μ−1,ν−1}(z) + (μ − ν − 1) s_{μ−1,ν+1}(z)` on the slit plane,
for `μ ± ν ≠ 1` (Gradshteyn–Ryzhik 8.575). -/
theorem two_mul_deriv_lommelSmallS {μ ν : ℂ} (h₁ : μ + ν ≠ 1) (h₂ : μ - ν ≠ 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    2 * deriv (lommelSmallS μ ν) z =
      (μ + ν - 1) * lommelSmallS (μ - 1) (ν - 1) z +
        (μ - ν - 1) * lommelSmallS (μ - 1) (ν + 1) z := by
  linear_combination (hasDerivAt_lommelSmallS' h₁ hz).deriv +
    (hasDerivAt_lommelSmallS h₂ hz).deriv

/-- The three-term relation `2ν s_{μ,ν}(z) = z ((μ + ν − 1) s_{μ−1,ν−1}(z) −
(μ − ν − 1) s_{μ−1,ν+1}(z))` on the slit plane, for `μ ± ν ≠ 1` (Gradshteyn–Ryzhik 8.575,
multiplied by `z`). -/
theorem two_mul_mul_lommelSmallS {μ ν : ℂ} (h₁ : μ + ν ≠ 1) (h₂ : μ - ν ≠ 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    2 * ν * lommelSmallS μ ν z =
      z * ((μ + ν - 1) * lommelSmallS (μ - 1) (ν - 1) z -
        (μ - ν - 1) * lommelSmallS (μ - 1) (ν + 1) z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have e := (hasDerivAt_lommelSmallS' h₁ hz).unique (hasDerivAt_lommelSmallS h₂ hz)
  field_simp at e
  linear_combination -e

/-- Lommel's recurrence in the first order (Gradshteyn–Ryzhik 8.575): at the regular parameters
`μ ± ν ∉ {−1, −3, −5, …}`, `s_{μ+2,ν}(z) = z^{μ+1} − ((μ + 1)² − ν²) s_{μ,ν}(z)` for `z ≠ 0`. -/
theorem lommelSmallS_add_two {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ≠ 0) :
    lommelSmallS (μ + 2) ν z = z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelSmallS μ ν z := by
  set a := (μ - ν + 1) / 2 with ha_def
  set b := (μ + ν + 1) / 2 with hb_def
  have ha : ∀ n : ℕ, a ≠ -n := fun n h => h₁ n (by linear_combination 2 * h)
  have hb : ∀ n : ℕ, b ≠ -n := fun n h => h₂ n (by linear_combination 2 * h)
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hGa := Gamma_ne_zero ha
  have hGb := Gamma_ne_zero hb
  have h2 : (2 : ℂ) ^ (μ + 1) = 2 ^ (μ - 1) * 4 := two_cpow_eq_mul_four (by ring)
  have h2' : (2 : ℂ) ^ (μ + 2 - 1) = 2 ^ (μ - 1) * 4 := two_cpow_eq_mul_four (by ring)
  have h2ne : (2 : ℂ) ^ (μ - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hpow : (z / 2) ^ (μ + 1) = z ^ (μ + 1) / (2 ^ (μ - 1) * 4) := by
    rw [← h2]
    simpa using TauCeti.div_ofReal_cpow (r := 2) zero_le_two z (μ + 1)
  have he : a + 1 + (b + 1) - 2 = μ + 1 := by rw [ha_def, hb_def]; ring
  have hμ : (μ + 1) ^ 2 - ν ^ 2 = 4 * a * b := by rw [ha_def, hb_def]; ring
  -- lowering both parameters of `L_{a+1,b+1}` expresses `L_{a,b}` through it
  have hL := lommelAux_sub_one_sub_one (a + 1) (b + 1) hz
  rw [add_sub_cancel_right, add_sub_cancel_right, he, hpow, Gamma_add_one a ha0,
    Gamma_add_one b hb0] at hL
  rw [lommelSmallS_eq_mul_lommelAux (μ := μ + 2) (a := a + 1) (b := b + 1)
      (by rw [ha_def]; ring) (by rw [hb_def]; ring),
    lommelSmallS_eq_mul_lommelAux ha_def.symm hb_def.symm, h2', Gamma_add_one a ha0,
    Gamma_add_one b hb0, hL, hμ]
  field_simp
  ring

/-! ### Special cases -/

/-- The Struve function as a Lommel function (Gradshteyn–Ryzhik 8.573):
`s_{ν,ν}(z) = 2^{ν−1} √π Γ(ν + ½) 𝐇_ν(z)` for every order `ν` and argument `z`. -/
theorem lommelSmallS_self (ν z : ℂ) :
    lommelSmallS ν ν z = 2 ^ (ν - 1) * √π * Gamma (ν + 1 / 2) * struveH ν z := by
  have h₁ : (ν + ν + 1) / 2 = ν + 1 / 2 := by ring
  have h₃ : (ν + ν + 3) / 2 = ν + 3 / 2 := by ring
  simp only [lommelSmallS_def, struveH_def, sub_self, zero_add]
  rw [h₁, h₃, Gamma_one_half_eq_sqrt]
  ring

/-- `s_{1,0}(z) = 1 − J₀(z)` for every `z`: the Lommel function with forcing `1` that vanishes at
the origin. -/
theorem lommelSmallS_one_zero (z : ℂ) : lommelSmallS 1 0 z = 1 - besselJ 0 z := by
  -- `𝐅₁₂(1, 1; x) = ₀F₁(; 1; x)`, since `Γ(1 + n) = n!`
  have hF : regularizedHGFun {1} {1, 1} = regularizedHGFun 0 {1} := by
    ext x
    refine (hasSum_regularizedHGFun (card_le_pair 1 1) x).unique
      ((hasSum_regularizedHGFun (by simp) x).congr_fun fun n => ?_)
    rw [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair,
      regularizedHGFunCoeff_zero_singleton, add_comm (1 : ℂ), Gamma_nat_eq_factorial, mul_inv]
  have h := regularizedHGFun_one_left_eq_inv_prod_add_mul (b := {1, 1}) (by simp) (-(z / 2) ^ 2)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Gamma_one, mul_one, inv_one] at h
  simp only [← Multiset.insert_eq_cons] at h
  rw [hF] at h
  rw [lommelSmallS_def, besselJ, cpow_zero, one_mul, zero_add, h]
  norm_num

end Complex
