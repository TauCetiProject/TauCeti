/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma
public import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Weil functions of a complex torus

Let `Λ` be the lattice of a period pair `L`, `N` a positive integer and `l ∈ Λ`, so that
`t = l / N` is an `N`-torsion point of `ℂ / Λ`. The **Weil function** of `t` is

  `g(z) = exp(η(l) z) σ(N z - t) / σ(N z)`

(`PeriodPair.weilFunction`), with `σ` the Weierstrass sigma function and `η` the quasi-period map.
It is an elliptic function for `Λ` (`PeriodPair.isEllipticFunction_weilFunction`) whose divisor is
`[N]^*(t) - [N]^*(0)`: it has a simple zero at each `z` with `N z ≡ t` and a simple pole at each
`z` with `N z ≡ 0` modulo `Λ` (`PeriodPair.divisor_weilFunction`). So it is an analytic model of
the function `g_T` in the divisor definition `e_N(S, T) = τ_S^* g_T / g_T` of the Weil pairing
(Silverman III.8), for `T = t`.

Translating by the `N`-torsion point `s = m / N` multiplies `g` by a constant
(`PeriodPair.weilFunction_add_div`):

  `g(z + m / N) = exp((η(l) m - η(m) l) / N) g(z)`.

The exponent is computed by Legendre's relation. In the coordinates `l = c ω₁ + d ω₂` and
`m = a ω₁ + b ω₂` the numerator is `-(a d - b c) (η(ω₁) ω₂ - η(ω₂) ω₁)`
(`PeriodPair.quasiPeriod_mul_sub_quasiPeriod_mul`), so for `Im(ω₂ / ω₁) > 0` the multiplier is
`exp(-2π i (a d - b c) / N)` (`PeriodPair.weilFunction_add_div_of_im_pos`), and the opposite
orientation inverts it. For `m ∈ N Λ`, that is for translation by a lattice vector, the multiplier
is `1`, which is how `g` is `Λ`-periodic. On the lattice `ℤ τ + ℤ` of a point of the upper
half-plane, translating the Weil function of `1 / N` by `τ / N` multiplies it by
`ζ_N = exp(2π i / N)`, and translating that of `τ / N` by `1 / N` multiplies it by `ζ_N⁻¹`
(`UpperHalfPlane.weilFunction_periodPair_one_add_div`,
`UpperHalfPlane.weilFunction_periodPair_coe_add_one_div`).

## Main definitions

* `PeriodPair.weilFunction`: the Weil function `exp(η(l) z) σ(N z - l / N) / σ(N z)`.

## Main results

* `PeriodPair.quasiPeriod_mul_sub_quasiPeriod_mul`: `η(l) m - η(m) l` is `a d - b c` times the
  Legendre determinant, and `PeriodPair.exp_quasiPeriod_mul_sub_quasiPeriod_mul`: its exponential
  is `1`.
* `PeriodPair.weilFunction_add_div`: the multiplier of `g` under translation by `m / N`.
* `PeriodPair.weilFunction_add_coe`, `PeriodPair.isEllipticFunction_weilFunction`: `g` is
  elliptic for `Λ`.
* `PeriodPair.meromorphicOrderAt_weilFunction`, `PeriodPair.divisor_weilFunction`: the divisor of
  `g` is `[N]^*(l / N) - [N]^*(0)`.
* `PeriodPair.weilFunction_add_div_of_im_pos`, `PeriodPair.weilFunction_add_div_of_im_neg`: the
  multiplier in the coordinates of the periods, `exp(∓2π i (a d - b c) / N)`.
* `UpperHalfPlane.weilFunction_periodPair_add_div`: the multiplier on `ℤ τ + ℤ` for the frame
  `(τ, 1)`, `exp(2π i (a d - b c) / N)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.
* B. Conrad, *Modular curves and their analytic families* (course notes, Stanford Math 248B),
  Proposition 7.16 and its proof, for the analytic computation of the Weil pairing.
* NIST DLMF, §23.2, for the quasi-periodicity of `σ`.
-/

public section

open Complex
open scoped Real UpperHalfPlane

namespace PeriodPair

variable (L : PeriodPair)

/-! ### The Legendre form on the lattice -/

/-- **The Legendre form in coordinates**: if `l = a ω₁ + b ω₂` and `m = c ω₁ + d ω₂`, then
`η(l) m - η(m) l = (a d - b c) (η(ω₁) ω₂ - η(ω₂) ω₁)`. -/
theorem quasiPeriod_mul_sub_quasiPeriod_mul (l m : L.lattice) {a b c d : ℤ}
    (hl : a * L.ω₁ + b * L.ω₂ = l) (hm : c * L.ω₁ + d * L.ω₂ = m) :
    L.quasiPeriod l * m - L.quasiPeriod m * l =
      (a * d - b * c) * (L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ -
        L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁) := by
  rw [L.quasiPeriod_eq_intCast_mul_add l hl, L.quasiPeriod_eq_intCast_mul_add m hm, ← hl, ← hm]
  ring

/-- **The Legendre form takes values in `2π i ℤ`**: `exp(η(l) m - η(m) l) = 1` for all
`l, m ∈ Λ`. -/
theorem exp_quasiPeriod_mul_sub_quasiPeriod_mul (l m : L.lattice) :
    cexp (L.quasiPeriod l * m - L.quasiPeriod m * l) = 1 := by
  obtain ⟨a, b, hl⟩ := mem_lattice.mp l.property
  obtain ⟨c, d, hm⟩ := mem_lattice.mp m.property
  rw [L.quasiPeriod_mul_sub_quasiPeriod_mul l m hl hm, exp_eq_one_iff]
  rcases L.im_ω₂_div_ω₁_ne_zero.lt_or_gt with h | h
  · exact ⟨-(a * d - b * c), by rw [L.quasiPeriod_legendre_of_im_neg h]; push_cast; ring⟩
  · exact ⟨a * d - b * c, by rw [L.quasiPeriod_legendre h]; push_cast; ring⟩

/-! ### The Weil function -/

/-- The **Weil function** `g(z) = exp(η(l) z) σ(N z - l / N) / σ(N z)` of the `N`-torsion point
`l / N` of `ℂ / Λ`. It is elliptic, with divisor `[N]^*(l / N) - [N]^*(0)`
(`PeriodPair.divisor_weilFunction`), and translation by an `N`-torsion point multiplies it by the
constant of `PeriodPair.weilFunction_add_div`. At the poles, where `σ(N z) = 0`, its value is `0`
by the convention `x / 0 = 0`. -/
noncomputable def weilFunction (N : ℕ) (l : L.lattice) (z : ℂ) : ℂ :=
  cexp (L.quasiPeriod l * z) * L.weierstrassSigma (N * z - l / N) / L.weierstrassSigma (N * z)

theorem weilFunction_def (N : ℕ) (l : L.lattice) (z : ℂ) :
    L.weilFunction N l z =
      cexp (L.quasiPeriod l * z) * L.weierstrassSigma (N * z - l / N) /
        L.weierstrassSigma (N * z) :=
  (rfl)

/-- For `N = 0` the Weil function is identically `0`, as `σ(0) = 0`. -/
@[simp]
theorem weilFunction_zero (l : L.lattice) : L.weilFunction 0 l = 0 := by
  ext z
  simp [weilFunction_def]

/-- **Translation of the Weil function by an `N`-torsion point**: for `l, m ∈ Λ`,
`g(z + m / N) = exp((η(l) m - η(m) l) / N) g(z)`, where `g` is the Weil function of `l / N`. The
multiplier is the quotient `τ_S^* g_T / g_T` of the divisor definition of the Weil pairing
`e_N(S, T)`, for `S = m / N` and `T = l / N`, computed with the analytic `g_T`. -/
theorem weilFunction_add_div (N : ℕ) (l m : L.lattice) (z : ℂ) :
    L.weilFunction N l (z + m / N) =
      cexp ((L.quasiPeriod l * m - L.quasiPeriod m * l) / N) * L.weilFunction N l z := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  -- `σ(w + m) = s exp(η(m) (w + m / 2)) σ(w)` with the same sign `s` for every `w`.
  obtain ⟨a, b, hm⟩ := mem_lattice.mp m.property
  have hσ (w : ℂ) := L.weierstrassSigma_add_coe w m hm
  have hs : ((-1) ^ (a + b + a * b) : ℂ) ≠ 0 := zpow_ne_zero _ (by norm_num)
  set s : ℂ := (-1) ^ (a + b + a * b)
  have h₁ : (N : ℂ) * (z + m / N) - l / N = (N * z - l / N) + m := by field_simp; ring
  have h₂ : (N : ℂ) * (z + m / N) = N * z + m := by field_simp
  rw [weilFunction_def, weilFunction_def, h₁, h₂, hσ, hσ]
  by_cases h0 : L.weierstrassSigma (N * z) = 0
  · simp [h0]
  -- The exponentials of the two `σ` multipliers differ by `exp(-η(m) l / N)`.
  have key : cexp (L.quasiPeriod l * (z + m / N)) *
        cexp (L.quasiPeriod m * (N * z - l / N + m / 2)) =
      cexp ((L.quasiPeriod l * m - L.quasiPeriod m * l) / N) * cexp (L.quasiPeriod l * z) *
        cexp (L.quasiPeriod m * (N * z + m / 2)) := by
    simp only [← exp_add]
    congr 1
    field_simp
    ring
  have hd : s * cexp (L.quasiPeriod m * (N * z + m / 2)) * L.weierstrassSigma (N * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs (exp_ne_zero _)) h0
  rw [← mul_div_assoc, div_eq_div_iff hd h0]
  linear_combination s * L.weierstrassSigma (N * z - l / N) * L.weierstrassSigma (N * z) * key

/-- **The Weil function is `Λ`-periodic**: `g(z + m) = g(z)` for `m ∈ Λ`. This is the case `N m`
of `PeriodPair.weilFunction_add_div`, whose multiplier `exp(η(l) m - η(m) l)` is `1`. -/
@[simp]
theorem weilFunction_add_coe (N : ℕ) (l m : L.lattice) (z : ℂ) :
    L.weilFunction N l (z + m) = L.weilFunction N l z := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h := L.weilFunction_add_div N l (N • m) z
  have hNm : ((N • m : L.lattice) : ℂ) = N * m := by simp
  rw [hNm, mul_div_cancel_left₀ _ hN', map_nsmul, nsmul_eq_mul,
    show (L.quasiPeriod l * (N * m) - N * L.quasiPeriod m * l) / N =
      L.quasiPeriod l * m - L.quasiPeriod m * l by field_simp,
    L.exp_quasiPeriod_mul_sub_quasiPeriod_mul, one_mul] at h
  exact h

/-- The Weil function is meromorphic on `ℂ`. -/
theorem meromorphic_weilFunction (N : ℕ) (l : L.lattice) : Meromorphic (L.weilFunction N l) := by
  intro z
  have hσ (a b : ℂ) : AnalyticAt ℂ (fun w ↦ L.weierstrassSigma (a * w + b)) z :=
    (L.differentiable_weierstrassSigma.comp (by fun_prop : Differentiable ℂ fun w ↦ a * w + b))
      |>.analyticAt z
  have hnum : AnalyticAt ℂ
      (fun w ↦ cexp (L.quasiPeriod l * w) * L.weierstrassSigma (N * w - l / N)) z :=
    (analyticAt_cexp.comp (by fun_prop)).mul (by simpa [sub_eq_add_neg] using hσ N (-(l / N)))
  exact hnum.meromorphicAt.div (by simpa using (hσ N 0).meromorphicAt)

/-- **The Weil function is an elliptic function** for `Λ`. -/
theorem isEllipticFunction_weilFunction (N : ℕ) (l : L.lattice) :
    L.IsEllipticFunction (L.weilFunction N l) :=
  ⟨L.meromorphic_weilFunction N l, fun m hm z ↦ L.weilFunction_add_coe N l ⟨m, hm⟩ z⟩

/-! ### The divisor -/

open scoped Classical in
/-- **The order of the Weil function** at `z` is `1` if `N z ≡ l / N` and `-1` if `N z ≡ 0`
modulo `Λ`, and `0` otherwise; when `l / N ∈ Λ` the two cases cancel. -/
theorem meromorphicOrderAt_weilFunction (N : ℕ) [NeZero N] (l : L.lattice) (z : ℂ) :
    meromorphicOrderAt (L.weilFunction N l) z =
      ((if N * z - l / N ∈ L.lattice then 1 else 0) -
        (if N * z ∈ L.lattice then 1 else 0) : ℤ) := by
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have hσ (b : ℂ) : AnalyticAt ℂ (fun w ↦ L.weierstrassSigma (N * w + b)) z :=
    (L.differentiable_weierstrassSigma.comp (by fun_prop : Differentiable ℂ fun w ↦ N * w + b))
      |>.analyticAt z
  -- `σ(N w + b)` vanishes at `z` exactly when `N z + b ∈ Λ`, and then simply.
  have hord (b : ℂ) : analyticOrderAt (fun w ↦ L.weierstrassSigma (N * w + b)) z =
      if N * z + b ∈ L.lattice then 1 else 0 := by
    have hd : HasDerivAt (fun w : ℂ ↦ N * w + b) N z := by
      simpa using ((hasDerivAt_id z).const_mul (N : ℂ)).add_const b
    have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := L.weierstrassSigma)
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ N * w + b) z) (by rwa [hd.deriv])
    rw [Function.comp_def] at hcomp
    rw [hcomp]
    split_ifs with h
    · exact L.analyticOrderAt_weierstrassSigma_coe ⟨_, h⟩
    · exact (L.differentiable_weierstrassSigma.analyticAt _).analyticOrderAt_eq_zero.mpr
        (L.weierstrassSigma_ne_zero h)
  have hexp : AnalyticAt ℂ (fun w ↦ cexp (L.quasiPeriod l * w)) z :=
    analyticAt_cexp.comp (by fun_prop)
  have hfun : L.weilFunction N l = (fun w ↦ cexp (L.quasiPeriod l * w)) *
      (fun w ↦ L.weierstrassSigma (N * w + -(l / N))) *
        (fun w ↦ L.weierstrassSigma (N * w + 0))⁻¹ := by
    ext w
    simp [weilFunction_def, div_eq_mul_inv, sub_eq_add_neg]
  rw [hfun, meromorphicOrderAt_mul ((hexp.mul (hσ _)).meromorphicAt) (hσ 0).meromorphicAt.inv,
    meromorphicOrderAt_mul hexp.meromorphicAt (hσ _).meromorphicAt, meromorphicOrderAt_inv,
    hexp.meromorphicOrderAt_eq, (hσ _).meromorphicOrderAt_eq, (hσ 0).meromorphicOrderAt_eq,
    hexp.analyticOrderAt_eq_zero.mpr (exp_ne_zero _),
    hord, hord, add_zero]
  simp only [← sub_eq_add_neg]
  split_ifs <;> simp

open scoped Classical in
/-- **The divisor of the Weil function** is `[N]^*(l / N) - [N]^*(0)`: its value at `z` is the
indicator of `N z ≡ l / N` minus the indicator of `N z ≡ 0` modulo `Λ`. -/
theorem divisor_weilFunction (N : ℕ) [NeZero N] (l : L.lattice) (z : ℂ) :
    MeromorphicOn.divisor (L.weilFunction N l) Set.univ z =
      (if N * z - l / N ∈ L.lattice then 1 else 0) - (if N * z ∈ L.lattice then 1 else 0) := by
  rw [MeromorphicOn.divisor_apply (fun w _ ↦ L.meromorphic_weilFunction N l w) (Set.mem_univ z),
    L.meromorphicOrderAt_weilFunction N l z, WithTop.untop₀_coe]

/-! ### The multiplier in coordinates -/

/-- **The Weil pairing multiplier in coordinates**, positive orientation: if `Im(ω₂ / ω₁) > 0`,
`m = a ω₁ + b ω₂` and `l = c ω₁ + d ω₂`, then translating the Weil function of `l / N` by `m / N`
multiplies it by `exp(-2π i (a d - b c) / N)`. -/
theorem weilFunction_add_div_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) (N : ℕ) (l m : L.lattice)
    {a b c d : ℤ} (hm : a * L.ω₁ + b * L.ω₂ = m) (hl : c * L.ω₁ + d * L.ω₂ = l) (z : ℂ) :
    L.weilFunction N l (z + m / N) =
      cexp (-(2 * π * I * (a * d - b * c) / N)) * L.weilFunction N l z := by
  rw [L.weilFunction_add_div, L.quasiPeriod_mul_sub_quasiPeriod_mul l m hl hm,
    L.quasiPeriod_legendre h]
  congr 2
  ring

/-- **The Weil pairing multiplier in coordinates**, negative orientation: if `Im(ω₂ / ω₁) < 0`,
`m = a ω₁ + b ω₂` and `l = c ω₁ + d ω₂`, then translating the Weil function of `l / N` by `m / N`
multiplies it by `exp(2π i (a d - b c) / N)`. -/
theorem weilFunction_add_div_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) (N : ℕ) (l m : L.lattice)
    {a b c d : ℤ} (hm : a * L.ω₁ + b * L.ω₂ = m) (hl : c * L.ω₁ + d * L.ω₂ = l) (z : ℂ) :
    L.weilFunction N l (z + m / N) =
      cexp (2 * π * I * (a * d - b * c) / N) * L.weilFunction N l z := by
  rw [L.weilFunction_add_div, L.quasiPeriod_mul_sub_quasiPeriod_mul l m hl hm,
    L.quasiPeriod_legendre_of_im_neg h]
  congr 2
  ring

end PeriodPair

namespace UpperHalfPlane

open PeriodPair

variable (τ : ℍ)

/-- **The Weil pairing multiplier on `ℤ τ + ℤ`**: for the frame `(τ, 1)`, translating the Weil
function of `(c τ + d) / N` by `(a τ + b) / N` multiplies it by `exp(2π i (a d - b c) / N)`. -/
theorem weilFunction_periodPair_add_div (N : ℕ) (l m : τ.periodPair.lattice) {a b c d : ℤ}
    (hm : a * (τ : ℂ) + b = m) (hl : c * (τ : ℂ) + d = l) (z : ℂ) :
    τ.periodPair.weilFunction N l (z + m / N) =
      cexp (2 * π * I * (a * d - b * c) / N) * τ.periodPair.weilFunction N l z := by
  have h : (τ.periodPair.ω₂ / τ.periodPair.ω₁).im < 0 := by
    rw [periodPair_ω₁, periodPair_ω₂, one_div, inv_im, neg_div, neg_neg_iff_pos]
    exact div_pos τ.im_pos (Complex.normSq_pos.mpr τ.ne_zero)
  exact τ.periodPair.weilFunction_add_div_of_im_neg h N l m
    (by rwa [periodPair_ω₁, periodPair_ω₂, mul_one])
    (by rwa [periodPair_ω₁, periodPair_ω₂, mul_one]) z

/-- **The standard frame has pairing `ζ_N`**: on `ℤ τ + ℤ`, translating the Weil function of
`1 / N` by `τ / N` multiplies it by `exp(2π i / N)`. -/
theorem weilFunction_periodPair_one_add_div (N : ℕ) {l : τ.periodPair.lattice} (hl : (l : ℂ) = 1)
    (z : ℂ) :
    τ.periodPair.weilFunction N l (z + τ / N) =
      cexp (2 * π * I / N) * τ.periodPair.weilFunction N l z := by
  have := τ.weilFunction_periodPair_add_div N l ⟨τ, by simpa using τ.periodPair.ω₁_mem_lattice⟩
    (a := 1) (b := 0) (c := 0) (d := 1) (by simp) (by simp [hl]) z
  simpa using this

/-- **The reversed standard frame has pairing `ζ_N⁻¹`**: on `ℤ τ + ℤ`, translating the Weil
function of `τ / N` by `1 / N` multiplies it by `exp(-2π i / N)`. -/
theorem weilFunction_periodPair_coe_add_one_div (N : ℕ) {l : τ.periodPair.lattice}
    (hl : (l : ℂ) = τ) (z : ℂ) :
    τ.periodPair.weilFunction N l (z + 1 / N) =
      cexp (-(2 * π * I / N)) * τ.periodPair.weilFunction N l z := by
  have := τ.weilFunction_periodPair_add_div N l ⟨1, by simpa using τ.periodPair.ω₂_mem_lattice⟩
    (a := 0) (b := 1) (c := 1) (d := 0) (by simp) (by simp [hl]) z
  simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_sub] at this
  rw [this]
  congr 2
  ring

end UpperHalfPlane
