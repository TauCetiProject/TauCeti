/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma.Basic
public import Mathlib.Analysis.Meromorphic.Divisor

/-!
# The Weil pairing functions of a complex torus

Let `Λ` be the lattice of a period pair `L`, `N` a positive integer and `l ∈ Λ`, so that
`t = l / N` is an `N`-torsion point of `ℂ / Λ`. The **Weil pairing function** of the
representative `l` is

  `g(z) = exp(η(l) z) σ(N z - t) / σ(N z)`

(`PeriodPair.weilPairingFunction`), with `σ` the Weierstrass sigma function and `η` the
quasi-period map.
It depends on `l`, not only on `t`: replacing `l` by `l + N m` with `m ∈ Λ` multiplies it by a
nonzero constant, so the torsion point `t` determines it only up to a nonzero scalar, and its
translation multipliers below do not depend on the choice of `l`.
It is an elliptic function for `Λ` (`PeriodPair.isEllipticFunction_weilPairingFunction`) whose
divisor is `[N]^*(t) - [N]^*(0)` (`PeriodPair.divisor_weilPairingFunction`): if `t ∉ Λ`, it has a
simple zero at each `z` with `N z ≡ t` and a simple pole at each `z` with `N z ≡ 0` modulo `Λ`,
while if `t ∈ Λ` the two cancel and its order is `0` everywhere. So it is an analytic model of the
function `g_T` in the divisor definition `e_N(S, T) = τ_S^* g_T / g_T` of the Weil pairing
(Silverman III.8), for `T = t`.

Translating by the `N`-torsion point `s = m / N` multiplies `g` by a constant
(`PeriodPair.weilPairingFunction_add_div`):

  `g(z + m / N) = exp((η(l) m - η(m) l) / N) g(z)`.

The exponent is computed by Legendre's relation. In the coordinates `l = c ω₁ + d ω₂` and
`m = a ω₁ + b ω₂` the numerator is `-(a d - b c) (η(ω₁) ω₂ - η(ω₂) ω₁)`
(`PeriodPair.quasiPeriod_mul_sub_quasiPeriod_mul` in `Weierstrass/Legendre.lean`), so for
`Im(ω₂ / ω₁) > 0` the multiplier is `exp(-2π i (a d - b c) / N)`
(`PeriodPair.weilPairingFunction_add_div_of_im_pos`), and the opposite orientation inverts it. For
`m ∈ N Λ`, that is for translation by a lattice vector, the multiplier is `1`, which is how `g` is
`Λ`-periodic. On the lattice `ℤ τ + ℤ` of a point of the upper half-plane, translating the Weil
pairing function of `1 / N` by `τ / N` multiplies it by `ζ_N = exp(2π i / N)`, and translating
that of `τ / N` by `1 / N` multiplies it by `ζ_N⁻¹`
(`UpperHalfPlane.weilPairingFunction_periodPair_add_coe_div_of_coe_eq_one`,
`UpperHalfPlane.weilPairingFunction_periodPair_add_one_div_of_coe_eq_coe`).

## Main definitions

* `PeriodPair.weilPairingFunction`: the Weil pairing function
  `exp(η(l) z) σ(N z - l / N) / σ(N z)`.

## Main results

* `PeriodPair.weilPairingFunction_add_div`: the multiplier of `g` under translation by `m / N`.
* `PeriodPair.weilPairingFunction_add_coe`, `PeriodPair.isEllipticFunction_weilPairingFunction`:
  `g` is elliptic for `Λ`.
* `PeriodPair.meromorphicOrderAt_weilPairingFunction`, `PeriodPair.divisor_weilPairingFunction`:
  the divisor of `g` is `[N]^*(l / N) - [N]^*(0)`.
* `PeriodPair.weilPairingFunction_add_div_of_im_pos`,
  `PeriodPair.weilPairingFunction_add_div_of_im_neg`: the multiplier in the coordinates of the
  periods, `exp(∓2π i (a d - b c) / N)`.
* `UpperHalfPlane.weilPairingFunction_periodPair_add_div`: the multiplier on `ℤ τ + ℤ` for the
  frame `(τ, 1)`, `exp(2π i (a d - b c) / N)`.
* `UpperHalfPlane.weilPairingFunction_periodPair_add_coe_div_of_coe_eq_one`,
  `UpperHalfPlane.weilPairingFunction_periodPair_add_one_div_of_coe_eq_coe`: the standard frame
  values `ζ_N` and `ζ_N⁻¹`.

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

/-! ### The Weil pairing function -/

/-- The **Weil pairing function** `g(z) = exp(η(l) z) σ(N z - l / N) / σ(N z)` of the
representative `l ∈ Λ` of the `N`-torsion point `l / N` of `ℂ / Λ`; that point determines it only up
to a nonzero scalar. It is elliptic, with divisor `[N]^*(l / N) - [N]^*(0)`
(`PeriodPair.divisor_weilPairingFunction`), and translation by an `N`-torsion point multiplies it
by the constant of `PeriodPair.weilPairingFunction_add_div`. Where `σ(N z) = 0` its value is `0`
by the convention `x / 0 = 0`; these points are poles unless `l / N ∈ Λ`. -/
noncomputable def weilPairingFunction (N : ℕ) (l : L.lattice) (z : ℂ) : ℂ :=
  cexp (L.quasiPeriod l * z) * L.weierstrassSigma (N * z - l / N) / L.weierstrassSigma (N * z)

theorem weilPairingFunction_def (N : ℕ) (l : L.lattice) (z : ℂ) :
    L.weilPairingFunction N l z =
      cexp (L.quasiPeriod l * z) * L.weierstrassSigma (N * z - l / N) /
        L.weierstrassSigma (N * z) :=
  (rfl)

/-- For `N = 0` the Weil pairing function is identically `0`, as `σ(0) = 0`. -/
@[simp]
theorem weilPairingFunction_zero (l : L.lattice) : L.weilPairingFunction 0 l = 0 := by
  ext z
  simp [weilPairingFunction_def]

/-- **Translation of the Weil pairing function by an `N`-torsion point**: for `l, m ∈ Λ`,
`g(z + m / N) = exp((η(l) m - η(m) l) / N) g(z)`, where `g` is the Weil pairing function of
`l / N`. The multiplier is the quotient `τ_S^* g_T / g_T` of the divisor definition of the Weil
pairing `e_N(S, T)`, for `S = m / N` and `T = l / N`, computed with the analytic `g_T`. -/
theorem weilPairingFunction_add_div (N : ℕ) (l m : L.lattice) (z : ℂ) :
    L.weilPairingFunction N l (z + m / N) =
      cexp ((L.quasiPeriod l * m - L.quasiPeriod m * l) / N) * L.weilPairingFunction N l z := by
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
  rw [weilPairingFunction_def, weilPairingFunction_def, h₁, h₂, hσ, hσ]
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

/-- **The Weil pairing function is `Λ`-periodic**: `g(z + m) = g(z)` for `m ∈ Λ`. -/
@[simp]
theorem weilPairingFunction_add_coe (N : ℕ) (l m : L.lattice) (z : ℂ) :
    L.weilPairingFunction N l (z + m) = L.weilPairingFunction N l z := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  -- Translate by the `N`-torsion point `N m / N`: the multiplier `exp(η(l) m - η(m) l)` is `1`.
  have h := L.weilPairingFunction_add_div N l (N • m) z
  have hNm : ((N • m : L.lattice) : ℂ) = N * m := by simp
  rw [hNm, mul_div_cancel_left₀ _ hN', map_nsmul, nsmul_eq_mul,
    show (L.quasiPeriod l * (N * m) - N * L.quasiPeriod m * l) / N =
      L.quasiPeriod l * m - L.quasiPeriod m * l by field_simp,
    L.exp_quasiPeriod_mul_sub_quasiPeriod_mul, one_mul] at h
  exact h

/-- The Weil pairing function is meromorphic on `ℂ`. -/
theorem meromorphic_weilPairingFunction (N : ℕ) (l : L.lattice) :
    Meromorphic (L.weilPairingFunction N l) := by
  intro z
  have hnum : AnalyticAt ℂ
      (fun w ↦ cexp (L.quasiPeriod l * w) * L.weierstrassSigma (N * w - l / N)) z :=
    (analyticAt_cexp.comp (by fun_prop)).mul
      (by simpa [sub_eq_add_neg] using L.analyticAt_weierstrassSigma_mul_add N (-(l / N)) z)
  exact hnum.meromorphicAt.div
    (by simpa using (L.analyticAt_weierstrassSigma_mul_add N 0 z).meromorphicAt)

/-- **The Weil pairing function is an elliptic function** for `Λ`. -/
theorem isEllipticFunction_weilPairingFunction (N : ℕ) (l : L.lattice) :
    L.IsEllipticFunction (L.weilPairingFunction N l) :=
  ⟨L.meromorphic_weilPairingFunction N l, fun m hm z ↦ L.weilPairingFunction_add_coe N l ⟨m, hm⟩ z⟩

/-! ### The divisor -/

open scoped Classical in
/-- **The order of the Weil pairing function** at `z` is `1` if `N z ≡ l / N` and `-1` if
`N z ≡ 0` modulo `Λ`, and `0` otherwise; when `l / N ∈ Λ` the two cases cancel. -/
theorem meromorphicOrderAt_weilPairingFunction (N : ℕ) [NeZero N] (l : L.lattice) (z : ℂ) :
    meromorphicOrderAt (L.weilPairingFunction N l) z =
      ((if N * z - l / N ∈ L.lattice then 1 else 0) -
        (if N * z ∈ L.lattice then 1 else 0) : ℤ) := by
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have hexp : AnalyticAt ℂ (fun w ↦ cexp (L.quasiPeriod l * w)) z :=
    analyticAt_cexp.comp (by fun_prop)
  -- The numerator `σ(N w - l / N)` and the denominator `σ(N w)`, with their orders at `z`.
  have hnum : AnalyticAt ℂ (fun w ↦ L.weierstrassSigma (N * w - l / N)) z := by
    simpa [sub_eq_add_neg] using L.analyticAt_weierstrassSigma_mul_add N (-(l / N)) z
  have hden : AnalyticAt ℂ (fun w ↦ L.weierstrassSigma (N * w)) z := by
    simpa using L.analyticAt_weierstrassSigma_mul_add N 0 z
  have hordnum : analyticOrderAt (fun w ↦ L.weierstrassSigma (N * w - l / N)) z =
      if N * z - l / N ∈ L.lattice then 1 else 0 := by
    simpa [sub_eq_add_neg] using L.analyticOrderAt_weierstrassSigma_mul_add hN (-(l / N)) z
  have hordden : analyticOrderAt (fun w ↦ L.weierstrassSigma (N * w)) z =
      if N * z ∈ L.lattice then 1 else 0 := by
    simpa using L.analyticOrderAt_weierstrassSigma_mul_add hN 0 z
  have hfun : L.weilPairingFunction N l = (fun w ↦ cexp (L.quasiPeriod l * w)) *
      (fun w ↦ L.weierstrassSigma (N * w - l / N)) * (fun w ↦ L.weierstrassSigma (N * w))⁻¹ := by
    ext w
    simp [weilPairingFunction_def, div_eq_mul_inv]
  rw [hfun, meromorphicOrderAt_mul (hexp.mul hnum).meromorphicAt hden.meromorphicAt.inv,
    meromorphicOrderAt_mul hexp.meromorphicAt hnum.meromorphicAt, meromorphicOrderAt_inv]
  simp only [hexp.meromorphicOrderAt_eq, hnum.meromorphicOrderAt_eq, hden.meromorphicOrderAt_eq,
    hexp.analyticOrderAt_eq_zero.mpr (exp_ne_zero _), hordnum, hordden]
  split_ifs <;> simp

open scoped Classical in
/-- **The divisor of the Weil pairing function** is `[N]^*(l / N) - [N]^*(0)`: its value at `z` is
the indicator of `N z ≡ l / N` minus the indicator of `N z ≡ 0` modulo `Λ`. -/
theorem divisor_weilPairingFunction (N : ℕ) [NeZero N] (l : L.lattice) (z : ℂ) :
    MeromorphicOn.divisor (L.weilPairingFunction N l) Set.univ z =
      (if N * z - l / N ∈ L.lattice then 1 else 0) - (if N * z ∈ L.lattice then 1 else 0) := by
  rw [MeromorphicOn.divisor_apply (fun w _ ↦ L.meromorphic_weilPairingFunction N l w)
      (Set.mem_univ z),
    L.meromorphicOrderAt_weilPairingFunction N l z, WithTop.untop₀_coe]

/-! ### The multiplier in coordinates -/

/-- **The Weil pairing multiplier in coordinates**, positive orientation: if `Im(ω₂ / ω₁) > 0`,
`m = a ω₁ + b ω₂` and `l = c ω₁ + d ω₂`, then translating the Weil pairing function of `l / N`
by `m / N` multiplies it by `exp(-2π i (a d - b c) / N)`. -/
theorem weilPairingFunction_add_div_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) (N : ℕ)
    (l m : L.lattice) {a b c d : ℤ} (hm : a * L.ω₁ + b * L.ω₂ = m) (hl : c * L.ω₁ + d * L.ω₂ = l)
    (z : ℂ) :
    L.weilPairingFunction N l (z + m / N) =
      cexp (-(2 * π * I * (a * d - b * c) / N)) * L.weilPairingFunction N l z := by
  rw [L.weilPairingFunction_add_div, L.quasiPeriod_mul_sub_quasiPeriod_mul l m hl hm,
    L.quasiPeriod_legendre h]
  congr 2
  ring

/-- **The Weil pairing multiplier in coordinates**, negative orientation: if `Im(ω₂ / ω₁) < 0`,
`m = a ω₁ + b ω₂` and `l = c ω₁ + d ω₂`, then translating the Weil pairing function of `l / N`
by `m / N` multiplies it by `exp(2π i (a d - b c) / N)`. -/
theorem weilPairingFunction_add_div_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) (N : ℕ)
    (l m : L.lattice) {a b c d : ℤ} (hm : a * L.ω₁ + b * L.ω₂ = m) (hl : c * L.ω₁ + d * L.ω₂ = l)
    (z : ℂ) :
    L.weilPairingFunction N l (z + m / N) =
      cexp (2 * π * I * (a * d - b * c) / N) * L.weilPairingFunction N l z := by
  rw [L.weilPairingFunction_add_div, L.quasiPeriod_mul_sub_quasiPeriod_mul l m hl hm,
    L.quasiPeriod_legendre_of_im_neg h]
  congr 2
  ring

end PeriodPair

namespace UpperHalfPlane

open PeriodPair

variable (τ : ℍ)

/-- **The Weil pairing multiplier on `ℤ τ + ℤ`**: for the frame `(τ, 1)`, translating the Weil
pairing function of `(c τ + d) / N` by `(a τ + b) / N` multiplies it by
`exp(2π i (a d - b c) / N)`. -/
theorem weilPairingFunction_periodPair_add_div (N : ℕ) (l m : τ.periodPair.lattice) {a b c d : ℤ}
    (hm : a * (τ : ℂ) + b = m) (hl : c * (τ : ℂ) + d = l) (z : ℂ) :
    τ.periodPair.weilPairingFunction N l (z + m / N) =
      cexp (2 * π * I * (a * d - b * c) / N) * τ.periodPair.weilPairingFunction N l z := by
  have h : (τ.periodPair.ω₂ / τ.periodPair.ω₁).im < 0 := by
    have := τ.im_inv_neg_coe_pos
    rw [inv_neg, neg_im, neg_pos] at this
    rwa [periodPair_ω₁, periodPair_ω₂, one_div]
  exact τ.periodPair.weilPairingFunction_add_div_of_im_neg h N l m
    (by rwa [periodPair_ω₁, periodPair_ω₂, mul_one])
    (by rwa [periodPair_ω₁, periodPair_ω₂, mul_one]) z

/-- **The standard frame has pairing `ζ_N`**: on `ℤ τ + ℤ`, translating the Weil pairing function
of `1 / N` by `τ / N` multiplies it by `exp(2π i / N)`. -/
theorem weilPairingFunction_periodPair_add_coe_div_of_coe_eq_one (N : ℕ) {l : τ.periodPair.lattice}
    (hl : (l : ℂ) = 1) (z : ℂ) :
    τ.periodPair.weilPairingFunction N l (z + τ / N) =
      cexp (2 * π * I / N) * τ.periodPair.weilPairingFunction N l z := by
  have := τ.weilPairingFunction_periodPair_add_div N l
    ⟨τ, by simpa using τ.periodPair.ω₁_mem_lattice⟩
    (a := 1) (b := 0) (c := 0) (d := 1) (by simp) (by simp [hl]) z
  simpa using this

/-- **The reversed standard frame has pairing `ζ_N⁻¹`**: on `ℤ τ + ℤ`, translating the Weil
pairing function of `τ / N` by `1 / N` multiplies it by `exp(-2π i / N)`. -/
theorem weilPairingFunction_periodPair_add_one_div_of_coe_eq_coe (N : ℕ) {l : τ.periodPair.lattice}
    (hl : (l : ℂ) = τ) (z : ℂ) :
    τ.periodPair.weilPairingFunction N l (z + 1 / N) =
      cexp (-(2 * π * I / N)) * τ.periodPair.weilPairingFunction N l z := by
  have := τ.weilPairingFunction_periodPair_add_div N l
    ⟨1, by simpa using τ.periodPair.ω₂_mem_lattice⟩
    (a := 0) (b := 1) (c := 1) (d := 0) (by simp) (by simp [hl]) z
  simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_sub] at this
  rw [this]
  congr 2
  ring

end UpperHalfPlane
