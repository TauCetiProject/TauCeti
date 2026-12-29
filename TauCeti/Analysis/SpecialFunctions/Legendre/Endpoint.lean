/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Legendre.IntegerOrder

/-!
# Legendre functions of the first kind at the singular point `1`

The leading behaviour at `1` of the Ferrers function `ferrersP ν μ` and of the associated Legendre
function `associatedLegendreP ν μ` (DLMF 14.8.1, 14.8.2, 14.8.7, 14.8.8). If the order `μ` is not a
positive integer, then

`ferrersP ν μ x ∼ Γ(1 - μ)⁻¹ (2 / (1 - x))^{μ/2}` as `x → 1⁻`,
`associatedLegendreP ν μ x ∼ Γ(1 - μ)⁻¹ (2 / (x - 1))^{μ/2}` as `x → 1⁺`.

If the order is `m : ℕ`, then

`ferrersP ν m x ∼ (-1)^m (ν - m + 1)_{2m} / m! ((1 - x) / 2)^{m/2}` as `x → 1⁻`,
`associatedLegendreP ν m x ∼ (ν - m + 1)_{2m} / m! ((x - 1) / 2)^{m/2}` as `x → 1⁺`,

where `(a)_k` is the Pochhammer polynomial `a (a + 1) ⋯ (a + k - 1)` (`ascPochhammer`). For integer
order there is no restriction on the degree `ν`: if `(ν - m + 1)_{2m} = 0`, that is if
`ν ∈ {m - 1, m - 2, …, -m}`, then the function of order `m` vanishes near `1` in its domain, and the
equivalence with `0` says so. Each result is proved for the complex variable, as `z → 1` with
`1 - z`, respectively `z - 1`, in the slit plane, and then restricted to the real axis.

## Main results

* `Complex.ferrersP_isEquivalent_nhdsWithin_one`, `Complex.ferrersP_isEquivalent_one`: the Ferrers
  function for `μ ∉ {1, 2, …}`, as `z → 1` with `1 - z ∈ slitPlane` and as `x → 1⁻`.
* `Complex.ferrersP_natCast_isEquivalent_nhdsWithin_one`,
  `Complex.ferrersP_natCast_isEquivalent_one`: the same at order `m : ℕ`.
* `Complex.associatedLegendreP_isEquivalent_nhdsWithin_one`,
  `Complex.associatedLegendreP_isEquivalent_one`: the associated Legendre function for
  `μ ∉ {1, 2, …}`, as `z → 1` with `z - 1 ∈ slitPlane` and as `x → 1⁺`.
* `Complex.associatedLegendreP_natCast_isEquivalent_nhdsWithin_one`,
  `Complex.associatedLegendreP_natCast_isEquivalent_one`: the same at order `m : ℕ`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5,
  (12.08)–(12.09), p. 171.
* NIST *Digital Library of Mathematical Functions*, 14.8.1, 14.8.2, 14.8.7 and 14.8.8,
  <https://dlmf.nist.gov/14.8>.
-/

public section

open Filter Asymptotics Set
open scoped Topology Nat

namespace Complex

/-! ### The two common steps -/

/-- The factor `(1 + z)^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)` shared by both functions, multiplied
by the principal power `(w z)^{-μ/2}` of a function `w` with values in the slit plane, is equivalent
to `Γ(1 - μ)⁻¹ (2 / w z)^{μ/2}` as `z → 1`. For `w z = 1 - z` the product is the Ferrers function,
for `w z = z - 1` the associated Legendre function. -/
private theorem isEquivalent_one_add_cpow_mul_regularizedGaussHypergeometric_mul_cpow (ν : ℂ)
    {μ : ℂ} (hμ : ∀ n : ℕ, μ ≠ n + 1) {l : Filter ℂ} (hl : l ≤ 𝓝 1) {w : ℂ → ℂ}
    (hw : ∀ᶠ z in l, w z ∈ slitPlane) :
    (fun z => (1 + z) ^ (μ / 2) *
        regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) * w z ^ (-(μ / 2))) ~[l]
      fun z => (Gamma (1 - μ))⁻¹ * (2 / w z) ^ (μ / 2) := by
  have hΓ : Gamma (1 - μ) ≠ 0 := Gamma_ne_zero fun n h => hμ n (by linear_combination -h)
  have h2 : (1 : ℂ) + 1 ∈ slitPlane := by norm_num [mem_slitPlane_iff]
  have hF : ContinuousAt (fun z : ℂ =>
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2)) 1 :=
    ((analyticOnNhd_regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ)) ((1 - 1) / 2)
      (one_sub_one_sub_div_two_mem_slitPlane_iff.2 h2)).continuousAt.comp
      (f := fun z : ℂ => (1 - z) / 2) (by fun_prop)
  have hcpow : ContinuousAt (fun z : ℂ => (1 + z) ^ (μ / 2)) 1 :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const h2
  -- the first two factors tend to a nonzero limit, their value at `1`
  have hlim : Tendsto (fun z : ℂ => (1 + z) ^ (μ / 2) *
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2)) (𝓝 1)
      (𝓝 (2 ^ (μ / 2) * (Gamma (1 - μ))⁻¹)) := by
    simpa only [sub_self, zero_div, regularizedGaussHypergeometric_zero, one_add_one_eq_two]
      using hcpow.tendsto.mul hF.tendsto
  refine ((((isEquivalent_const_iff_tendsto (mul_ne_zero (by simp [cpow_eq_zero_iff])
    (inv_ne_zero hΓ))).2 hlim).mono hl).mul
      (IsEquivalent.refl (u := fun z => w z ^ (-(μ / 2))))).congr_right ?_
  filter_upwards [hw] with z hz
  rw [Pi.mul_apply, Function.const_apply, div_eq_mul_inv 2, ← ofReal_ofNat,
    ofReal_mul_cpow zero_le_two, inv_cpow _ _ (slitPlane_arg_ne_pi hz), ← cpow_neg]
  ring

/-- From the order `-m` to the order `m`: if `g z ∼ Γ(1 + m)⁻¹ (2 / w z)^{-m/2}`, where `w` has
values in the slit plane, then `C g z ∼ C / m! (w z / 2)^{m/2}`, for every constant `C`. The
hypothesis on `g` may use that the order `-m` is not a positive integer. -/
private theorem isEquivalent_natCast_order_of_neg {m : ℕ} {l : Filter ℂ} {w g f : ℂ → ℂ} {C : ℂ}
    (hg : (∀ n : ℕ, -(m : ℂ) ≠ n + 1) →
      g ~[l] fun z => (Gamma (1 - -(m : ℂ)))⁻¹ * (2 / w z) ^ (-(m : ℂ) / 2))
    (hw : ∀ᶠ z in l, w z ∈ slitPlane) (hf : ∀ z, C * g z = f z) :
    f ~[l] fun z => C / m ! * (w z / 2) ^ ((m : ℂ) / 2) := by
  have hm (n : ℕ) : -(m : ℂ) ≠ n + 1 := fun h =>
    Nat.cast_add_one_ne_zero (R := ℂ) (m + n) (by push_cast; linear_combination -h)
  refine ((IsEquivalent.refl (u := fun _ => C)).mul (hg hm)).congr_left (.of_forall hf)
    |>.congr_right ?_
  filter_upwards [hw] with z hz
  have hz' : (w z / 2).arg ≠ Real.pi :=
    slitPlane_arg_ne_pi (by simpa [mem_slitPlane_iff] using hz)
  rw [Pi.mul_apply, sub_neg_eq_add, add_comm, Gamma_nat_eq_factorial, neg_div, cpow_neg,
    ← inv_div (w z) 2, inv_cpow _ _ hz', inv_inv, div_eq_mul_inv C, mul_assoc]

/-- As `x → 1⁻` along the real axis, `x → 1` in `ℂ` with `1 - x` in the slit plane. -/
private theorem tendsto_ofReal_nhdsLT_one :
    Tendsto ((↑) : ℝ → ℂ) (𝓝[<] 1) (𝓝[{z | 1 - z ∈ slitPlane}] 1) := by
  refine (continuous_ofReal.tendsto' 1 1 ofReal_one).inf (tendsto_principal_principal.2 ?_)
  exact fun x hx => by simpa [← ofReal_one, ← ofReal_sub] using hx

/-- As `x → 1⁺` along the real axis, `x → 1` in `ℂ` with `x - 1` in the slit plane. -/
private theorem tendsto_ofReal_nhdsGT_one :
    Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 1) (𝓝[{z | z - 1 ∈ slitPlane}] 1) := by
  refine (continuous_ofReal.tendsto' 1 1 ofReal_one).inf (tendsto_principal_principal.2 ?_)
  exact fun x hx => by simpa [← ofReal_one, ← ofReal_sub] using hx

/-! ### The Ferrers function -/

/-- **DLMF 14.8.1** in the complex variable: if the order `μ` is not a positive integer, then
`ferrersP ν μ z ∼ Γ(1 - μ)⁻¹ (2 / (1 - z))^{μ/2}` as `z → 1` with `1 - z` in the slit plane, that is
off the cut `[1, ∞)`. -/
theorem ferrersP_isEquivalent_nhdsWithin_one (ν : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, μ ≠ n + 1) :
    ferrersP ν μ ~[𝓝[{z | 1 - z ∈ slitPlane}] 1]
      fun z => (Gamma (1 - μ))⁻¹ * (2 / (1 - z)) ^ (μ / 2) := by
  refine (isEquivalent_one_add_cpow_mul_regularizedGaussHypergeometric_mul_cpow ν hμ
    nhdsWithin_le_nhds (w := fun z => 1 - z) self_mem_nhdsWithin).congr_left ?_
  have h2 : ∀ᶠ z : ℂ in 𝓝 1, 1 + z ∈ slitPlane :=
    (continuous_const_add 1).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds (by norm_num [mem_slitPlane_iff]))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with z hz₁ hz₂
  rw [ferrersP_def, one_add_div_one_sub_cpow hz₁ hz₂, mul_right_comm]

/-- **DLMF 14.8.1**: if the order `μ` is not a positive integer, then
`ferrersP ν μ x ∼ Γ(1 - μ)⁻¹ (2 / (1 - x))^{μ/2}` as `x → 1⁻` along the real axis. -/
theorem ferrersP_isEquivalent_one (ν : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, μ ≠ n + 1) :
    (fun x : ℝ => ferrersP ν μ x) ~[𝓝[<] 1]
      fun x : ℝ => (Gamma (1 - μ))⁻¹ * ((2 / (1 - x) : ℝ) : ℂ) ^ (μ / 2) := by
  simpa [Function.comp_def] using
    (ferrersP_isEquivalent_nhdsWithin_one ν hμ).comp_tendsto tendsto_ofReal_nhdsLT_one

/-- **DLMF 14.8.2** in the complex variable: at order `m : ℕ`,
`ferrersP ν m z ∼ (-1)^m (ν - m + 1)_{2m} / m! ((1 - z) / 2)^{m/2}` as `z → 1` with `1 - z` in the
slit plane, for every degree `ν`. If `ν ∈ {m - 1, m - 2, …, -m}`, then the right-hand side is `0`,
and the statement says that `ferrersP ν m` vanishes near `1` off the cut `[1, ∞)`. -/
theorem ferrersP_natCast_isEquivalent_nhdsWithin_one (ν : ℂ) (m : ℕ) :
    ferrersP ν m ~[𝓝[{z | 1 - z ∈ slitPlane}] 1]
      fun z => (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) / m ! *
        ((1 - z) / 2) ^ ((m : ℂ) / 2) := by
  refine isEquivalent_natCast_order_of_neg (ferrersP_isEquivalent_nhdsWithin_one ν)
    (w := fun z => 1 - z) self_mem_nhdsWithin fun z => ?_
  rw [mul_assoc, ferrersP_neg_nat_order, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

/-- **DLMF 14.8.2**: at order `m : ℕ`,
`ferrersP ν m x ∼ (-1)^m (ν - m + 1)_{2m} / m! ((1 - x) / 2)^{m/2}` as `x → 1⁻` along the real axis,
for every degree `ν`. If `ν ∈ {m - 1, m - 2, …, -m}`, then the right-hand side is `0`, and the
statement says that `ferrersP ν m` vanishes on an interval `(1 - ε, 1)`. -/
theorem ferrersP_natCast_isEquivalent_one (ν : ℂ) (m : ℕ) :
    (fun x : ℝ => ferrersP ν m x) ~[𝓝[<] 1]
      fun x : ℝ => (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) / m ! *
        (((1 - x) / 2 : ℝ) : ℂ) ^ ((m : ℂ) / 2) := by
  simpa [Function.comp_def] using
    (ferrersP_natCast_isEquivalent_nhdsWithin_one ν m).comp_tendsto tendsto_ofReal_nhdsLT_one

/-! ### The associated Legendre function -/

/-- **DLMF 14.8.7** in the complex variable: if the order `μ` is not a positive integer, then
`associatedLegendreP ν μ z ∼ Γ(1 - μ)⁻¹ (2 / (z - 1))^{μ/2}` as `z → 1` with `z - 1` in the slit
plane, that is off the cut `(-∞, 1]`. -/
theorem associatedLegendreP_isEquivalent_nhdsWithin_one (ν : ℂ) {μ : ℂ}
    (hμ : ∀ n : ℕ, μ ≠ n + 1) :
    associatedLegendreP ν μ ~[𝓝[{z | z - 1 ∈ slitPlane}] 1]
      fun z => (Gamma (1 - μ))⁻¹ * (2 / (z - 1)) ^ (μ / 2) := by
  refine (isEquivalent_one_add_cpow_mul_regularizedGaussHypergeometric_mul_cpow ν hμ
    nhdsWithin_le_nhds (w := fun z => z - 1) self_mem_nhdsWithin).congr_left ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [associatedLegendreP_def, add_one_div_sub_one_cpow hz, add_comm z 1, mul_right_comm]

/-- **DLMF 14.8.7**: if the order `μ` is not a positive integer, then
`associatedLegendreP ν μ x ∼ Γ(1 - μ)⁻¹ (2 / (x - 1))^{μ/2}` as `x → 1⁺` along the real axis. -/
theorem associatedLegendreP_isEquivalent_one (ν : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, μ ≠ n + 1) :
    (fun x : ℝ => associatedLegendreP ν μ x) ~[𝓝[>] 1]
      fun x : ℝ => (Gamma (1 - μ))⁻¹ * ((2 / (x - 1) : ℝ) : ℂ) ^ (μ / 2) := by
  simpa [Function.comp_def] using
    (associatedLegendreP_isEquivalent_nhdsWithin_one ν hμ).comp_tendsto tendsto_ofReal_nhdsGT_one

/-- **DLMF 14.8.8** in the complex variable: at order `m : ℕ`,
`associatedLegendreP ν m z ∼ (ν - m + 1)_{2m} / m! ((z - 1) / 2)^{m/2}` as `z → 1` with `z - 1` in
the slit plane, for every degree `ν`. The Pochhammer polynomial `(ν - m + 1)_{2m}` is DLMF's
`Γ(ν + m + 1) / Γ(ν - m + 1)` wherever both are defined. If `ν ∈ {m - 1, m - 2, …, -m}`, then the
right-hand side is `0`, and the statement says that `associatedLegendreP ν m` vanishes near `1` off
the cut `(-∞, 1]`. -/
theorem associatedLegendreP_natCast_isEquivalent_nhdsWithin_one (ν : ℂ) (m : ℕ) :
    associatedLegendreP ν m ~[𝓝[{z | z - 1 ∈ slitPlane}] 1]
      fun z => (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) / m ! *
        ((z - 1) / 2) ^ ((m : ℂ) / 2) := by
  exact isEquivalent_natCast_order_of_neg (associatedLegendreP_isEquivalent_nhdsWithin_one ν)
    (w := fun z => z - 1) self_mem_nhdsWithin (associatedLegendreP_neg_nat_order ν m)

/-- **DLMF 14.8.8**: at order `m : ℕ`,
`associatedLegendreP ν m x ∼ (ν - m + 1)_{2m} / m! ((x - 1) / 2)^{m/2}` as `x → 1⁺` along the real
axis, for every degree `ν`. The Pochhammer polynomial `(ν - m + 1)_{2m}` is DLMF's
`Γ(ν + m + 1) / Γ(ν - m + 1)` wherever both are defined. If `ν ∈ {m - 1, m - 2, …, -m}`, then the
right-hand side is `0`, and the statement says that `associatedLegendreP ν m` vanishes on an
interval `(1, 1 + ε)`. -/
theorem associatedLegendreP_natCast_isEquivalent_one (ν : ℂ) (m : ℕ) :
    (fun x : ℝ => associatedLegendreP ν m x) ~[𝓝[>] 1]
      fun x : ℝ => (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) / m ! *
        (((x - 1) / 2 : ℝ) : ℂ) ^ ((m : ℂ) / 2) := by
  simpa [Function.comp_def] using
    (associatedLegendreP_natCast_isEquivalent_nhdsWithin_one ν m).comp_tendsto
      tendsto_ofReal_nhdsGT_one

end Complex
