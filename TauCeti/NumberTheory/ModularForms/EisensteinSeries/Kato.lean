/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Weighted
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Weighted
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.LSeries.HurwitzZeta.Values
import TauCeti.NumberTheory.LSeries.RiemannZeta.EvenValues
import TauCeti.NumberTheory.LSeries.ZMod
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.QExpansion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Positive

/-!
# Kato's Eisenstein series in weights one, two and at least three

For a level `N`, a weight `k ≥ 3` and a torsion index `(α, β) = (a₀ / N, a₁ / N)` with
`a : Fin 2 → ZMod N`, Kato's Eisenstein series are the modular forms of level `Γ(N)`

`E^(k)_(α,β)(τ) = (-1)^k (k-1)! (2πi)^(-k) ∑'_{m,n ∈ ℤ} ((α + m) τ + (β + n))^(-k)`,

computed with any lift of `(α, β)` to `ℚ²`, and their symplectic Fourier transforms

`F^(k)_(a/N, b/N) = N^(-k) ∑_{x,y ∈ ℤ/N} E^(k)_(x/N, y/N) ζ_N^(b x - a y)`,

with `ζ_N = e^(2πi/N)`. The prime on the sum omits the vanishing denominator, which occurs only
for `(α, β) ∈ ℤ²`. The normalization `(-1)^k (k-1)! (2πi)^(-k)` gives the level-one series
`E^(k)_(0,0)` the constant term `ζ(1 - k) = -B_k / k`; for `k = 4` this is `E₄ / 120`.

These series are the building blocks of Kato's zeta modular forms, the products
`F^(k-r) E^(r)` and `E^(k-r') E^(r')`, whose periods compute the critical values of the
`L`-function of a newform. This file constructs them in weight `k ≥ 3`, where the defining
lattice sums converge absolutely, through the residue-weighted series
`TauCeti.EisensteinSeries.weightedEisensteinSeries`, and in weights one and two, and proves the
following properties in weight `k ≥ 3`.

* `E^(k)_(a/N)` is `(-1)^k (k-1)! (2πi)^(-k) N^k` times the sum of `(u τ + v)^(-k)` over the
  integer pairs `(u, v) ≡ a mod N`, and equals the sum over the rational lift displayed above.
  It depends only on `a / N ∈ (ℚ / ℤ)²`: replacing `(N, a)` by `(M N, M a)` does not change it.
* `F^(k)_(a/N)` is `(-1)^k (k-1)! (2πi)^(-k)` times the sum of
  `ζ_N^(a₁ u - a₀ v) (u τ + v)^(-k)` over all integer pairs, and the transform is inverted by
  `E^(k)_(a/N, b/N) = N^(k-2) ∑_{x,y} F^(k)_(x/N, y/N) ζ_N^(b x - a y)`.
* `SL(2, ℤ)` acts on the torsion index through the right action of rows:
  `E^(k)_a ∣[k] γ = E^(k)_(a γ)` and `F^(k)_a ∣[k] γ = F^(k)_(a γ)`.
* The distribution relations: for `A ≥ 1`, the sum of `E^(k)_(α',β')` over the `A²` solutions of
  `A α' = α`, `A β' = β` is `A^k E^(k)_(α,β)`, and the sum of `F^(k)_(α',β')` is
  `A^(2-k) F^(k)_(α,β)`. Under the symplectic transform, summing over a fibre of the reduction
  modulo `N` is dual to the multiplication by `A`, so the relation for `F^(k)` comes from the
  independence of the level of `E^(k)`.
* The `q`-expansions in `q_N = e^{2πiτ/N}`, whose constant terms are partial zeta values at
  `1 - k`. Write `ζ(j, s) = ∑_{n ≥ 1, n ≡ j mod N} n^(-s)` (continued analytically), the
  `L`-function `ZMod.LFunction` of the indicator function of `j`. Then
  `E^(k)_(a/N) = δ(a₀ = 0) ∑_j ζ_N^(a₁ j) ζ(j, 1 - k)
    + ∑_{c, m ≥ 1} m^(k-1) (δ(c ≡ a₀) ζ_N^(a₁ m) + (-1)^k δ(c ≡ -a₀) ζ_N^(-a₁ m)) q_N^(c m)`
  and
  `F^(k)_(a/N) = N^(1-k) ζ(a₀, 1 - k) + N^(1-k) ∑_{c, m ≥ 1} m^(k-1)
    (δ(m ≡ a₀) ζ_N^(a₁ c) + (-1)^k δ(m ≡ -a₀) ζ_N^(-a₁ c)) q_N^(c m)`.
  In Kato's variables, with `u = c / N` running over the positive rationals `u ≡ α mod ℤ`, the
  nonconstant part of `E^(k)_(α,β)` is `∑_{u ≡ α, m ≥ 1} m^(k-1) e^{2πi m β} q^(u m)` plus the
  reflected term,
  and `N^(1-k) ζ(a₀, 1 - k)` is the partial zeta value `ζ(α, 1 - k)` of
  `∑_{u > 0, u ≡ α} u^(-s)`.

In weight one the lattice sum does not converge, and Kato defines `E^(1)` as the value at `s = 0`
of Hecke's continuation of it. Its role is played here by the weighted weight-one series
`TauCeti.EisensteinSeries.weightedE1`, built from the Weierstrass `ζ` function at the
`N`-division points with the quasi-periods subtracted: we put `E^(1)_(a/N) = -N (2πi)^(-1) E₁^{δ_a}`
with `δ_a` the indicator function of `a`, and `F^(1)` is its symplectic Fourier transform, as in
weight `k` at `k = 1`.

* The `q`-expansion of `E^(1)`: for `n ≥ 1` the `n`-th coefficient is
  `∑_{c m = n} (δ(c ≡ a₀) ζ_N^(a₁ m) - δ(c ≡ -a₀) ζ_N^(-a₁ m))`, the coefficient of weight `k` at
  `k = 1`. A modular form of weight one is determined by these coefficients
  (`TauCeti.ModularForm.eq_of_forall_pos_qExpansion_coeff_eq`). The constant coefficient is
  `1/2 - α` when `0 < α < 1`, the partial zeta value `ζ(α, 0)`, and `(i/2) cot (π β)` when
  `α = 0`, the odd part `(L(β, 0) - L(-β, 0)) / 2` of the values at `s = 0` of
  `L(β, s) = ∑_{n ≥ 1} e^(2πi n β) n^(-s)`.
* **`E^(1) = F^(1)`**: in weight one the symplectic Fourier transform fixes the Eisenstein
  series. On positive coefficients the transform exchanges the two divisors `c` and `m` of `n`:
  the congruence condition moves from `c` to `m` and the root of unity from `m` to `c`, and in
  weight one neither divisor carries a power `m^(k-1)`.
* The `SL(2, ℤ)` action on the torsion index and the parity `E^(1)_(-a/N) = -E^(1)_(a/N)`.
* Level independence, and the distribution relation with the factor `A`, which is both the
  factor `A^k` for `E^(1)` and the factor `A^(2-k)` for `F^(1)`.

In weight two the lattice sum converges only conditionally and `E^(2)_(α,β)` is not holomorphic.
Kato uses instead the series `E~^(2)_(α,β) = E^(2)_(α,β) - E^(2)_(0,0)` (Kato's `E^(2)` with a
tilde), which is the Weierstrass value `(2πi)^(-2) ℘((a₀ τ + a₁) / N; ℤ τ + ℤ)`. Through the
weighted weight-two series `TauCeti.EisensteinSeries.weightedG2` we put
`E~^(2)_(a/N) = N² (2πi)^(-2) G₂^{δ_a}`, and `F^(2)` is its symplectic Fourier transform. For
`(α, β) ≠ (0, 0)` this is also the transform of `E^(2)`, since the symplectic characters of a
nonzero index sum to zero; `E~^(2)_(0,0)` and `F^(2)_(0,0)` are zero.

* `E~^(2)` is the difference of the congruence-class sums of `E^(2)_(a/N)` and `E^(2)_(0,0)`,
  summed together, and `F^(2)_(a/N)` is the character-weighted lattice sum for `a ≠ 0`.
* Level independence, parity, the distribution relations with the factors `A²` for `E~^(2)` and
  `A^(2-k) = 1` for `F^(2)`, Fourier inversion with the factor `N^(k-2) = 1`, and the `SL(2, ℤ)`
  action, as in weight `k ≥ 3`.
* The `q`-expansions. For `a ≠ 0` the coefficients of `F^(2)` are those of weight `k` at `k = 2`;
  its constant term `N^(-1) ζ(a₀, -1)` is `-B₂(α) / 2`, with `B₂(x) = x² - x + 1/6`, minus the
  exponent of `q` in the product formula for the Siegel function `g_(α,β)`. The coefficients of
  `E~^(2)` are those of `E^(2)_(a/N)` at `k = 2` minus those of `E^(2)_(0,0)`: the constant term
  `ζ(-1) = -1/12` and the coefficients `2 σ₁(n / N)` at `n ≡ 0 mod N`.

## Main definitions

* `TauCeti.EisensteinSeries.katoEisensteinE`: the series `E^(k)_(a/N)` in `M_k(Γ(N))`.
* `TauCeti.EisensteinSeries.katoEisensteinF`: the series `F^(k)_(a/N)` in `M_k(Γ(N))`.
* `TauCeti.EisensteinSeries.katoEisensteinE1`, `TauCeti.EisensteinSeries.katoEisensteinF1`: the
  series `E^(1)_(a/N)` and `F^(1)_(a/N)` in `M₁(Γ(N))`.
* `TauCeti.EisensteinSeries.katoEisensteinE2`, `TauCeti.EisensteinSeries.katoEisensteinF2`: the
  series `E~^(2)_(a/N)` and `F^(2)_(a/N)` in `M₂(Γ(N))`.

## Main results

* `TauCeti.EisensteinSeries.katoEisensteinE_intCast_apply`,
  `TauCeti.EisensteinSeries.katoEisensteinE_intCast_apply_eq_tsum_div`: the congruence-class
  sum and the rational lattice sum.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE_mul_level`,
  `TauCeti.EisensteinSeries.coe_katoEisensteinE_mulCastHom`: independence of the level, on integer
  representatives and on residues.
* `TauCeti.EisensteinSeries.coe_katoEisensteinF`: `F^(k)` as a character-weighted lattice sum.
* `TauCeti.EisensteinSeries.katoEisensteinE_eq_sum_katoEisensteinF`: Fourier inversion.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE_slash`,
  `TauCeti.EisensteinSeries.coe_katoEisensteinF_slash`: the `SL(2, ℤ)` action.
* `TauCeti.EisensteinSeries.sum_coe_katoEisensteinE_eq_pow_smul`,
  `TauCeti.EisensteinSeries.sum_coe_katoEisensteinF_eq_zpow_smul`: the distribution relations.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE_one_zero`: at level one,
  `E^(k)_(0,0) = -(B_k / k) E_k`, with Mathlib's normalized `E_k`.
* `TauCeti.EisensteinSeries.qExpansion_katoEisensteinE_coeff`,
  `TauCeti.EisensteinSeries.qExpansion_katoEisensteinF_coeff`: the `q`-expansions.
* `TauCeti.EisensteinSeries.qExpansion_katoEisensteinE1_coeff`: the `q`-expansion of `E^(1)`.
* `TauCeti.EisensteinSeries.katoEisensteinF1_eq_katoEisensteinE1`: `F^(1) = E^(1)`.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE1_slash`,
  `TauCeti.EisensteinSeries.katoEisensteinE1_neg`: the `SL(2, ℤ)` action and parity in weight one.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE1_mul_level`,
  `TauCeti.EisensteinSeries.coe_katoEisensteinE1_mulCastHom`,
  `TauCeti.EisensteinSeries.sum_coe_katoEisensteinE1_eq_smul`,
  `TauCeti.EisensteinSeries.sum_coe_katoEisensteinF1_eq_smul`: independence of the level and the
  distribution relations in weight one.
* `TauCeti.EisensteinSeries.hasSum_katoEisensteinE2`,
  `TauCeti.EisensteinSeries.hasSum_katoEisensteinF2`: the lattice sums in weight two.
* `TauCeti.EisensteinSeries.katoEisensteinE2_eq_sum_katoEisensteinF2`: Fourier inversion in weight
  two.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE2_slash`,
  `TauCeti.EisensteinSeries.coe_katoEisensteinF2_slash`: the `SL(2, ℤ)` action in weight two.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE2_mul_level`,
  `TauCeti.EisensteinSeries.coe_katoEisensteinE2_mulCastHom`: independence of the level in weight
  two, on integer representatives and on residues.
* `TauCeti.EisensteinSeries.sum_coe_katoEisensteinE2_eq_pow_smul`,
  `TauCeti.EisensteinSeries.sum_coe_katoEisensteinF2_eq`: the distribution relations in weight two.
* `TauCeti.EisensteinSeries.qExpansion_katoEisensteinE2_coeff`,
  `TauCeti.EisensteinSeries.qExpansion_katoEisensteinF2_coeff`,
  `TauCeti.EisensteinSeries.qExpansion_katoEisensteinF2_coeff_zero`: the `q`-expansions in weight
  two.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §3: the definitions 3.2–3.6, Lemma 3.7 (the group action and the distribution relation),
  the analytic description 3.8, the `q`-expansions of Proposition 3.10 and the identity
  `E^(1) = F^(1)` of Proposition 3.11(1).
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §4.2, for the lattice sums over
  a congruence class.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix CongruenceSubgroup Complex Real
open _root_.EisensteinSeries

open scoped MatrixGroups Nat ZMod PeriodPair

namespace TauCeti.EisensteinSeries

variable {N : ℕ} [NeZero N] (k : ℕ) (hk : 3 ≤ k)

/-- **Kato's Eisenstein series** `E^(k)_(α,β)` of weight `k ≥ 3` and level `Γ(N)` at the torsion
index `(α, β) = (a₀ / N, a₁ / N)`: the modular form
`(-1)^k (k-1)! (2πi)^(-k) N^k ∑_{(u, v) ≡ a mod N} (u τ + v)^(-k)`, which is the lattice sum
`(-1)^k (k-1)! (2πi)^(-k) ∑'_{m,n} ((α + m) τ + (β + n))^(-k)`
(`katoEisensteinE_intCast_apply_eq_tsum_div`). -/
def katoEisensteinE (a : Fin 2 → ZMod N) : ModularForm Γ(N) k :=
  ((-1) ^ k * (k - 1)! * (N : ℂ) ^ k / (2 * π * I) ^ k) •
    weightedEisensteinSeriesMF (Pi.single a 1) (k := k) (mod_cast hk)

/-- `E^(k)_(a/N)` is Kato's normalizing factor times the single-residue weighted series. -/
theorem coe_katoEisensteinE (a : Fin 2 → ZMod N) :
    ⇑(katoEisensteinE k hk a) = ((-1) ^ k * (k - 1)! * (N : ℂ) ^ k / (2 * π * I) ^ k) •
      weightedEisensteinSeries (Pi.single a 1) k := by
  simp [katoEisensteinE]

/-- `E^(k)_(a/N)` as Kato's normalization of the sum of `(u τ + v)^(-k)` over the integer pairs
`(u, v)` congruent to `a` modulo `N`. -/
theorem katoEisensteinE_intCast_apply (b : Fin 2 → ℤ) (z : ℍ) :
    katoEisensteinE k hk ((↑) ∘ b : Fin 2 → ZMod N) z =
      (-1) ^ k * (k - 1)! * (N : ℂ) ^ k / (2 * π * I) ^ k *
        ∑' y : Fin 2 → ℤ, eisSummand k (b + N • y) z := by
  rw [coe_katoEisensteinE, Pi.smul_apply, smul_eq_mul, weightedEisensteinSeries_single_eq_tsum]

/-- **The lattice sum of `E^(k)`.** With the rational lift `(α, β) = (b₀ / N, b₁ / N)`,
`E^(k)_(α,β)(τ) = (-1)^k (k-1)! (2πi)^(-k) ∑_{m,n} 1 / ((α + m) τ + (β + n))^k`, where the
summand with vanishing denominator is zero. -/
theorem katoEisensteinE_intCast_apply_eq_tsum_div (b : Fin 2 → ℤ) (z : ℍ) :
    katoEisensteinE k hk ((↑) ∘ b : Fin 2 → ZMod N) z = (-1) ^ k * (k - 1)! / (2 * π * I) ^ k *
      ∑' m : Fin 2 → ℤ, 1 / (((b 0 : ℂ) / N + m 0) * z + ((b 1 : ℂ) / N + m 1)) ^ k := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [katoEisensteinE_intCast_apply, mul_div_right_comm, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have h : ((b + N • m) 0 : ℂ) * z + ((b + N • m) 1 : ℂ) =
      N * (((b 0 : ℂ) / N + m 0) * z + ((b 1 : ℂ) / N + m 1)) := by
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [eisSummand, h, _root_.zpow_neg, zpow_natCast, mul_pow]
  field_simp

/-- **Independence of the level.** `E^(k)` depends only on the torsion index `a / N`: the series
of level `M N` at `M a` is the series of level `N` at `a`. -/
theorem coe_katoEisensteinE_mul_level (M : ℕ) [NeZero M] (b : Fin 2 → ℤ) :
    ⇑(katoEisensteinE (N := M * N) k hk ((↑) ∘ ((M : ℤ) • b))) =
      ⇑(katoEisensteinE (N := N) k hk ((↑) ∘ b)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  ext z
  rw [katoEisensteinE_intCast_apply_eq_tsum_div, katoEisensteinE_intCast_apply_eq_tsum_div]
  congr 2
  ext m
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_left _ _ hM]

/-- **Independence of the level, on residues.** `E^(k)` of level `A N` at `A y` is `E^(k)` of
level `N` at `y`, where `A y` is the image of `y` under `ZMod.mulCastHom`. This is
`coe_katoEisensteinE_mul_level` read on residues rather than integer representatives. -/
theorem coe_katoEisensteinE_mulCastHom (A : ℕ) [NeZero A] (y : Fin 2 → ZMod N) :
    ⇑(katoEisensteinE k hk fun i ↦ ZMod.mulCastHom A (mul_comm N A) (y i)) =
      ⇑(katoEisensteinE k hk y) := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective.comp_left y
  rw [← coe_katoEisensteinE_mul_level k hk A b]
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul,
    ZMod.intCast_natCast_mul_eq_mulCastHom A (mul_comm N A)]

/-- **Distribution relation.** For `A ≥ 1`, the sum of `E^(k)_(α',β')` over the `A²` torsion
indices `(α', β')` of level `A N` with `A (α', β') = (α, β)`, that is over the residues modulo
`A N` that reduce to `a` modulo `N`, is `A^k E^(k)_(α,β)`. -/
theorem sum_coe_katoEisensteinE_eq_pow_smul (A : ℕ) [NeZero A] (a : Fin 2 → ZMod N) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      ⇑(katoEisensteinE k hk a') = (A : ℂ) ^ k • ⇑(katoEisensteinE k hk a) := by
  have hk' : (3 : ℤ) ≤ k := mod_cast hk
  have hW : ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) |
        ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a}, Pi.single a' (1 : ℂ) =
      fun x ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ)
        (ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ x) := by
    ext x
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
  simp_rw [coe_katoEisensteinE, ← Finset.smul_sum, ← weightedEisensteinSeries_sum hk', hW,
    weightedEisensteinSeries_comp_castHom, smul_smul]
  congr 1
  push_cast
  ring

/-! ### The Fourier transform `F^(k)` -/

/-- **Kato's Eisenstein series** `F^(k)_(α,β)` of weight `k ≥ 3` and level `Γ(N)` at
`(α, β) = (a₀ / N, a₁ / N)`: the symplectic Fourier transform
`N^(-k) ∑_{x ∈ (ℤ/N)²} ζ_N^(a₁ x₀ - a₀ x₁) E^(k)_(x/N)` of `E^(k)`, with `ζ_N = e^(2πi/N)`.
It is the character-weighted lattice sum of `coe_katoEisensteinF`. -/
def katoEisensteinF (a : Fin 2 → ZMod N) : ModularForm Γ(N) k :=
  ((N : ℂ) ^ k)⁻¹ • ∑ x : Fin 2 → ZMod N,
    ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) • katoEisensteinE k hk x

/-- `F^(k)_(a/N)` is Kato's normalization of the sum of `ζ_N^(a₁ u - a₀ v) (u τ + v)^(-k)` over
all integer pairs `(u, v)`. -/
theorem coe_katoEisensteinF (a : Fin 2 → ZMod N) :
    ⇑(katoEisensteinF k hk a) = ((-1) ^ k * (k - 1)! / (2 * π * I) ^ k) •
      weightedEisensteinSeries (fun x ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)) k := by
  have hN : (N : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [weightedEisensteinSeries_eq_sum_smul_single _ (mod_cast hk)]
  simp only [katoEisensteinF, FunLike.coe_smul, FunLike.coe_sum, coe_katoEisensteinE, smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  field_simp

/-- **Fourier inversion.**
`E^(k)_(a/N, b/N) = N^(k-2) ∑_{x,y ∈ ℤ/N} F^(k)_(x/N, y/N) ζ_N^(b x - a y)`: the
character-weighted sum `∑_x ζ_N^(a₁ x₀ - a₀ x₁) F^(k)_(x/N)`, without the factor `N^(-k)` of the
transform defining `F^(k)`, returns `N^(2-k)` times `E^(k)_(a/N)`. -/
theorem katoEisensteinE_eq_sum_katoEisensteinF (a : Fin 2 → ZMod N) :
    katoEisensteinE k hk a = ((N : ℂ) ^ k / (N : ℂ) ^ 2) • ∑ x : Fin 2 → ZMod N,
      ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) • katoEisensteinF k hk x := by
  have hk' : (3 : ℤ) ≤ k := mod_cast hk
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hW : ∑ x : Fin 2 → ZMod N, ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) •
        (fun y : Fin 2 → ZMod N ↦ ZMod.stdAddChar (x 1 * y 0 - x 0 * y 1)) =
      ((N : ℂ) ^ 2) • Pi.single a 1 := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZMod.sum_stdAddChar_symplectic_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
  have key : ∑ x : Fin 2 → ZMod N, ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) •
        weightedEisensteinSeries (fun y ↦ ZMod.stdAddChar (x 1 * y 0 - x 0 * y 1)) k =
      (N : ℂ) ^ 2 • weightedEisensteinSeries (Pi.single a 1) k := by
    simp_rw [← weightedEisensteinSeries_smul]
    rw [← weightedEisensteinSeries_sum hk', hW, weightedEisensteinSeries_smul]
  refine DFunLike.coe_injective ?_
  simp only [FunLike.coe_smul, FunLike.coe_sum, coe_katoEisensteinF, coe_katoEisensteinE]
  rw [Finset.sum_congr rfl fun x _ ↦ smul_comm (ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1))
    ((-1 : ℂ) ^ k * (k - 1)! / (2 * π * I) ^ k) _, ← Finset.smul_sum, key, smul_smul, smul_smul]
  congr 1
  field_simp

/-- **Distribution relation for `F^(k)`.** For `A ≥ 1`, the sum of `F^(k)_(α',β')` over the `A²`
torsion indices `(α', β')` of level `A N` with `A (α', β') = (α, β)`, that is over the residues
modulo `A N` that reduce to `a` modulo `N`, is `A^(2-k) F^(k)_(α,β)`. -/
theorem sum_coe_katoEisensteinF_eq_zpow_smul (A : ℕ) [NeZero A] (a : Fin 2 → ZMod N) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      ⇑(katoEisensteinF k hk a') = (A : ℂ) ^ (2 - k : ℤ) • ⇑(katoEisensteinF k hk a) := by
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [katoEisensteinF, FunLike.coe_smul, FunLike.coe_sum, ← Finset.smul_sum]
  rw [ZMod.sum_filter_castHom_sum_stdAddChar_symplectic_smul a fun x ↦ ⇑(katoEisensteinE k hk x)]
  simp_rw [coe_katoEisensteinE_mulCastHom, smul_smul]
  congr 1
  rw [zpow_sub₀ hA, zpow_natCast]
  push_cast
  field_simp
  ring

/-! ### The action of `SL(2, ℤ)` -/

/-- **The group action on `E^(k)`.** For `γ ∈ SL(2, ℤ)`, `E^(k)_a ∣[k] γ = E^(k)_(a γ)`, where
`a γ` is the right action of `γ mod N` on the row vector `a`. -/
theorem coe_katoEisensteinE_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(katoEisensteinE k hk a) ∣[(k : ℤ)] γ =
      ⇑(katoEisensteinE k hk (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  rw [coe_katoEisensteinE, coe_katoEisensteinE, SL_smul_slash, weightedEisensteinSeries_slash_apply]
  congr 2
  ext x
  simp only [Pi.single_apply]
  -- `x γ⁻¹ = a` exactly when `x = a γ`
  refine if_congr ?_ rfl rfl
  rw [Matrix.SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv, ← map_inv, inv_inv]

/-- Reindexing the symplectic character `x ↦ ζ_N^(a₁ x₀ - a₀ x₁)` by `x ↦ x γ⁻¹` gives the
symplectic character of `a γ`, by the invariance of the symplectic form under `SL(2)`. -/
private lemma stdAddChar_symplectic_vecMul_inv (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    (fun x : Fin 2 → ZMod N ↦ ZMod.stdAddChar
      (a 1 * (x ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) 0 -
        a 0 * (x ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) 1)) =
      fun x ↦ ZMod.stdAddChar
        ((a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) 1 * x 0 -
          (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) 0 * x 1) := by
  ext x
  -- reindex by `x = (x γ⁻¹) γ`, then use the invariance of the symplectic form
  have hx := (Matrix.SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv
    ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) x _).mp rfl
  rw [← map_inv, inv_inv] at hx
  conv_rhs => rw [hx, Matrix.SpecialLinearGroup.vecMul_symplectic]

/-- **The group action on `F^(k)`.** For `γ ∈ SL(2, ℤ)`, `F^(k)_a ∣[k] γ = F^(k)_(a γ)`. -/
theorem coe_katoEisensteinF_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(katoEisensteinF k hk a) ∣[(k : ℤ)] γ =
      ⇑(katoEisensteinF k hk (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  rw [coe_katoEisensteinF, coe_katoEisensteinF, SL_smul_slash, weightedEisensteinSeries_slash_apply,
    stdAddChar_symplectic_vecMul_inv]

/-! ### Level one -/

/-- **The level-one series.** `E^(k)_(0,0)` is `-B_k / k` times Mathlib's normalized
Eisenstein series `E_k`, whose constant term is `1`. For even `k` the factor is `ζ(1 - k)`; for odd
`k` both sides vanish. -/
theorem coe_katoEisensteinE_one_zero :
    ⇑(katoEisensteinE (N := 1) k hk 0) = (-(bernoulli k / k) : ℂ) • ⇑(ModularForm.E hk) := by
  rcases Nat.even_or_odd k with hk2 | hk2
  swap
  · -- in odd weight every form of level one vanishes
    have h1 : (-1 : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨-1, by ext; simp⟩
    rw [eq_zero_of_neg_one_mem (Gamma_one_coe_eq_SL ▸ h1) hk2.natCast (katoEisensteinE k hk 0),
      eq_zero_of_neg_one_mem h1 hk2.natCast (ModularForm.E hk)]
    simp
  ext z
  have hW : (Pi.single 0 1 : (Fin 2 → ZMod 1) → ℂ) = fun _ ↦ 1 := by
    ext x
    simp [Subsingleton.elim x 0]
  -- Mathlib defines `E` as half the coprime-pair series and states no lemma for its value;
  -- its own `EisensteinSeries.q_expansion_riemannZeta` unfolds the definition in the same way
  have hE : ModularForm.E hk z = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k z := (rfl)
  rw [coe_katoEisensteinE, Pi.smul_apply, smul_eq_mul, hW, Pi.smul_apply, smul_eq_mul, hE,
    weightedEisensteinSeries_def, ← neg_one_pow_mul_factorial_div_mul_riemannZeta hk2 (by omega)]
  simp only [one_mul, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z]
  push_cast
  ring

/-- Kato's normalization at level one and weight four: `E^(4)_(0,0) = E₄ / 120`, the constant
term being `ζ(-3) = 1 / 120`. -/
theorem coe_katoEisensteinE_one_four :
    ⇑(katoEisensteinE (N := 1) 4 (by norm_num) 0) = (1 / 120 : ℂ) • ⇑ModularForm.E₄ := by
  rw [coe_katoEisensteinE_one_zero, bernoulli_four]
  norm_num

/-! ### `q`-expansions -/

/-- The normalizing factor of `F^(k)`, which lacks the `N^k` of `E^(k)`, against the factor of the
Lipschitz formula. -/
private lemma katoFactorF_mul :
    (-1) ^ k * (k - 1)! / (2 * π * I) ^ k * ((-2 * π * I) ^ k / ((k - 1)! * N ^ k)) =
      ((N : ℂ) ^ k)⁻¹ := by
  have hN : (N : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  calc _ = (-1) ^ k * (k - 1)! * (N : ℂ) ^ k / (2 * π * I) ^ k *
        ((-2 * π * I) ^ k / ((k - 1)! * N ^ k)) / N ^ k := by
          field_simp
    _ = _ := by rw [neg_one_pow_mul_factorial_mul_pow_div_mul_eq_one, one_div]

/-- The discrete Fourier coefficient at `-m` of the row `c` of the weight `Pi.single a 1` of
`E^(k)`: the indicator of `c = a₀` times `ζ_N^(a₁ m)`. -/
private lemma dft_singleRow (a : Fin 2 → ZMod N) (c m : ZMod N) :
    𝓕 (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![c, d]) (-m) =
      if c = a 0 then ZMod.stdAddChar (a 1 * m) else 0 := by
  simp [ZMod.dft_apply, Pi.single_apply, funext_iff, Fin.forall_fin_two, ite_and, mul_comm]

/-- The discrete Fourier coefficient at `-m` of the folded rows `c` and `-c` of any weight `w`,
as in `qExpansion_coeff_of_coe_eq_weightedEisensteinSeries`, split by linearity and the reflection
`d ↦ -d` into the coefficients of the rows `c` at `-m` and `-c` at `m`. -/
private lemma dft_row_fold (w : (Fin 2 → ZMod N) → ℂ) (c m : ZMod N) :
    𝓕 (fun d ↦ w ![c, d] + (-1) ^ k * w ![-c, -d]) (-m) =
      𝓕 (fun d ↦ w ![c, d]) (-m) + (-1) ^ k * 𝓕 (fun d ↦ w ![-c, d]) m := by
  have h := congr_fun (ZMod.dft_comp_neg fun d ↦ w ![-c, d]) (-m)
  rw [neg_neg] at h
  rw [← h, ← smul_eq_mul, ← Pi.smul_apply, ← Pi.add_apply, ← map_smul, ← map_add]
  -- the two summed functions agree pointwise by the definitions of `+` and `•` on functions
  rfl

/-- The discrete Fourier coefficients of the rows `c` and `-c` of the weight `Pi.single a 1` of
`E^(k)`, folded together as in `qExpansion_coeff_of_coe_eq_weightedEisensteinSeries`. -/
private lemma dft_singleRow_fold (a : Fin 2 → ZMod N) (c m : ZMod N) :
    𝓕 (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![c, d] +
      (-1) ^ k * (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![-c, -d]) (-m) =
      (if c = a 0 then ZMod.stdAddChar (a 1 * m) else 0) +
        (-1) ^ k * if c = -a 0 then ZMod.stdAddChar (-(a 1 * m)) else 0 := by
  have h := dft_singleRow a (-c) (-m)
  rw [neg_neg] at h
  rw [dft_row_fold, dft_singleRow, h]
  simp only [neg_eq_iff_eq_neg, mul_neg]

/-- The symplectic character `x ↦ ζ_N^(a₁ x₀ - a₀ x₁)` on the row `x = (c, d)` is
`ζ_N^(a₁ c) ζ_N^(-a₀ d)`. -/
private lemma stdAddChar_symplectic_row (a : Fin 2 → ZMod N) (c d : ZMod N) :
    ZMod.stdAddChar (a 1 * (![c, d] : Fin 2 → ZMod N) 0 - a 0 * (![c, d] : Fin 2 → ZMod N) 1) =
      ZMod.stdAddChar (a 1 * c) * ZMod.stdAddChar (-a 0 * d) := by
  rw [← AddChar.map_add_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf

/-- The discrete Fourier coefficient at `-m` of the row `c` of the symplectic weight
`x ↦ ζ_N^(a₁ x₀ - a₀ x₁)` of `F^(k)`: `N` times the indicator of `m = a₀` times `ζ_N^(a₁ c)`. -/
private lemma dft_symplecticRow (a : Fin 2 → ZMod N) (c m : ZMod N) :
    𝓕 (fun d ↦ ZMod.stdAddChar (a 1 * (![c, d] : Fin 2 → ZMod N) 0 -
      a 0 * (![c, d] : Fin 2 → ZMod N) 1)) (-m) =
      N * if m = a 0 then ZMod.stdAddChar (a 1 * c) else 0 := by
  simp_rw [stdAddChar_symplectic_row, ZMod.dft_const_mul, ZMod.dft_stdAddChar_mul, neg_inj]
  split_ifs <;> ring

/-- The discrete Fourier coefficients of the rows `c` and `-c` of the symplectic weight
`x ↦ ζ_N^(a₁ x₀ - a₀ x₁)` of `F^(k)`, folded together as in
`qExpansion_coeff_of_coe_eq_weightedEisensteinSeries`. -/
private lemma dft_symplecticRow_fold (a : Fin 2 → ZMod N) (c m : ZMod N) :
    𝓕 (fun d ↦ ZMod.stdAddChar (a 1 * (![c, d] : Fin 2 → ZMod N) 0 -
      a 0 * (![c, d] : Fin 2 → ZMod N) 1) + (-1) ^ k * ZMod.stdAddChar
        (a 1 * (![-c, -d] : Fin 2 → ZMod N) 0 - a 0 * (![-c, -d] : Fin 2 → ZMod N) 1)) (-m) =
      N * ((if m = a 0 then ZMod.stdAddChar (a 1 * c) else 0) +
        (-1) ^ k * if m = -a 0 then ZMod.stdAddChar (-(a 1 * c)) else 0) := by
  have h := dft_symplecticRow a (-c) (-m)
  rw [neg_neg] at h
  refine (dft_row_fold k (fun x : Fin 2 → ZMod N ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1))
    c m).trans ?_
  rw [dft_symplecticRow, h]
  simp only [neg_eq_iff_eq_neg, mul_neg]
  ring

/-- **The `q`-expansion of `E^(k)`.** In `q_N = e^{2πiτ/N}`, the constant coefficient of
`E^(k)_(a/N)` is `L(j ↦ ζ_N^(a₁ j), 1 - k) = ∑_j ζ_N^(a₁ j) ζ(j, 1 - k)`, a combination of
partial zeta values, when `a₀ = 0`, and `0` otherwise. For `n ≥ 1` the `n`-th coefficient is
`∑_{c m = n} (δ(c ≡ a₀) ζ_N^(a₁ m) + (-1)^k δ(c ≡ -a₀) ζ_N^(-a₁ m)) m^(k-1)`. -/
theorem qExpansion_katoEisensteinE_coeff (a : Fin 2 → ZMod N) (n : ℕ) :
    (qExpansion N (katoEisensteinE k hk a)).coeff n =
      if n = 0 then
        if a 0 = 0 then ZMod.LFunction (fun j ↦ ZMod.stdAddChar (a 1 * j)) (1 - k) else 0
      else ∑ x ∈ n.divisorsAntidiagonal,
        ((if (x.1 : ZMod N) = a 0 then ZMod.stdAddChar (a 1 * (x.2 : ZMod N)) else 0) +
          (-1) ^ k * if (x.1 : ZMod N) = -a 0 then ZMod.stdAddChar (-(a 1 * (x.2 : ZMod N)))
            else 0) * (x.2 : ℂ) ^ (k - 1) := by
  have hN : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [katoEisensteinE, FunLike.coe_smul, ModularForm.qExpansion_smul
    (Nat.cast_pos.mpr (NeZero.pos N)) hN, PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hN hk
      (coe_weightedEisensteinSeriesMF _ _)]
  split_ifs with hn ha
  · -- the constant term is the series `∑_{d ≡ a₁} d^(-k)`, an `L`-value at `1 - k`
    rw [(ZMod.hasSum_mul_zpow_neg_LFunction
      (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![0, d]) (by omega)).tsum_eq,
      ← mul_assoc, neg_one_pow_mul_factorial_mul_pow_div_mul_eq_one, one_mul]
    simp [dft_singleRow, ha]
  · simp [funext_iff, Fin.forall_fin_two, Ne.symm ha]
  · rw [← mul_assoc, neg_one_pow_mul_factorial_mul_pow_div_mul_eq_one, one_mul]
    simp_rw [dft_singleRow_fold]

/-- The constant term of `E^(k)_(a/N)` is `L(j ↦ ζ_N^(a₁ j), 1 - k)` when `a₀ = 0`, and `0`
otherwise. -/
theorem qExpansion_katoEisensteinE_coeff_zero (a : Fin 2 → ZMod N) :
    (qExpansion N (katoEisensteinE k hk a)).coeff 0 =
      if a 0 = 0 then ZMod.LFunction (fun j ↦ ZMod.stdAddChar (a 1 * j)) (1 - k) else 0 := by
  simpa using qExpansion_katoEisensteinE_coeff k hk a 0

/-- **The `q`-expansion of `F^(k)`.** In `q_N = e^{2πiτ/N}`, the constant coefficient of
`F^(k)_(a/N)` is `N^(1-k) ζ(a₀, 1 - k)`, with the partial zeta function
`ζ(a₀, s) = ∑_{n ≥ 1, n ≡ a₀ mod N} n^(-s)`, and for `n ≥ 1` the `n`-th coefficient is
`N^(1-k) ∑_{c m = n} (δ(m ≡ a₀) ζ_N^(a₁ c) + (-1)^k δ(m ≡ -a₀) ζ_N^(-a₁ c)) m^(k-1)`. Unlike for
`E^(k)`, the congruence condition falls on the divisor `m` weighted by `m^(k-1)`, and the root of
unity on the complementary divisor `c`. -/
theorem qExpansion_katoEisensteinF_coeff (a : Fin 2 → ZMod N) (n : ℕ) :
    (qExpansion N (katoEisensteinF k hk a)).coeff n =
      ((N : ℂ) ^ (k - 1))⁻¹ * if n = 0 then ZMod.LFunction (Pi.single (a 0) 1) (1 - k)
      else ∑ x ∈ n.divisorsAntidiagonal,
        ((if (x.2 : ZMod N) = a 0 then ZMod.stdAddChar (a 1 * (x.1 : ZMod N)) else 0) +
          (-1) ^ k * if (x.2 : ZMod N) = -a 0 then ZMod.stdAddChar (-(a 1 * (x.1 : ZMod N)))
            else 0) * (x.2 : ℂ) ^ (k - 1) := by
  have hN : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNk : (N : ℂ) ^ k = N ^ (k - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hF : katoEisensteinF k hk a = ((-1) ^ k * (k - 1)! / (2 * π * I) ^ k : ℂ) •
      weightedEisensteinSeriesMF (fun x ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)) (k := k)
        (mod_cast hk) :=
    DFunLike.coe_injective (by rw [FunLike.coe_smul, coe_weightedEisensteinSeriesMF,
      coe_katoEisensteinF])
  rw [hF, FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos N)) hN,
    PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hN hk
      (coe_weightedEisensteinSeriesMF _ _)]
  split_ifs with hn
  · -- the constant term is the series `∑_d ζ_N^(-a₀ d) d^(-k)`, an `L`-value at `1 - k`
    rw [(ZMod.hasSum_mul_zpow_neg_LFunction (fun d ↦ ZMod.stdAddChar
      (a 1 * (![0, d] : Fin 2 → ZMod N) 0 - a 0 * (![0, d] : Fin 2 → ZMod N) 1))
      (by omega)).tsum_eq, ← mul_assoc, katoFactorF_mul]
    have h : (fun j ↦ (N : ℂ) * if j = a 0 then ZMod.stdAddChar (a 1 * 0) else 0) =
        fun j ↦ (N : ℂ) * (Pi.single (a 0) 1 : ZMod N → ℂ) j := by
      simp [Pi.single_apply]
    simp_rw [dft_symplecticRow]
    rw [h, ZMod.LFunction_const_mul, ← mul_assoc, hNk]
    field_simp
  · rw [← mul_assoc, katoFactorF_mul]
    simp_rw [dft_symplecticRow_fold, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hNk]
    field_simp

/-- The constant term of `F^(k)_(a/N)` is the partial zeta value `N^(1-k) ζ(a₀, 1 - k)`. -/
theorem qExpansion_katoEisensteinF_coeff_zero (a : Fin 2 → ZMod N) :
    (qExpansion N (katoEisensteinF k hk a)).coeff 0 =
      ((N : ℂ) ^ (k - 1))⁻¹ * ZMod.LFunction (Pi.single (a 0) 1) (1 - k) := by
  simpa using qExpansion_katoEisensteinF_coeff k hk a 0

/-! ### Weight one

In weight one the lattice sum does not converge, and `E^(1)` is built from the weighted
weight-one series `weightedE1`. -/

/-- **Kato's Eisenstein series** `E^(1)_(α,β)` of weight one and level `Γ(N)` at the torsion index
`(α, β) = (a₀ / N, a₁ / N)`: `-N (2πi)^(-1)` times the weighted weight-one series of the indicator
function of `a`, which plays the role of the divergent sum of `(u τ + v)^(-1)` over the integer
pairs `(u, v) ≡ a mod N`. -/
def katoEisensteinE1 (a : Fin 2 → ZMod N) : ModularForm Γ(N) 1 :=
  (-(N : ℂ) / (2 * π * I)) • weightedE1MF (Pi.single a 1)

/-- `E^(1)_(a/N)` is Kato's normalizing factor times the single-residue weighted series. -/
theorem coe_katoEisensteinE1 (a : Fin 2 → ZMod N) :
    ⇑(katoEisensteinE1 a) = (-(N : ℂ) / (2 * π * I)) • weightedE1 (Pi.single a 1) := by
  simp [katoEisensteinE1]

/-- **Kato's Eisenstein series** `F^(1)_(α,β)` of weight one and level `Γ(N)` at
`(α, β) = (a₀ / N, a₁ / N)`: the symplectic Fourier transform
`N^(-1) ∑_{x ∈ (ℤ/N)²} ζ_N^(a₁ x₀ - a₀ x₁) E^(1)_(x/N)` of `E^(1)`, with `ζ_N = e^(2πi/N)`. -/
def katoEisensteinF1 (a : Fin 2 → ZMod N) : ModularForm Γ(N) 1 :=
  (N : ℂ)⁻¹ • ∑ x : Fin 2 → ZMod N, ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) • katoEisensteinE1 x

/-- `F^(1)_(a/N)` is `-(2πi)^(-1)` times the weighted weight-one series of the symplectic character
`x ↦ ζ_N^(a₁ x₀ - a₀ x₁)`. -/
theorem coe_katoEisensteinF1 (a : Fin 2 → ZMod N) :
    ⇑(katoEisensteinF1 a) = (-1 / (2 * π * I)) •
      weightedE1 (fun x ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hW : (fun x : Fin 2 → ZMod N ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)) =
      ∑ x, ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) • Pi.single x (1 : ℂ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hW, ← coe_weightedE1MF, ← weightedE1MFₗ_apply, map_sum]
  simp only [katoEisensteinF1, _root_.map_smul, weightedE1MFₗ_apply, katoEisensteinE1,
    FunLike.coe_smul, FunLike.coe_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  field_simp

/-- **The `q`-expansion of `E^(1)`.** In `q_N = e^{2πiτ/N}`, the constant coefficient of
`E^(1)_(a/N)` is `(i/2) cot (π a₁ / N)` if `a₀ = 0` and `1/2 - a₀ / N` otherwise, with `a₀, a₁` the
least nonnegative representatives. For `n ≥ 1` the `n`-th coefficient is
`∑_{c m = n} (δ(c ≡ a₀) ζ_N^(a₁ m) - δ(c ≡ -a₀) ζ_N^(-a₁ m))`. -/
theorem qExpansion_katoEisensteinE1_coeff (a : Fin 2 → ZMod N) (n : ℕ) :
    (qExpansion N (katoEisensteinE1 a)).coeff n =
      if n = 0 then
        if a 0 = 0 then I / 2 * Complex.cot (π * ((a 1).val / N)) else 1 / 2 - (a 0).val / N
      else ∑ x ∈ n.divisorsAntidiagonal,
        ((if (x.1 : ZMod N) = a 0 then ZMod.stdAddChar (a 1 * (x.2 : ZMod N)) else 0) -
          if (x.1 : ZMod N) = -a 0 then ZMod.stdAddChar (-(a 1 * (x.2 : ZMod N))) else 0) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hP : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [katoEisensteinE1, FunLike.coe_smul,
    ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos N)) hP, PowerSeries.coeff_smul,
    smul_eq_mul, qExpansion_weightedE1MF_coeff]
  split_ifs with hn ha
  · rw [valueAtInfty_weightedE1]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ha, ZMod.val_zero]
    field_simp
    rw [I_sq]
    ring
  · rw [valueAtInfty_weightedE1]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, (ZMod.val_eq_zero (a 0)).not.mpr ha]
    field_simp
    ring
  · -- the folded rows of `dft_singleRow_fold` at `k = 1`
    have h (c m : ZMod N) : 𝓕 (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![c, d] -
        (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![-c, -d]) (-m) =
        (if c = a 0 then ZMod.stdAddChar (a 1 * m) else 0) -
          if c = -a 0 then ZMod.stdAddChar (-(a 1 * m)) else 0 := by
      simpa only [pow_one, neg_one_mul, ← sub_eq_add_neg] using dft_singleRow_fold 1 a c m
    simp_rw [h]
    field_simp

/-- The positive coefficients of `F^(1)`: those of `E^(1)` with the two divisors exchanged. -/
private lemma qExpansion_katoEisensteinF1_coeff (a : Fin 2 → ZMod N) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion N (katoEisensteinF1 a)).coeff n =
      ∑ x ∈ n.divisorsAntidiagonal,
        ((if (x.2 : ZMod N) = a 0 then ZMod.stdAddChar (a 1 * (x.1 : ZMod N)) else 0) -
          if (x.2 : ZMod N) = -a 0 then ZMod.stdAddChar (-(a 1 * (x.1 : ZMod N))) else 0) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hP : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have hF : katoEisensteinF1 a = (-1 / (2 * π * I) : ℂ) •
      weightedE1MF (fun x ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)) :=
    DFunLike.coe_injective (by rw [FunLike.coe_smul, coe_weightedE1MF, coe_katoEisensteinF1])
  rw [hF, FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos N)) hP,
    PowerSeries.coeff_smul, smul_eq_mul, qExpansion_weightedE1MF_coeff]
  simp only [hn, ↓reduceIte]
  -- the folded rows of `dft_symplecticRow_fold` at `k = 1`
  have h (c m : ZMod N) : 𝓕 (fun d ↦ ZMod.stdAddChar
      (a 1 * (![c, d] : Fin 2 → ZMod N) 0 - a 0 * (![c, d] : Fin 2 → ZMod N) 1) -
        ZMod.stdAddChar (a 1 * (![-c, -d] : Fin 2 → ZMod N) 0 -
          a 0 * (![-c, -d] : Fin 2 → ZMod N) 1)) (-m) =
      N * ((if m = a 0 then ZMod.stdAddChar (a 1 * c) else 0) -
        if m = -a 0 then ZMod.stdAddChar (-(a 1 * c)) else 0) := by
    simpa only [pow_one, neg_one_mul, ← sub_eq_add_neg] using dft_symplecticRow_fold 1 a c m
  simp_rw [h, ← Finset.mul_sum]
  field_simp

/-- **Kato's identity in weight one**: `F^(1)_(α,β) = E^(1)_(α,β)`. The symplectic Fourier
transform fixes `E^(1)`. -/
@[simp]
theorem katoEisensteinF1_eq_katoEisensteinE1 (a : Fin 2 → ZMod N) :
    katoEisensteinF1 a = katoEisensteinE1 a := by
  refine TauCeti.ModularForm.eq_of_forall_pos_qExpansion_coeff_eq
    (Nat.cast_pos.mpr (NeZero.pos N)) (by simp) one_ne_zero fun n hn ↦ ?_
  rw [qExpansion_katoEisensteinF1_coeff a hn.ne', qExpansion_katoEisensteinE1_coeff]
  simp only [hn.ne', ↓reduceIte]
  -- exchange the two divisors
  -- the summands agree at `x` and `x.swap`, by the projections of `Prod.swap`
  exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp [Nat.swap_mem_divisorsAntidiagonal])
    fun _ _ ↦ rfl

/-- **The group action on `E^(1)`.** For `γ ∈ SL(2, ℤ)`, `E^(1)_a ∣[1] γ = E^(1)_(a γ)`, where
`a γ` is the right action of `γ mod N` on the row vector `a`. -/
theorem coe_katoEisensteinE1_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(katoEisensteinE1 a) ∣[(1 : ℤ)] γ =
      ⇑(katoEisensteinE1 (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  rw [coe_katoEisensteinE1, coe_katoEisensteinE1, SL_smul_slash, weightedE1_slash_apply]
  congr 2
  ext x
  simp only [Pi.single_apply]
  -- `x γ⁻¹ = a` exactly when `x = a γ`
  refine if_congr ?_ rfl rfl
  rw [Matrix.SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv, ← map_inv, inv_inv]

/-- **Parity.** `E^(1)_(-a/N) = -E^(1)_(a/N)`. -/
@[simp]
theorem katoEisensteinE1_neg (a : Fin 2 → ZMod N) :
    katoEisensteinE1 (-a) = -katoEisensteinE1 a := by
  have h : (Pi.single (-a) 1 : (Fin 2 → ZMod N) → ℂ) =
      fun x ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) (-x) := by
    ext x
    simp [Pi.single_apply, neg_eq_iff_eq_neg]
  refine DFunLike.coe_injective ?_
  rw [coe_katoEisensteinE1, FunLike.coe_neg, coe_katoEisensteinE1, h, weightedE1_comp_neg,
    smul_neg]

/-- **Independence of the level in weight one.** `E^(1)` depends only on the torsion index `a / N`:
the series of level `M N` at `M a` is the series of level `N` at `a`. -/
theorem coe_katoEisensteinE1_mul_level (M : ℕ) [NeZero M] (b : Fin 2 → ℤ) :
    ⇑(katoEisensteinE1 (N := M * N) ((↑) ∘ ((M : ℤ) • b))) =
      ⇑(katoEisensteinE1 (N := N) ((↑) ∘ b)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [coe_katoEisensteinE1, coe_katoEisensteinE1,
    weightedE1_single_eq_of_val_eq (c := Int.cast ∘ ((M : ℤ) • b)) (e := Int.cast ∘ b)
      (by rw [mul_comm]) fun i ↦ by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        exact ZMod.val_intCast_natCast_mul M (mul_comm N M) (b i),
    smul_smul]
  congr 1
  push_cast
  field_simp

/-- **Independence of the level in weight one, on residues.** `E^(1)` of level `A N` at `A y` is
`E^(1)` of level `N` at `y`, where `A y` is the image of `y` under `ZMod.mulCastHom`. This is
`coe_katoEisensteinE1_mul_level` read on residues rather than integer representatives. -/
theorem coe_katoEisensteinE1_mulCastHom (A : ℕ) [NeZero A] (y : Fin 2 → ZMod N) :
    ⇑(katoEisensteinE1 fun i ↦ ZMod.mulCastHom A (mul_comm N A) (y i)) =
      ⇑(katoEisensteinE1 y) := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective.comp_left y
  rw [← coe_katoEisensteinE1_mul_level A b]
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul,
    ZMod.intCast_natCast_mul_eq_mulCastHom A (mul_comm N A)]

/-- **Distribution relation for `F^(1)`.** For `A ≥ 1`, the sum of `F^(1)_(α',β')` over the `A²`
torsion indices `(α', β')` of level `A N` with `A (α', β') = (α, β)` is `A F^(1)_(α,β)`: the
factor `A^(2-k)` in weight one. -/
theorem sum_coe_katoEisensteinF1_eq_smul (A : ℕ) [NeZero A] (a : Fin 2 → ZMod N) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      ⇑(katoEisensteinF1 a') = (A : ℂ) • ⇑(katoEisensteinF1 a) := by
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [katoEisensteinF1, FunLike.coe_smul, FunLike.coe_sum, ← Finset.smul_sum]
  rw [ZMod.sum_filter_castHom_sum_stdAddChar_symplectic_smul a fun x ↦ ⇑(katoEisensteinE1 x)]
  simp_rw [coe_katoEisensteinE1_mulCastHom, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **Distribution relation for `E^(1)`.** For `A ≥ 1`, the sum of `E^(1)_(α',β')` over the `A²`
torsion indices `(α', β')` of level `A N` with `A (α', β') = (α, β)` is `A E^(1)_(α,β)`: the
factor `A^k` in weight one. Since `F^(1) = E^(1)` (`katoEisensteinF1_eq_katoEisensteinE1`), this
is `sum_coe_katoEisensteinF1_eq_smul`. -/
theorem sum_coe_katoEisensteinE1_eq_smul (A : ℕ) [NeZero A] (a : Fin 2 → ZMod N) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      ⇑(katoEisensteinE1 a') = (A : ℂ) • ⇑(katoEisensteinE1 a) := by
  simpa only [katoEisensteinF1_eq_katoEisensteinE1] using sum_coe_katoEisensteinF1_eq_smul A a

/-! ### Weight two

In weight two the lattice sum converges only conditionally, and the series `E^(2)_(α,β)` is not
holomorphic. Kato's `E~^(2)_(α,β)` is the holomorphic difference `E^(2)_(α,β) - E^(2)_(0,0)`. It is
built from the weighted weight-two series `weightedG2`, a value of the Weierstrass function `℘`. -/

/-- **Kato's Eisenstein series** `E~^(2)_(α,β)` of weight two and level `Γ(N)` at the torsion index
`(α, β) = (a₀ / N, a₁ / N)`: `N² (2πi)^(-2)` times the weighted weight-two series of the indicator
function of `a`. Its value at `τ` is `(2πi)^(-2) ℘((a₀ τ + a₁) / N; ℤ τ + ℤ)`
(`katoEisensteinE2_apply`). It is the difference `E^(2)_(α,β) - E^(2)_(0,0)` of the two
conditionally convergent lattice sums, summed together (`hasSum_katoEisensteinE2`), and it vanishes
at `(α, β) = (0, 0)`. -/
def katoEisensteinE2 (a : Fin 2 → ZMod N) : ModularForm Γ(N) 2 :=
  ((N : ℂ) ^ 2 / (2 * π * I) ^ 2) • weightedG2MF (Pi.single a 1)

/-- `E~^(2)_(a/N)` is Kato's normalizing factor times the single-residue weighted series. -/
theorem coe_katoEisensteinE2 (a : Fin 2 → ZMod N) :
    ⇑(katoEisensteinE2 a) = ((N : ℂ) ^ 2 / (2 * π * I) ^ 2) • weightedG2 (Pi.single a 1) := by
  simp [katoEisensteinE2]

/-- `E~^(2)_(a/N)(τ) = (2πi)^(-2) ℘((a₀ τ + a₁) / N; ℤ τ + ℤ)`, with `a₀, a₁` the least nonnegative
representatives. -/
theorem katoEisensteinE2_apply (a : Fin 2 → ZMod N) (z : ℍ) :
    katoEisensteinE2 a z =
      ((2 * π * I) ^ 2)⁻¹ * ℘[z.periodPair] (((a 0).val * (z : ℂ) + (a 1).val) / N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [coe_katoEisensteinE2, Pi.smul_apply, smul_eq_mul, weightedG2_single_apply]
  field_simp

/-- **The lattice sum of `E~^(2)`.** With `ã` the least nonnegative representatives of `a`,
`E~^(2)_(a/N)(τ) = (2πi)^(-2) ∑_y (N² ((ã - N y)₀ τ + (ã - N y)₁)^(-2) - (y₀ τ + y₁)^(-2))`, where
the summands with vanishing denominator are zero. The first terms run over the integer pairs
`x ≡ a mod N` defining `E^(2)_(a/N)` and the second over those defining `E^(2)_(0,0)`. -/
theorem hasSum_katoEisensteinE2 (a : Fin 2 → ZMod N) (z : ℍ) :
    HasSum (fun y : Fin 2 → ℤ ↦ ((2 * π * I) ^ 2)⁻¹ *
        ((N : ℂ) ^ 2 * eisSummand 2 ((fun i ↦ ((a i).val : ℤ)) - N • y) z - eisSummand 2 y z))
      (katoEisensteinE2 a z) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [coe_katoEisensteinE2, Pi.smul_apply, smul_eq_mul]
  refine ((hasSum_weightedG2 (Pi.single a 1) z).mul_left _).congr_fun fun y ↦ ?_
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  field_simp

/-- `E~^(2)_(0,0) = E^(2)_(0,0) - E^(2)_(0,0)` is zero. -/
@[simp]
theorem katoEisensteinE2_zero : katoEisensteinE2 (0 : Fin 2 → ZMod N) = 0 := by
  ext z
  rw [katoEisensteinE2_apply]
  simp

/-- **Parity.** `E~^(2)_(-a/N) = E~^(2)_(a/N)`. -/
@[simp]
theorem katoEisensteinE2_neg (a : Fin 2 → ZMod N) :
    katoEisensteinE2 (-a) = katoEisensteinE2 a :=
  DFunLike.coe_injective (by rw [coe_katoEisensteinE2, coe_katoEisensteinE2, weightedG2_single_neg])

/-- **Independence of the level.** `E~^(2)` depends only on the torsion index `a / N`: the series
of level `M N` at `M a` is the series of level `N` at `a`. -/
theorem coe_katoEisensteinE2_mul_level (M : ℕ) [NeZero M] (b : Fin 2 → ℤ) :
    ⇑(katoEisensteinE2 (N := M * N) ((↑) ∘ ((M : ℤ) • b))) =
      ⇑(katoEisensteinE2 (N := N) ((↑) ∘ b)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [coe_katoEisensteinE2, coe_katoEisensteinE2,
    weightedG2_single_eq_of_val_eq (c := Int.cast ∘ ((M : ℤ) • b)) (e := Int.cast ∘ b)
      (by rw [mul_comm]) fun i ↦ by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        exact ZMod.val_intCast_natCast_mul M (mul_comm N M) (b i),
    smul_smul]
  congr 1
  push_cast
  field_simp

/-- **Independence of the level in weight two, on residues.** `E~^(2)` of level `A N` at `A y` is
`E~^(2)` of level `N` at `y`, where `A y` is the image of `y` under `ZMod.mulCastHom`. This is
`coe_katoEisensteinE2_mul_level` read on residues rather than integer representatives. -/
theorem coe_katoEisensteinE2_mulCastHom (A : ℕ) [NeZero A] (y : Fin 2 → ZMod N) :
    ⇑(katoEisensteinE2 fun i ↦ ZMod.mulCastHom A (mul_comm N A) (y i)) =
      ⇑(katoEisensteinE2 y) := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective.comp_left y
  rw [← coe_katoEisensteinE2_mul_level A b]
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul,
    ZMod.intCast_natCast_mul_eq_mulCastHom A (mul_comm N A)]

/-- **Distribution relation in weight two.** For `A ≥ 1`, the sum of `E~^(2)_(α',β')` over the
`A²` torsion indices `(α', β')` of level `A N` with `A (α', β') = (α, β)` is `A² E~^(2)_(α,β)`. -/
theorem sum_coe_katoEisensteinE2_eq_pow_smul (A : ℕ) [NeZero A] (a : Fin 2 → ZMod N) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      ⇑(katoEisensteinE2 a') = (A : ℂ) ^ 2 • ⇑(katoEisensteinE2 a) := by
  have hW : ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) |
        ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a}, Pi.single a' (1 : ℂ) =
      fun x ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ)
        (ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ x) := by
    ext x
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
  simp_rw [coe_katoEisensteinE2, ← Finset.smul_sum, ← weightedG2ₗ_apply, ← map_sum,
    weightedG2ₗ_apply, hW, weightedG2_comp_castHom, smul_smul]
  congr 1
  push_cast
  ring

/-- **Kato's Eisenstein series** `F^(2)_(α,β)` of weight two and level `Γ(N)` at
`(α, β) = (a₀ / N, a₁ / N)`: the symplectic Fourier transform
`N^(-2) ∑_{x ∈ (ℤ/N)²} ζ_N^(a₁ x₀ - a₀ x₁) E~^(2)_(x/N)` of `E~^(2)`, with `ζ_N = e^(2πi/N)`. For
`(α, β) ≠ (0, 0)` the characters sum to zero, so this is also the transform of the
non-holomorphic `E^(2)`; the index `(0, 0)`, which Kato excludes, gives `0`. -/
def katoEisensteinF2 (a : Fin 2 → ZMod N) : ModularForm Γ(N) 2 :=
  ((N : ℂ) ^ 2)⁻¹ • ∑ x : Fin 2 → ZMod N,
    ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) • katoEisensteinE2 x

/-- `F^(2)_(a/N)` is `(2πi)^(-2)` times the weighted weight-two series of the symplectic character
`x ↦ ζ_N^(a₁ x₀ - a₀ x₁)`. -/
theorem coe_katoEisensteinF2 (a : Fin 2 → ZMod N) :
    ⇑(katoEisensteinF2 a) = ((2 * π * I) ^ 2)⁻¹ •
      weightedG2 (fun x ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [weightedG2_eq_sum_single]
  simp only [katoEisensteinF2, FunLike.coe_smul, FunLike.coe_sum, coe_katoEisensteinE2, smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  field_simp

/-- **The lattice sum of `F^(2)`.** For `a ≠ 0`, `F^(2)_(a/N)(τ)` is `(2πi)^(-2)` times the sum of
`ζ_N^(a₁ x₀ - a₀ x₁) (x₀ τ + x₁)^(-2)` over the integer pairs `x`, summed over the translates
`ã - N y` of the box of least nonnegative representatives `ã`. -/
theorem hasSum_katoEisensteinF2 {a : Fin 2 → ZMod N} (ha : a ≠ 0) (z : ℍ) :
    HasSum (fun y : Fin 2 → ℤ ↦ ((2 * π * I) ^ 2)⁻¹ * ∑ x : Fin 2 → ZMod N,
        ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) *
          eisSummand 2 ((fun i ↦ ((x i).val : ℤ)) - N • y) z)
      (katoEisensteinF2 a z) := by
  rw [coe_katoEisensteinF2, Pi.smul_apply, smul_eq_mul]
  refine (hasSum_weightedG2_of_sum_eq_zero ?_ z).mul_left _
  simp [ZMod.sum_stdAddChar_symplectic, ha]

/-- `F^(2)_(0,0)`, which Kato excludes, is zero: its weight is constant. -/
@[simp]
theorem katoEisensteinF2_zero : katoEisensteinF2 (0 : Fin 2 → ZMod N) = 0 := by
  refine DFunLike.coe_injective ?_
  rw [coe_katoEisensteinF2]
  simp [weightedG2_eq_zero_of_forall_vecMul_eq (W := fun _ : Fin 2 → ZMod N ↦ (1 : ℂ))
    fun _ _ ↦ rfl]

/-- **Parity.** `F^(2)_(-a/N) = F^(2)_(a/N)`. -/
@[simp]
theorem katoEisensteinF2_neg (a : Fin 2 → ZMod N) :
    katoEisensteinF2 (-a) = katoEisensteinF2 a := by
  refine DFunLike.coe_injective ?_
  rw [coe_katoEisensteinF2, coe_katoEisensteinF2,
    ← weightedG2_comp_neg fun x ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)]
  congr 2
  ext x
  simp only [Pi.neg_apply, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub]

/-- **Fourier inversion in weight two.**
`E~^(2)_(a/N, b/N) = ∑_{x,y ∈ ℤ/N} F^(2)_(x/N, y/N) ζ_N^(b x - a y)`: the factor `N^(k-2)` of
`katoEisensteinE_eq_sum_katoEisensteinF` is `1` in weight two. -/
theorem katoEisensteinE2_eq_sum_katoEisensteinF2 (a : Fin 2 → ZMod N) :
    katoEisensteinE2 a =
      ∑ x : Fin 2 → ZMod N, ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) • katoEisensteinF2 x := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [katoEisensteinF2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  -- the orthogonality of the symplectic characters
  have h (y : Fin 2 → ZMod N) : ∑ x : Fin 2 → ZMod N, ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) *
      (((N : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (x 1 * y 0 - x 0 * y 1)) = if y = a then 1 else 0 := by
    simp_rw [mul_left_comm _ ((N : ℂ) ^ 2)⁻¹, ← Finset.mul_sum,
      ZMod.sum_stdAddChar_symplectic_mul]
    split_ifs <;> simp [hN]
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Distribution relation for `F^(2)`.** For `A ≥ 1`, the sum of `F^(2)_(α',β')` over the `A²`
torsion indices `(α', β')` of level `A N` with `A (α', β') = (α, β)` is `F^(2)_(α,β)`: the factor
`A^(2-k)` of `sum_coe_katoEisensteinF_eq_zpow_smul` is `1` in weight two. -/
theorem sum_coe_katoEisensteinF2_eq (A : ℕ) [NeZero A] (a : Fin 2 → ZMod N) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | ZMod.castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      ⇑(katoEisensteinF2 a') = ⇑(katoEisensteinF2 a) := by
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [katoEisensteinF2, FunLike.coe_smul, FunLike.coe_sum, ← Finset.smul_sum]
  rw [ZMod.sum_filter_castHom_sum_stdAddChar_symplectic_smul a fun x ↦ ⇑(katoEisensteinE2 x)]
  simp_rw [coe_katoEisensteinE2_mulCastHom, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **The group action on `E~^(2)`.** For `γ ∈ SL(2, ℤ)`, `E~^(2)_a ∣[2] γ = E~^(2)_(a γ)`, where
`a γ` is the right action of `γ mod N` on the row vector `a`. -/
theorem coe_katoEisensteinE2_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(katoEisensteinE2 a) ∣[(2 : ℤ)] γ =
      ⇑(katoEisensteinE2 (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  rw [coe_katoEisensteinE2, coe_katoEisensteinE2, SL_smul_slash, weightedG2_single_slash]

/-- **The group action on `F^(2)`.** For `γ ∈ SL(2, ℤ)`, `F^(2)_a ∣[2] γ = F^(2)_(a γ)`. -/
theorem coe_katoEisensteinF2_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(katoEisensteinF2 a) ∣[(2 : ℤ)] γ =
      ⇑(katoEisensteinF2 (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  rw [coe_katoEisensteinF2, coe_katoEisensteinF2, SL_smul_slash, weightedG2_slash_apply,
    stdAddChar_symplectic_vecMul_inv]

/-- The constant term of `E~^(2)`: the row `x₀ = 0` of the weight `δ_a - N⁻²`, whose total mass is
zero, gives the row of `E^(2)_(a/N)` minus that of `E^(2)_(0,0)`, with
`L(δ₀, -1) = -N B₂(1) / 2 = -N / 12`. -/
private lemma katoFactorE2_mul_tsum_row_zero (a : Fin 2 → ZMod N) :
    (N : ℂ) ^ 2 / (2 * π * I) ^ 2 * ∑' d : ℤ, ((Pi.single a 1 : (Fin 2 → ZMod N) → ℂ)
      ![0, (d : ZMod N)] - ((N : ℂ) ^ 2)⁻¹) * (d : ℂ) ^ (-2 : ℤ) =
      (if a 0 = 0 then ZMod.LFunction (fun j ↦ ZMod.stdAddChar (a 1 * j)) (-1) else 0) +
        1 / 12 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 := ZMod.hasSum_mul_zpow_neg_LFunction
    (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![0, d]) (k := 2) le_rfl
  have h2 := ZMod.hasSum_mul_zpow_neg_LFunction (fun _ : ZMod N ↦ ((N : ℂ) ^ 2)⁻¹) (k := 2) le_rfl
  norm_num only at h1 h2
  simp_rw [sub_mul]
  rw [(h1.sub h2).tsum_eq]
  have hL1 : (fun j ↦ 𝓕 (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![0, d]) (-j)) =
      fun j ↦ (if a 0 = 0 then 1 else 0) * ZMod.stdAddChar (a 1 * j) := by
    ext j
    rw [dft_singleRow]
    simp [eq_comm]
  have hL2 : (fun j ↦ 𝓕 (fun _ : ZMod N ↦ ((N : ℂ) ^ 2)⁻¹) (-j)) =
      fun j ↦ (N : ℂ)⁻¹ * (Pi.single 0 1 : ZMod N → ℂ) j := by
    ext j
    simp only [ZMod.dft_const, neg_eq_zero, Pi.single_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · simp
  have hL := ZMod.LFunction_single_neg_nat (N := N) one_ne_zero (0 : ZMod N)
  norm_num only at hL
  rw [hL1, hL2, ZMod.LFunction_const_mul, ZMod.LFunction_const_mul, hL, ZMod.val_zero,
    Nat.cast_zero, zero_div, bernoulliFun_two]
  split_ifs <;> (push_cast; field_simp; ring)

/-- The discrete Fourier coefficients of the rows `c` and `-c` of the weight `δ_a - N⁻²`, folded
together as in `qExpansion_weightedG2MF_coeff`: those of `dft_singleRow_fold` at `k = 2`, less the
coefficient `2 / N` of the constant weight at `m = 0`. -/
private lemma dft_singleRow_sub_fold (a : Fin 2 → ZMod N) (c m : ZMod N) :
    𝓕 (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![c, d] - ((N : ℂ) ^ 2)⁻¹ +
      ((Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![-c, -d] - ((N : ℂ) ^ 2)⁻¹)) (-m) =
      (if c = a 0 then ZMod.stdAddChar (a 1 * m) else 0) +
        (if c = -a 0 then ZMod.stdAddChar (-(a 1 * m)) else 0) -
          if m = 0 then (2 : ℂ) / N else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsplit : (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![c, d] -
      ((N : ℂ) ^ 2)⁻¹ + ((Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![-c, -d] - ((N : ℂ) ^ 2)⁻¹)) =
      (fun d ↦ (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![c, d] +
        (-1) ^ 2 * (Pi.single a 1 : (Fin 2 → ZMod N) → ℂ) ![-c, -d]) +
      fun _ ↦ -(2 * ((N : ℂ) ^ 2)⁻¹) := by
    ext d
    simp only [Pi.add_apply]
    ring
  rw [hsplit, map_add, Pi.add_apply, dft_singleRow_fold, ZMod.dft_const]
  simp only [neg_eq_zero, even_two.neg_one_pow, one_mul, smul_eq_mul]
  split_ifs <;> field_simp <;> ring

/-- **The `q`-expansion of `E~^(2)`.** In `q_N = e^{2πiτ/N}`, the constant coefficient of
`E~^(2)_(a/N)` is `L(j ↦ ζ_N^(a₁ j), -1) + 1/12` when `a₀ = 0` and `1/12` otherwise: that of
`E^(2)_(a/N)` as in weight `k ≥ 3`, minus the constant term `ζ(-1) = -1/12` of `E^(2)_(0,0)`. For
`n ≥ 1` the `n`-th coefficient is
`∑_{c m = n} (δ(c ≡ a₀) ζ_N^(a₁ m) + δ(c ≡ -a₀) ζ_N^(-a₁ m) - δ(m ≡ 0) 2 / N) m`, the last term
being the coefficient `2 σ₁(n / N)` of `E^(2)_(0,0)`. -/
theorem qExpansion_katoEisensteinE2_coeff (a : Fin 2 → ZMod N) (n : ℕ) :
    (qExpansion N (katoEisensteinE2 a)).coeff n =
      if n = 0 then
        (if a 0 = 0 then ZMod.LFunction (fun j ↦ ZMod.stdAddChar (a 1 * j)) (-1) else 0) + 1 / 12
      else ∑ x ∈ n.divisorsAntidiagonal,
        ((if (x.1 : ZMod N) = a 0 then ZMod.stdAddChar (a 1 * (x.2 : ZMod N)) else 0) +
          (if (x.1 : ZMod N) = -a 0 then ZMod.stdAddChar (-(a 1 * (x.2 : ZMod N))) else 0) -
            if (x.2 : ZMod N) = 0 then (2 : ℂ) / N else 0) * (x.2 : ℂ) := by
  have hP : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [katoEisensteinE2, FunLike.coe_smul,
    ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos N)) hP, PowerSeries.coeff_smul,
    smul_eq_mul, qExpansion_weightedG2MF_coeff]
  -- the weight `δ_a` has total mass one
  simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
  obtain rfl | hn := eq_or_ne n 0
  · simpa only [↓reduceIte] using katoFactorE2_mul_tsum_row_zero a
  · simp only [hn, ↓reduceIte, dft_singleRow_sub_fold, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    field_simp

/-- **The `q`-expansion of `F^(2)`.** For `a ≠ 0`, in `q_N = e^{2πiτ/N}`, the constant coefficient
of `F^(2)_(a/N)` is `N^(-1) ζ(a₀, -1)`, with the partial zeta function
`ζ(a₀, s) = ∑_{n ≥ 1, n ≡ a₀ mod N} n^(-s)`, and for `n ≥ 1` the `n`-th coefficient is
`N^(-1) ∑_{c m = n} (δ(m ≡ a₀) ζ_N^(a₁ c) + δ(m ≡ -a₀) ζ_N^(-a₁ c)) m`: the formula of weight
`k ≥ 3` at `k = 2`. -/
theorem qExpansion_katoEisensteinF2_coeff {a : Fin 2 → ZMod N} (ha : a ≠ 0) (n : ℕ) :
    (qExpansion N (katoEisensteinF2 a)).coeff n =
      (N : ℂ)⁻¹ * if n = 0 then ZMod.LFunction (Pi.single (a 0) 1) (-1)
      else ∑ x ∈ n.divisorsAntidiagonal,
        ((if (x.2 : ZMod N) = a 0 then ZMod.stdAddChar (a 1 * (x.1 : ZMod N)) else 0) +
          if (x.2 : ZMod N) = -a 0 then ZMod.stdAddChar (-(a 1 * (x.1 : ZMod N))) else 0) *
            (x.2 : ℂ) := by
  have hN : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hF : katoEisensteinF2 a = ((2 * π * I) ^ 2 : ℂ)⁻¹ •
      weightedG2MF (fun x ↦ ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1)) :=
    DFunLike.coe_injective (by rw [FunLike.coe_smul, coe_weightedG2MF, coe_katoEisensteinF2])
  rw [hF, FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos N)) hN,
    PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_weightedG2MF_coeff_of_sum_eq_zero (by simp [ZMod.sum_stdAddChar_symplectic, ha])]
  split_ifs with hn
  · -- the constant term is the series `∑_d ζ_N^(-a₀ d) d^(-2)`, an `L`-value at `-1`
    have hs := ZMod.hasSum_mul_zpow_neg_LFunction (fun d ↦ ZMod.stdAddChar
      (a 1 * (![0, d] : Fin 2 → ZMod N) 0 - a 0 * (![0, d] : Fin 2 → ZMod N) 1)) (k := 2) le_rfl
    norm_num only at hs
    rw [hs.tsum_eq]
    have h : (fun j ↦ 𝓕 (fun d ↦ ZMod.stdAddChar
        (a 1 * (![0, d] : Fin 2 → ZMod N) 0 - a 0 * (![0, d] : Fin 2 → ZMod N) 1)) (-j)) =
        fun j ↦ (N : ℂ) * (Pi.single (a 0) 1 : ZMod N → ℂ) j := by
      ext j
      rw [dft_symplecticRow]
      simp [Pi.single_apply]
    rw [h, ZMod.LFunction_const_mul]
    field_simp
  · -- the folded rows of `dft_symplecticRow_fold` at `k = 2`
    have h (c m : ZMod N) : 𝓕 (fun d ↦ ZMod.stdAddChar
        (a 1 * (![c, d] : Fin 2 → ZMod N) 0 - a 0 * (![c, d] : Fin 2 → ZMod N) 1) +
          ZMod.stdAddChar (a 1 * (![-c, -d] : Fin 2 → ZMod N) 0 -
            a 0 * (![-c, -d] : Fin 2 → ZMod N) 1)) (-m) =
        N * ((if m = a 0 then ZMod.stdAddChar (a 1 * c) else 0) +
          if m = -a 0 then ZMod.stdAddChar (-(a 1 * c)) else 0) := by
      simpa only [even_two.neg_one_pow, one_mul] using dft_symplecticRow_fold 2 a c m
    simp_rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    field_simp

/-- **The constant term of `F^(2)`.** For `a ≠ 0`, the constant coefficient of `F^(2)_(a/N)` is
`-B₂(α) / 2`, where `α = a₀ / N` with `0 ≤ a₀ < N` and `B₂(x) = x² - x + 1/6`. This is minus the
exponent `B₂(α) / 2` of `q` in the product formula for the Siegel function `g_(α,β)`
(`TauCeti.ModularForm.siegelFunction`). -/
theorem qExpansion_katoEisensteinF2_coeff_zero {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    (qExpansion N (katoEisensteinF2 a)).coeff 0 = -(bernoulliFun 2 ((a 0).val / N) : ℂ) / 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hL := ZMod.LFunction_single_neg_nat (N := N) one_ne_zero (a 0)
  norm_num only at hL
  rw [qExpansion_katoEisensteinF2_coeff ha, ite_eq_left rfl, hL]
  field_simp

end TauCeti.EisensteinSeries
