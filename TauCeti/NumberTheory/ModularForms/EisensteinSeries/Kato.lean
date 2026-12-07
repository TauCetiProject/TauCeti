/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Weighted
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Weighted
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.NumberTheory.ModularForms.QExpansion
import TauCeti.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.EvenValues
import TauCeti.NumberTheory.LSeries.ZMod
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Positive

/-!
# Kato's Eisenstein series in weight one and in weight at least three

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
`TauCeti.EisensteinSeries.weightedEisensteinSeries`, and in weight one, and proves the following
properties in weight `k ≥ 3`.

* `E^(k)_(a/N)` is `(-1)^k (k-1)! (2πi)^(-k) N^k` times the sum of `(u τ + v)^(-k)` over the
  integer pairs `(u, v) ≡ a mod N`, and equals the sum over the rational lift displayed above.
  It depends only on `a / N ∈ (ℚ / ℤ)²`: replacing `(N, a)` by `(M N, M a)` does not change it.
* `F^(k)_(a/N)` is `(-1)^k (k-1)! (2πi)^(-k)` times the sum of
  `ζ_N^(a₁ u - a₀ v) (u τ + v)^(-k)` over all integer pairs, and the transform is inverted by
  `E^(k)_(a/N, b/N) = N^(k-2) ∑_{x,y} F^(k)_(x/N, y/N) ζ_N^(b x - a y)`.
* `SL(2, ℤ)` acts on the torsion index through the right action of rows:
  `E^(k)_a ∣[k] γ = E^(k)_(a γ)` and `F^(k)_a ∣[k] γ = F^(k)_(a γ)`.
* The distribution relation: for `A ≥ 1`, the sum of `E^(k)_(α',β')` over the `A²` solutions of
  `A α' = α`, `A β' = β` is `A^k E^(k)_(α,β)`.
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

## Main definitions

* `TauCeti.EisensteinSeries.katoEisensteinE`: the series `E^(k)_(a/N)` in `M_k(Γ(N))`.
* `TauCeti.EisensteinSeries.katoEisensteinF`: the series `F^(k)_(a/N)` in `M_k(Γ(N))`.
* `TauCeti.EisensteinSeries.katoEisensteinE1`, `TauCeti.EisensteinSeries.katoEisensteinF1`: the
  series `E^(1)_(a/N)` and `F^(1)_(a/N)` in `M₁(Γ(N))`.

## Main results

* `TauCeti.EisensteinSeries.katoEisensteinE_intCast_apply`,
  `TauCeti.EisensteinSeries.katoEisensteinE_intCast_apply_eq_tsum_div`: the congruence-class
  sum and the rational lattice sum.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE_mul_level`: independence of the level.
* `TauCeti.EisensteinSeries.coe_katoEisensteinF`: `F^(k)` as a character-weighted lattice sum.
* `TauCeti.EisensteinSeries.katoEisensteinE_eq_sum_katoEisensteinF`: Fourier inversion.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE_slash`,
  `TauCeti.EisensteinSeries.coe_katoEisensteinF_slash`: the `SL(2, ℤ)` action.
* `TauCeti.EisensteinSeries.sum_coe_katoEisensteinE_eq_pow_smul`: the distribution relation.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE_one_zero`: at level one,
  `E^(k)_(0,0) = -(B_k / k) E_k`, with Mathlib's normalized `E_k`.
* `TauCeti.EisensteinSeries.qExpansion_katoEisensteinE_coeff`,
  `TauCeti.EisensteinSeries.qExpansion_katoEisensteinF_coeff`: the `q`-expansions.
* `TauCeti.EisensteinSeries.qExpansion_katoEisensteinE1_coeff`: the `q`-expansion of `E^(1)`.
* `TauCeti.EisensteinSeries.katoEisensteinF1_eq_katoEisensteinE1`: `F^(1) = E^(1)`.
* `TauCeti.EisensteinSeries.katoEisensteinE1_eq_sum_katoEisensteinF1`: Fourier inversion in
  weight one.
* `TauCeti.EisensteinSeries.coe_katoEisensteinE1_slash`,
  `TauCeti.EisensteinSeries.coe_katoEisensteinF1_slash`,
  `TauCeti.EisensteinSeries.katoEisensteinE1_neg`: the `SL(2, ℤ)` action and parity in weight one.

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

open scoped MatrixGroups Nat ZMod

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

/-- **The group action on `F^(k)`.** For `γ ∈ SL(2, ℤ)`, `F^(k)_a ∣[k] γ = F^(k)_(a γ)`. -/
theorem coe_katoEisensteinF_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(katoEisensteinF k hk a) ∣[(k : ℤ)] γ =
      ⇑(katoEisensteinF k hk (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  rw [coe_katoEisensteinF, coe_katoEisensteinF, SL_smul_slash, weightedEisensteinSeries_slash_apply]
  congr 2
  ext x
  -- reindex by `x = (x γ⁻¹) γ`, then use the invariance of the symplectic form
  have hx := (Matrix.SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv
    ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) x _).mp rfl
  rw [← map_inv, inv_inv] at hx
  conv_rhs => rw [hx, Matrix.SpecialLinearGroup.vecMul_symplectic]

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

/-- **Fourier inversion in weight one.**
`E^(1)_(a/N, b/N) = N^(-1) ∑_{x,y ∈ ℤ/N} F^(1)_(x/N, y/N) ζ_N^(b x - a y)`, the inverse transform
`N^(k-2) ∑_x ζ_N^(a₁ x₀ - a₀ x₁) F^(k)_(x/N)` at `k = 1`. -/
theorem katoEisensteinE1_eq_sum_katoEisensteinF1 (a : Fin 2 → ZMod N) :
    katoEisensteinE1 a = (N : ℂ)⁻¹ • ∑ x : Fin 2 → ZMod N,
      ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) • katoEisensteinF1 x := by
  -- unfold `E^(1)_a = F^(1)_a` on the left, then replace each `F^(1)_x` in the sum by `E^(1)_x`
  rw [← katoEisensteinF1_eq_katoEisensteinE1 a, katoEisensteinF1]
  simp_rw [katoEisensteinF1_eq_katoEisensteinE1]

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

/-- **The group action on `F^(1)`.** For `γ ∈ SL(2, ℤ)`, `F^(1)_a ∣[1] γ = F^(1)_(a γ)`. -/
theorem coe_katoEisensteinF1_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(katoEisensteinF1 a) ∣[(1 : ℤ)] γ =
      ⇑(katoEisensteinF1 (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  simp_rw [katoEisensteinF1_eq_katoEisensteinE1, coe_katoEisensteinE1_slash]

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

end TauCeti.EisensteinSeries
