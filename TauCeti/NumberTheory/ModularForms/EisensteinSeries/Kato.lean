/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Weighted
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Kato's Eisenstein series in weight at least three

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
`TauCeti.EisensteinSeries.weightedEisensteinSeries`, and proves the following properties.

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

## Main definitions

* `TauCeti.EisensteinSeries.katoEisensteinE`: the series `E^(k)_(a/N)` in `M_k(Γ(N))`.
* `TauCeti.EisensteinSeries.katoEisensteinF`: the series `F^(k)_(a/N)` in `M_k(Γ(N))`.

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

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §3: the definitions 3.2–3.6, Lemma 3.7 (the group action and the distribution relation)
  and the analytic description 3.8.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §4.2, for the lattice sums over
  a congruence class.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix CongruenceSubgroup Complex Real
open _root_.EisensteinSeries

open scoped MatrixGroups Nat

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

/-- The symplectic characters of `(ℤ/N)²` are orthogonal: `x ↦ ζ_N^(a₁ x₀ - a₀ x₁)` pairs with
`x ↦ ζ_N^(x₁ y₀ - x₀ y₁)` to `N²` if `y = a` and to `0` otherwise. -/
private lemma sum_stdAddChar_symplectic_mul (a y : Fin 2 → ZMod N) :
    ∑ x : Fin 2 → ZMod N,
      ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) * ZMod.stdAddChar (x 1 * y 0 - x 0 * y 1) =
        if y = a then (N : ℂ) ^ 2 else 0 := by
  have hsplit (x : Fin 2 → ZMod N) :
      ZMod.stdAddChar (a 1 * x 0 - a 0 * x 1) * ZMod.stdAddChar (x 1 * y 0 - x 0 * y 1) =
        ZMod.stdAddChar (x 0 * (a 1 - y 1)) * ZMod.stdAddChar (x 1 * (y 0 - a 0)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    ring_nf
  have hψ := ZMod.isPrimitive_stdAddChar N
  simp_rw [hsplit]
  rw [← (piFinTwoEquiv fun _ ↦ ZMod N).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ hψ, AddChar.sum_mulShift _ hψ, ZMod.card]
  have hya : y = a ↔ a 1 - y 1 = 0 ∧ y 0 - a 0 = 0 := by
    simp only [sub_eq_zero]
    refine ⟨by rintro rfl; simp, fun ⟨h1, h0⟩ ↦ ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  by_cases h1 : a 1 - y 1 = 0 <;> by_cases h0 : y 0 - a 0 = 0 <;> simp [hya, h0, h1, sq]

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
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_stdAddChar_symplectic_mul,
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

/-- The symplectic form `(u, v) ↦ u₁ v₀ - u₀ v₁` on `R²` is invariant under `SL(2, R)`. -/
private lemma vecMul_symplectic {R : Type*} [CommRing R] (g : SL(2, R)) (u v : Fin 2 → R) :
    (u ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 1 * (v ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 0 -
        (u ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 0 * (v ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 1 =
      u 1 * v 0 - u 0 * v 1 := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 1 * v 0 - u 0 * v 1) * hdet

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
  conv_rhs => rw [hx, vecMul_symplectic]

/-! ### Level one -/

/-- Kato's normalizing factor against the Riemann zeta value: for even `k ≥ 2`,
`(-1)^k (k-1)! (2πi)^(-k) · 2 ζ(k) = -B_k / k`, that is, `ζ(1 - k) = -B_k / k`. The computation
follows the private `eisensteinSeries_coeff_identity` in Mathlib's
`Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean`. -/
private lemma neg_one_pow_mul_factorial_div_mul_riemannZeta (hk2 : Even k) (hk0 : k ≠ 0) :
    (-1) ^ k * (k - 1)! / (2 * π * I) ^ k * (2 * riemannZeta k) = -(bernoulli k / k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (m + 1) := ⟨k / 2 - 1, by grind⟩
  rw [Nat.cast_mul 2 (m + 1), Nat.cast_two, riemannZeta_two_mul_nat (by omega),
    show (2 * (m + 1))! = 2 * (m + 1) * (2 * m + 1)! by grind [Nat.factorial_succ],
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, mul_pow, mul_pow, pow_mul I, I_sq]
  norm_cast
  simp [field]
  grind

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
    weightedEisensteinSeries_def, ← neg_one_pow_mul_factorial_div_mul_riemannZeta k hk2 (by omega)]
  simp only [one_mul, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z]
  push_cast
  ring

/-- Kato's normalization at level one and weight four: `E^(4)_(0,0) = E₄ / 120`, the constant
term being `ζ(-3) = 1 / 120`. -/
theorem coe_katoEisensteinE_one_four :
    ⇑(katoEisensteinE (N := 1) 4 (by norm_num) 0) = (1 / 120 : ℂ) • ⇑ModularForm.E₄ := by
  rw [coe_katoEisensteinE_one_zero, bernoulli_four]
  norm_num

end TauCeti.EisensteinSeries
