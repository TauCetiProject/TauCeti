/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Semiclassical
public import TauCeti.Geometry.Lie.Exponential.BCH.ModelSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.LocalMul

/-!
# The bidifferential coefficients of the star-product expansion

Let `G` be a Lie group modeled on its Lie algebra `E`, a finite-dimensional real inner-product
space, and write `x ∗ y = log (exp x * exp y)` for its local group law in exponential coordinates
(`TauCeti.mulInvariantLocalMul`). The cutoff star product `TauCeti.starProduct` integrates the
character `𝐞 ⟪x ∗ y, η⟫` against the transforms of two symbols. Writing
`{x, y} = x ∗ y - x - y`, this character is `𝐞 ⟪x, η⟫ 𝐞 ⟪y, η⟫ Ω(x, y, η)` with the
**BCH exponential**

`Ω(x, y, η) = 𝐞 ⟪{x, y}, η⟫`

(`TauCeti.bchExp`), and expanding `Ω` in a Taylor series at the origin turns the star product into
the formal series `a ⋆ b ∼ ∑ j, C j (a, b)`, and the rescaled star product into
`a ⋆_h b ∼ ∑ j, h ^ j C j (a, b)`. This file defines the coefficients `C j` and proves that they
are bilinear on inputs of class `C^j`, that `C 0 (a, b) = a b`, their rescaling law, that `C j`
vanishes for `j ≥ 1` on constants and for commutative groups, and the global and semiclassical
symbol orders of `C j`.

The Taylor coefficient of `Ω` of degree `P` in `x`, `Q` in `y` and `k` in `η`
(`TauCeti.bchTaylorCoeff`) is a homogeneous polynomial of degree `k` in `η`. In the monomial
`x ^ α y ^ β η ^ γ` the variable `x` pairs with the Fourier transform of a symbol, so it becomes a
derivative of that symbol: by Fourier inversion, `x ^ α 𝓕 a = (2πi) ^ (-|α|) 𝓕 (∂ ^ α a)`. The
**BCH coefficient** (`TauCeti.bchCoeff`) is accordingly the bidifferential operator

`C j (a, b)(η) = ∑ (2πi) ^ (-(P + Q)) c_{P Q}(η) D ^ P a(η) D ^ Q b(η)`,

where the sum is over `P, Q ≤ j` with `k = P + Q - j ≥ 0`, and `c_{P Q}(η)` is the Taylor
coefficient of multidegree `(P, Q, k)` at `η`, contracted with the derivatives of `a` and `b` in an
orthonormal basis of `E`. The weight `P + Q - k = j` is the power of `h` that the monomial acquires
under the rescaling `x ↦ h x`, `y ↦ h y`, `η ↦ η / h`.

## Main definitions

* `TauCeti.bchExp G`: the BCH exponential `Ω(x, y, η) = 𝐞 ⟪x ∗ y - x - y, η⟫`.
* `TauCeti.bchTaylorCoeff G P Q k u v η`: its Taylor coefficient of multidegree `(P, Q, k)` in the
  directions `u` and `v`, evaluated at `η`.
* `TauCeti.bchCoeff G j a b`: the `j`-th coefficient `C j (a, b)` of the star-product expansion.

## Main results

* `TauCeti.bchTaylorCoeff_smul`, `TauCeti.isGlobalSymbol_bchTaylorCoeff`: the Taylor coefficient
  of degree `k` in `η` is a homogeneous polynomial of degree `k`, hence a symbol of order `k`.
* `TauCeti.bchCoeff_add_left`, `TauCeti.bchCoeff_add_right`, `TauCeti.bchCoeff_smul_left`,
  `TauCeti.bchCoeff_smul_right`: `C j` is bilinear, on inputs that are `C^j` at the point.
* `TauCeti.bchCoeff_zero`: `C 0 (a, b) = a b`.
* `TauCeti.bchCoeff_comp_smul`: `C j (a_h, b_h) = h ^ j (C j (a, b))_h`, where `c_h = c (h • ·)`.
* `TauCeti.bchCoeff_const_left`, `TauCeti.bchCoeff_const_right`: for `j ≥ 1`, `C j (a, b)`
  vanishes when either input is constant, since every term differentiates both inputs.
* `TauCeti.bchCoeff_eq_zero_of_isMulCommutative`: for a commutative group `C j = 0` for `j ≥ 1`,
  since then `{x, y} = 0` near the origin.
* `TauCeti.IsGlobalSymbol.bchCoeff`: `C j` maps `S ^ m₁ × S ^ m₂` to `S ^ (m₁ + m₂ - j)`.
* `TauCeti.IsSemiclassicalSymbol.bchCoeff`: for `δ ≥ 0` and over `h ∈ (0, 1]`, `C j` maps
  `S ^ m₁_δ × S ^ m₂_δ` to `h ^ (-2 δ j) S ^ (m₁ + m₂ - j)_δ`.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  226 (2021), §4.2, (4.3)–(4.6), and §4.5, (4.10)–(4.11).
-/

public section

noncomputable section

open Complex Finset Module Set
open scoped ContDiff FourierTransform InnerProductSpace Manifold Nat Real

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [T2Space G]

/-- The **BCH exponential** `Ω(x, y, η) = 𝐞 ⟪x ∗ y - x - y, η⟫` of `G`, where
`x ∗ y = log (exp x * exp y)` is the local group law `mulInvariantLocalMul` in exponential
coordinates. Its Taylor coefficients at the origin of `E × E` are the coefficients of the
star-product expansion; only its germ at `E × E ∋ (0, 0)` is used, the local group law having no
meaning far from the origin. -/
def bchExp (xy : E × E) (η : E) : ℂ :=
  𝐞 ⟪mulInvariantLocalMul 𝓘(ℝ, E) G xy - xy.1 - xy.2, η⟫_ℝ

/-- Unfolding the BCH exponential. -/
theorem bchExp_def (xy : E × E) (η : E) :
    bchExp G xy η = 𝐞 ⟪mulInvariantLocalMul 𝓘(ℝ, E) G xy - xy.1 - xy.2, η⟫_ℝ :=
  (rfl)

/-- The BCH exponential is `1` at the origin of `E × E`, for every `η`. -/
@[simp]
theorem bchExp_zero (η : E) : bchExp G 0 η = 1 := by
  rw [bchExp_def, ← Prod.mk_zero_zero, mulInvariantLocalMul_zero_zero]
  simp

/-- The BCH exponential is `1` at `η = 0`. -/
@[simp]
theorem bchExp_zero_right (xy : E × E) : bchExp G xy 0 = 1 := by
  simp [bchExp_def]

/-- The **Taylor coefficient** of the BCH exponential `Ω(x, y, η)` at the origin of multidegree
`(P, Q, k)` in `(x, y, η)`, in the `x`-directions `u` and the `y`-directions `v`, as a function of
`η`:

`bchTaylorCoeff G P Q k u v η = (P! Q! k!)⁻¹ D_η ^ k (D_{(x, y)} ^ (P + Q) Ω (0, ·)) (0) (η, …, η)`,

the `(x, y)`-derivative being taken in the directions `(u 1, 0), …, (u P, 0), (0, v 1), …,
(0, v Q)`. It is a homogeneous polynomial of degree `k` in `η`
(`TauCeti.bchTaylorCoeff_smul`). Since `Ω` is smooth near `(0, 0) × E`, the sum
`∑ bchTaylorCoeff G P Q k (e ∘ i) (e ∘ l) η x_i y_l` over index tuples `i`, `l` in an orthonormal
basis `e`, with `x_i = ∏ s, ⟪e (i s), x⟫`, is the part of multidegree `(P, Q, k)` of the Taylor
series of `Ω` at the origin. -/
def bchTaylorCoeff (P Q k : ℕ) (u : Fin P → E) (v : Fin Q → E) (η : E) : ℂ :=
  ((P ! * Q ! * k ! : ℕ) : ℂ)⁻¹ *
    iteratedFDeriv ℝ k (fun ζ ↦ iteratedFDeriv ℝ (P + Q) (fun xy ↦ bchExp G xy ζ) 0
      (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, v i)))) 0 fun _ ↦ η

/-- Unfolding the Taylor coefficient of the BCH exponential. -/
theorem bchTaylorCoeff_def (P Q k : ℕ) (u : Fin P → E) (v : Fin Q → E) (η : E) :
    bchTaylorCoeff G P Q k u v η = ((P ! * Q ! * k ! : ℕ) : ℂ)⁻¹ *
      iteratedFDeriv ℝ k (fun ζ ↦ iteratedFDeriv ℝ (P + Q) (fun xy ↦ bchExp G xy ζ) 0
        (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, v i)))) 0 fun _ ↦ η :=
  (rfl)

/-- The Taylor coefficient of multidegree `(P, Q, k)` is homogeneous of degree `k` in `η`. -/
theorem bchTaylorCoeff_smul (P Q k : ℕ) (u : Fin P → E) (v : Fin Q → E) (h : ℝ) (η : E) :
    bchTaylorCoeff G P Q k u v (h • η) = (h : ℂ) ^ k * bchTaylorCoeff G P Q k u v η := by
  simp only [bchTaylorCoeff_def, ContinuousMultilinearMap.map_smul_univ, prod_const, card_univ,
    Fintype.card_fin, Complex.real_smul, ofReal_pow]
  ring

/-- The Taylor coefficient of multidegree `(P, Q, k)` is a symbol of order `k`: a homogeneous
polynomial of degree `k`. -/
theorem isGlobalSymbol_bchTaylorCoeff (P Q k : ℕ) (u : Fin P → E) (v : Fin Q → E) :
    IsGlobalSymbol k (bchTaylorCoeff G P Q k u v) := by
  rw [funext (bchTaylorCoeff_def G P Q k u v)]
  simpa only [zero_add] using (isGlobalSymbol_const ((P ! * Q ! * k ! : ℕ) : ℂ)⁻¹).mul
    (ContinuousMultilinearMap.isGlobalSymbol_comp_diagonal (iteratedFDeriv ℝ k
      (fun ζ ↦ iteratedFDeriv ℝ (P + Q) (fun xy ↦ bchExp G xy ζ) 0
        (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, v i)))) 0))

/-- The Taylor coefficients of degree `0` in `η` and positive degree in `(x, y)` vanish, since
`Ω(x, y, 0) = 1`. -/
theorem bchTaylorCoeff_degree_zero_eq_zero {P Q : ℕ} (hPQ : P + Q ≠ 0) (u : Fin P → E)
    (v : Fin Q → E) (η : E) : bchTaylorCoeff G P Q 0 u v η = 0 := by
  simp [bchTaylorCoeff_def, iteratedFDeriv_const_of_ne hPQ]

/-- For a commutative group every Taylor coefficient of positive degree in `(x, y)` vanishes,
since `Ω = 1` near the origin of `E × E`. -/
theorem bchTaylorCoeff_eq_zero_of_isMulCommutative [IsMulCommutative G] {P Q : ℕ}
    (hPQ : P + Q ≠ 0) (k : ℕ) (u : Fin P → E) (v : Fin Q → E) (η : E) :
    bchTaylorCoeff G P Q k u v η = 0 := by
  have hΩ (ζ : E) : (fun xy ↦ bchExp G xy ζ) =ᶠ[nhds 0] fun _ ↦ 1 := by
    have h := eventually_mulInvariantLocalMul_eq_add (I := 𝓘(ℝ, E)) (G := G)
    rw [Prod.mk_zero_zero] at h
    filter_upwards [h] with xy hxy
    simp [bchExp_def, hxy]
  have hzero : (fun ζ ↦ iteratedFDeriv ℝ (P + Q) (fun xy ↦ bchExp G xy ζ) 0
      (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, v i)))) = 0 := by
    ext ζ
    simp [((hΩ ζ).iteratedFDeriv ℝ (P + Q)).eq_of_nhds, iteratedFDeriv_const_of_ne hPQ]
  simp [bchTaylorCoeff_def, hzero]

/-- The **`j`-th BCH coefficient** `C j (a, b)` of the star-product expansion
`a ⋆ b ∼ ∑ j, C j (a, b)` of `G` (Nelson–Venkatesh (4.3)–(4.5)), for symbols `a`, `b` written in
the coordinate `η` of `ContRepresentation.quantize`:

`C j (a, b)(η) = ∑_{P, Q ≤ j, j ≤ P + Q} (2πi) ^ (-(P + Q)) ∑_{i, l} c_{P Q k}(η)
  D ^ P a(η) (e ∘ i) D ^ Q b(η) (e ∘ l)`,

with `k = P + Q - j`, `c_{P Q k} = bchTaylorCoeff G P Q k (e ∘ i) (e ∘ l)`, the inner sums over
index tuples `i : Fin P → ι`, `l : Fin Q → ι`, and `e = stdOrthonormalBasis ℝ E`. The contraction
over `i` and `l` substitutes `(2πi) ^ (-1) D a` and `(2πi) ^ (-1) D b` for `x` and `y` in the Taylor
polynomial of `Ω(x, y, η)`: this is the normalization of the imaginary-dual derivative, in which
`x ^ α 𝓕 a = 𝓕 ((2πi) ^ (-|α|) ∂ ^ α a)`. The bounds `P, Q ≤ j`, that is `k ≤ min P Q`, are those
of Nelson–Venkatesh (4.5). -/
def bchCoeff (j : ℕ) (a b : E → ℂ) (η : E) : ℂ :=
  ∑ P ∈ range (j + 1), ∑ Q ∈ range (j + 1), if j ≤ P + Q then
    ((2 * π * I) ^ (P + Q))⁻¹ * ∑ i : Fin P → Fin (finrank ℝ E), ∑ l : Fin Q → Fin (finrank ℝ E),
      bchTaylorCoeff G P Q (P + Q - j) (stdOrthonormalBasis ℝ E ∘ i)
          (stdOrthonormalBasis ℝ E ∘ l) η *
        (iteratedFDeriv ℝ P a η (stdOrthonormalBasis ℝ E ∘ i) *
          iteratedFDeriv ℝ Q b η (stdOrthonormalBasis ℝ E ∘ l))
  else 0

/-- Unfolding the BCH coefficient. -/
theorem bchCoeff_def (j : ℕ) (a b : E → ℂ) (η : E) :
    bchCoeff G j a b η = ∑ P ∈ range (j + 1), ∑ Q ∈ range (j + 1), if j ≤ P + Q then
      ((2 * π * I) ^ (P + Q))⁻¹ * ∑ i : Fin P → Fin (finrank ℝ E),
        ∑ l : Fin Q → Fin (finrank ℝ E),
          bchTaylorCoeff G P Q (P + Q - j) (stdOrthonormalBasis ℝ E ∘ i)
              (stdOrthonormalBasis ℝ E ∘ l) η *
            (iteratedFDeriv ℝ P a η (stdOrthonormalBasis ℝ E ∘ i) *
              iteratedFDeriv ℝ Q b η (stdOrthonormalBasis ℝ E ∘ l))
    else 0 :=
  (rfl)

/-- `C j` is additive in its first argument, at a point where both summands are `C^j`. -/
theorem bchCoeff_add_left {j : ℕ} {a a' : E → ℂ} {η : E} (ha : ContDiffAt ℝ j a η)
    (ha' : ContDiffAt ℝ j a' η) (b : E → ℂ) :
    bchCoeff G j (a + a') b η = bchCoeff G j a b η + bchCoeff G j a' b η := by
  simp only [bchCoeff_def, ← sum_add_distrib]
  refine sum_congr rfl fun P hP ↦ sum_congr rfl fun Q _ ↦ ?_
  have hPj : (P : WithTop ℕ∞) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hP)
  split_ifs
  · simp only [iteratedFDeriv_add_apply (ha.of_le hPj) (ha'.of_le hPj),
      add_apply, add_mul, mul_add, sum_add_distrib]
  · simp

/-- `C j` is additive in its second argument, at a point where both summands are `C^j`. -/
theorem bchCoeff_add_right {j : ℕ} (a : E → ℂ) {b b' : E → ℂ} {η : E} (hb : ContDiffAt ℝ j b η)
    (hb' : ContDiffAt ℝ j b' η) :
    bchCoeff G j a (b + b') η = bchCoeff G j a b η + bchCoeff G j a b' η := by
  simp only [bchCoeff_def, ← sum_add_distrib]
  refine sum_congr rfl fun P _ ↦ sum_congr rfl fun Q hQ ↦ ?_
  have hQj : (Q : WithTop ℕ∞) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hQ)
  split_ifs
  · simp only [iteratedFDeriv_add_apply (hb.of_le hQj) (hb'.of_le hQj),
      add_apply, mul_add, sum_add_distrib]
  · simp

/-- `C j` is homogeneous in its first argument. -/
@[simp]
theorem bchCoeff_smul_left (j : ℕ) (c : ℂ) (a b : E → ℂ) :
    bchCoeff G j (c • a) b = c • bchCoeff G j a b := by
  ext η
  simp only [bchCoeff_def, Pi.smul_def, iteratedFDeriv_fun_const_smul_apply]
  simp only [smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero]
  exact sum_congr rfl fun P _ ↦ sum_congr rfl fun Q _ ↦ if_congr Iff.rfl
    (sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ by ring) rfl

/-- `C j` is homogeneous in its second argument. -/
@[simp]
theorem bchCoeff_smul_right (j : ℕ) (c : ℂ) (a b : E → ℂ) :
    bchCoeff G j a (c • b) = c • bchCoeff G j a b := by
  ext η
  simp only [bchCoeff_def, Pi.smul_def, iteratedFDeriv_fun_const_smul_apply]
  simp only [smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero]
  exact sum_congr rfl fun P _ ↦ sum_congr rfl fun Q _ ↦ if_congr Iff.rfl
    (sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ by ring) rfl

/-- **The leading coefficient is the product**: `C 0 (a, b) = a b`. -/
@[simp]
theorem bchCoeff_zero (a b : E → ℂ) : bchCoeff G 0 a b = a * b := by
  ext η
  simp [bchCoeff_def, bchTaylorCoeff_def]

/-- **Rescaling**: `C j (a_h, b_h) = h ^ j (C j (a, b))_h` for `c_h = c (h • ·)`, since the Taylor
monomials of multidegree `(P, Q, k)` with `P + Q - k = j` scale by `h ^ j` under `x ↦ h x`,
`y ↦ h y`, `η ↦ η / h`. -/
theorem bchCoeff_comp_smul (j : ℕ) (a b : E → ℂ) (h : ℝ) (η : E) :
    bchCoeff G j (fun ζ ↦ a (h • ζ)) (fun ζ ↦ b (h • ζ)) η =
      (h : ℂ) ^ j * bchCoeff G j a b (h • η) := by
  simp only [bchCoeff_def, mul_sum]
  refine sum_congr rfl fun P _ ↦ sum_congr rfl fun Q _ ↦ ?_
  split_ifs with hPQ
  · simp only [iteratedFDeriv_comp_const_smul_apply, bchTaylorCoeff_smul,
      smul_apply, Complex.real_smul, ofReal_pow, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ ?_
    have hpow : (h : ℂ) ^ P * (h : ℂ) ^ Q = (h : ℂ) ^ j * (h : ℂ) ^ (P + Q - j) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hPQ]
    linear_combination (((2 * π * I) ^ (P + Q))⁻¹ *
      bchTaylorCoeff G P Q (P + Q - j) (stdOrthonormalBasis ℝ E ∘ i)
        (stdOrthonormalBasis ℝ E ∘ l) η *
      (iteratedFDeriv ℝ P a (h • η) (stdOrthonormalBasis ℝ E ∘ i) *
        iteratedFDeriv ℝ Q b (h • η) (stdOrthonormalBasis ℝ E ∘ l))) * hpow
  · simp

/-- For `j ≥ 1`, `C j (a, b) = 0` when `a` is constant: every term differentiates `a`, except the
term of degree `0` in `η`, whose Taylor coefficient vanishes. -/
@[simp]
theorem bchCoeff_const_left {j : ℕ} (hj : j ≠ 0) (c : ℂ) (b : E → ℂ) :
    bchCoeff G j (fun _ ↦ c) b = 0 := by
  ext η
  simp only [bchCoeff_def, Pi.zero_apply]
  refine sum_eq_zero fun P _ ↦ sum_eq_zero fun Q hQ ↦ ?_
  split_ifs with hPQ
  · rcases eq_or_ne P 0 with rfl | hP
    · -- For `P = 0` the degree in `η` is `Q - j = 0`.
      have hQj : Q - j = 0 := by simp at hQ; omega
      simp [hQj, bchTaylorCoeff_degree_zero_eq_zero G (show 0 + Q ≠ 0 by omega)]
    · simp [iteratedFDeriv_const_of_ne hP]
  · rfl

/-- For `j ≥ 1`, `C j (a, b) = 0` when `b` is constant: every term differentiates `b`, except the
term of degree `0` in `η`, whose Taylor coefficient vanishes. -/
@[simp]
theorem bchCoeff_const_right {j : ℕ} (hj : j ≠ 0) (a : E → ℂ) (c : ℂ) :
    bchCoeff G j a (fun _ ↦ c) = 0 := by
  ext η
  simp only [bchCoeff_def, Pi.zero_apply]
  refine sum_eq_zero fun P hP ↦ sum_eq_zero fun Q _ ↦ ?_
  split_ifs with hPQ
  · rcases eq_or_ne Q 0 with rfl | hQ
    · -- For `Q = 0` the degree in `η` is `P - j = 0`.
      have hPj : P - j = 0 := by simp at hP; omega
      simp [hPj, bchTaylorCoeff_degree_zero_eq_zero G (show P + 0 ≠ 0 by omega)]
    · simp [iteratedFDeriv_const_of_ne hQ]
  · rfl

/-- **The abelian case**: for a commutative group, `C j = 0` for every `j ≥ 1`, since then
`x ∗ y = x + y` near the origin and the BCH exponential is `1` there. -/
@[simp]
theorem bchCoeff_eq_zero_of_isMulCommutative [IsMulCommutative G] {j : ℕ} (hj : j ≠ 0)
    (a b : E → ℂ) : bchCoeff G j a b = 0 := by
  ext η
  simp only [bchCoeff_def, Pi.zero_apply]
  refine sum_eq_zero fun P _ ↦ sum_eq_zero fun Q _ ↦ ?_
  split_ifs with hPQ
  · simp [bchTaylorCoeff_eq_zero_of_isMulCommutative G (show P + Q ≠ 0 by omega)]
  · rfl

/-- **The symbol orders of the BCH coefficients**: `C j` maps `S ^ m₁ × S ^ m₂` to
`S ^ (m₁ + m₂ - j)` (Nelson–Venkatesh (4.10)). The term of multidegree `(P, Q, k)` is a polynomial
of degree `k` in `η` times derivatives of orders `P` and `Q` of `a` and `b`, of order
`k + (m₁ - P) + (m₂ - Q) = m₁ + m₂ - j`. -/
theorem IsGlobalSymbol.bchCoeff {m₁ m₂ : ℝ} {a b : E → ℂ} (ha : IsGlobalSymbol m₁ a)
    (hb : IsGlobalSymbol m₂ b) (j : ℕ) :
    IsGlobalSymbol (m₁ + m₂ - j) (TauCeti.bchCoeff G j a b) := by
  rw [funext (bchCoeff_def G j a b)]
  refine IsGlobalSymbol.sum _ fun P _ ↦ IsGlobalSymbol.sum _ fun Q _ ↦ ?_
  split_ifs with hPQ
  · have hk : ((P + Q - j : ℕ) : ℝ) + ((m₁ - P) + (m₂ - Q)) = m₁ + m₂ - j := by
      rw [Nat.cast_sub hPQ]
      push_cast
      ring
    rw [← hk]
    -- Each term is a polynomial of degree `k` times a product of derivatives of `a` and `b`.
    have hterm (i : Fin P → Fin (finrank ℝ E)) (l : Fin Q → Fin (finrank ℝ E)) :=
      (isGlobalSymbol_bchTaylorCoeff G P Q (P + Q - j) (stdOrthonormalBasis ℝ E ∘ i)
        (stdOrthonormalBasis ℝ E ∘ l)).mul <|
        (ha.iteratedFDeriv P).bilinear (hb.iteratedFDeriv Q) <|
          (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin P ↦ E) ℂ (stdOrthonormalBasis ℝ E ∘ i))
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin Q ↦ E) ℂ (stdOrthonormalBasis ℝ E ∘ l))
    convert (IsGlobalSymbol.sum univ fun i _ ↦ IsGlobalSymbol.sum univ fun l _ ↦
      hterm i l).const_smul ((2 * π * I) ^ (P + Q))⁻¹ using 2
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply',
      ContinuousMultilinearMap.apply_apply, smul_eq_mul]
  · exact IsGlobalSymbol.zero

/-- The term of multidegree `(P, Q, P + Q - j)` of `h ^ (2 δ j) C j (a h, b h)`, with the weight
`h ^ (2 δ j)` distributed over its factors: `h ^ (δ P)` and `h ^ (δ Q)` go to the derivatives of
`a` and `b`, and the rest, `h ^ (δ (2 j - P - Q)) ≤ 1`, stays in front. -/
private theorem isSemiclassicalSymbol_bchCoeff_term {I : Set ℝ} (hI : I ⊆ Ioc 0 1)
    {δ m₁ m₂ : ℝ} (hδ : 0 ≤ δ) {a b : ℝ → E → ℂ} (ha : IsSemiclassicalSymbol I δ m₁ a)
    (hb : IsSemiclassicalSymbol I δ m₂ b) {j P Q : ℕ} (hP : P ≤ j) (hQ : Q ≤ j)
    (hPQ : j ≤ P + Q) (i : Fin P → Fin (finrank ℝ E)) (l : Fin Q → Fin (finrank ℝ E)) :
    IsSemiclassicalSymbol I δ (m₁ + m₂ - j) fun h η ↦ h ^ (δ * (2 * j - P - Q)) •
      (bchTaylorCoeff G P Q (P + Q - j) (stdOrthonormalBasis ℝ E ∘ i)
          (stdOrthonormalBasis ℝ E ∘ l) η *
        ((h ^ (δ * P) • iteratedFDeriv ℝ P (a h) η) (stdOrthonormalBasis ℝ E ∘ i) *
          (h ^ (δ * Q) • iteratedFDeriv ℝ Q (b h) η) (stdOrthonormalBasis ℝ E ∘ l))) := by
  have hI₀ : I ⊆ Ioi 0 := fun h hh ↦ (hI hh).1
  have hk : (0 : ℝ) + (((P + Q - j : ℕ) : ℝ) + ((m₁ - P) + (m₂ - Q))) = m₁ + m₂ - j := by
    rw [Nat.cast_sub hPQ]
    push_cast
    ring
  rw [← hk]
  have hw : IsSemiclassicalSymbol I δ 0 fun h (_ : E) ↦ h ^ (δ * (2 * j - P - Q)) := by
    refine isSemiclassicalSymbol_const_of_norm_le (C := 1) fun h hh ↦ ?_
    have h2 : (0 : ℝ) ≤ 2 * j - P - Q := by
      have : (P : ℝ) ≤ j := by exact_mod_cast hP
      have : (Q : ℝ) ≤ j := by exact_mod_cast hQ
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hI hh).1.le _)]
    exact Real.rpow_le_one (hI hh).1.le (hI hh).2 (mul_nonneg hδ h2)
  convert hw.smul (𝕜 := ℝ) (((isGlobalSymbol_bchTaylorCoeff G P Q (P + Q - j)
      (stdOrthonormalBasis ℝ E ∘ i) (stdOrthonormalBasis ℝ E ∘ l)).isSemiclassicalSymbol_const
        (fun h hh ↦ ⟨(hI hh).1.le, (hI hh).2⟩) hδ).mul
      ((ha.iteratedFDeriv hI₀ P).bilinear (hb.iteratedFDeriv hI₀ Q) hI₀ <|
        (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin P ↦ E) ℂ (stdOrthonormalBasis ℝ E ∘ i))
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin Q ↦ E) ℂ
            (stdOrthonormalBasis ℝ E ∘ l))) hI₀) hI₀ using 1
  ext h η
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply',
    ContinuousMultilinearMap.apply_apply]

/-- **The semiclassical orders of the BCH coefficients**: for `δ ≥ 0` and over parameters
`h ∈ (0, 1]`, `C j` maps `S ^ m₁_δ × S ^ m₂_δ` to `h ^ (-2 δ j) S ^ (m₁ + m₂ - j)_δ`
(Nelson–Venkatesh (4.11)), that is, `h ↦ h ^ (2 δ j) C j (a h, b h)` lies in
`S ^ (m₁ + m₂ - j)_δ`. The term of multidegree `(P, Q, k)` differentiates `a` and `b` `P` and `Q`
times, costing `h ^ (-δ (P + Q))`, and `P, Q ≤ j`. -/
theorem IsSemiclassicalSymbol.bchCoeff {I : Set ℝ} (hI : I ⊆ Ioc 0 1) {δ m₁ m₂ : ℝ}
    (hδ : 0 ≤ δ) {a b : ℝ → E → ℂ} (ha : IsSemiclassicalSymbol I δ m₁ a)
    (hb : IsSemiclassicalSymbol I δ m₂ b) (j : ℕ) :
    IsSemiclassicalSymbol I δ (m₁ + m₂ - j) fun h η ↦
      h ^ (2 * δ * j) • TauCeti.bchCoeff G j (a h) (b h) η := by
  have hfam : IsSemiclassicalSymbol I δ (m₁ + m₂ - j) fun h η ↦
      ∑ P ∈ range (j + 1), ∑ Q ∈ range (j + 1), if j ≤ P + Q then
        ((2 * π * Complex.I) ^ (P + Q))⁻¹ • ∑ i : Fin P → Fin (finrank ℝ E),
          ∑ l : Fin Q → Fin (finrank ℝ E), h ^ (δ * (2 * j - P - Q)) •
            (bchTaylorCoeff G P Q (P + Q - j) (stdOrthonormalBasis ℝ E ∘ i)
                (stdOrthonormalBasis ℝ E ∘ l) η *
              ((h ^ (δ * P) • _root_.iteratedFDeriv ℝ P (a h) η) (stdOrthonormalBasis ℝ E ∘ i) *
                (h ^ (δ * Q) • _root_.iteratedFDeriv ℝ Q (b h) η) (stdOrthonormalBasis ℝ E ∘ l)))
      else 0 := by
    refine IsSemiclassicalSymbol.sum _ fun P hP ↦ IsSemiclassicalSymbol.sum _ fun Q hQ ↦ ?_
    split_ifs with hPQ
    · rw [Finset.mem_range, Nat.lt_succ_iff] at hP hQ
      exact (IsSemiclassicalSymbol.sum univ fun i _ ↦ IsSemiclassicalSymbol.sum univ fun l _ ↦
        isSemiclassicalSymbol_bchCoeff_term G hI hδ ha hb hP hQ hPQ i l).const_smul _
    · exact IsSemiclassicalSymbol.zero
  -- For `h ∈ (0, 1]` the weights recombine:
  -- `h ^ (δ (2 j - P - Q)) h ^ (δ P) h ^ (δ Q) = h ^ (2 δ j)`.
  refine hfam.congr fun h hh ↦ funext fun η ↦ ?_
  simp only [bchCoeff_def, smul_sum, smul_ite, smul_zero]
  refine sum_congr rfl fun P _ ↦ sum_congr rfl fun Q _ ↦ if_congr Iff.rfl ?_ rfl
  simp only [smul_apply, Complex.real_smul, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ ?_
  have hpow : h ^ (δ * (2 * j - P - Q)) * (h ^ (δ * P) * h ^ (δ * Q)) = h ^ (2 * δ * j) := by
    simp only [← Real.rpow_add (hI hh).1]
    ring_nf
  rw [← hpow, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

end TauCeti
