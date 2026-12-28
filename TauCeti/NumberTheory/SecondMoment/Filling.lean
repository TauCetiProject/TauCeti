/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Filling data

Fix a CM field `E` with `f` infinite places and a shape: `ϱ` hyperbolic planes and a finite set
`κ` of `k` indices. Let `G₁` be the unitary group of the split form of `diag(1_κ, -1)` with `ϱ`
hyperbolic planes.

**Filling data** (`TauCeti.SecondMoment.Filling`) consist of a prime `N ≥ 5` and a finite idele
`π` with `π conj(π) = N`; primes `p₀, p₁ ≠ N` and sets of `f` chosen places above them; a
generator `ϖ` of the different with `conj ϖ = -ϖ`; a real `b`; an open free subgroup `K_X` of the
stabiliser of the standard lattice in `U(X₀)(𝔸_f)`, `X₀ = 𝒪_E^κ`; and a Bessel system with
parameters `(b, f)` at each infinite place.

Of the sizes relating `b`, `ϱ`, `k`, `f` and the root discriminant `rd_E`, only
`(200 f k rd_E)¹⁰⁰⁰ ≤ b`, `2^{-ϱ} ≤ b⁻⁶`, `1000 (2ϱ + 2)⁹ ≤ k` and `k ≤ f` are fields. The other
sizes of the source, and the integrality of `π`, are theorems.

## Main definitions

* `TauCeti.SecondMoment.Filling E ϱ κ μ μq`: filling data.
* `TauCeti.SecondMoment.Filling.M`: the level `M = p₀ p₁`.
* `TauCeti.SecondMoment.Filling.kappa`: the real numbers `κ_v = M v(ϖ)/(2πi)`.
* `TauCeti.SecondMoment.Filling.besselDegree`: the product `deg = ∏_v deg_v` of the degrees.
* `TauCeti.SecondMoment.Filling.frameScaleSq`: for `a ≤ ϱ`, the number `κ_v^{2(ϱ - a)}/N`, the
  square of the scale of the `a`-th frame vector at an infinite place `v`.
* `TauCeti.SecondMoment.Filling.frameScaleProd`: the weighted product `Λ` of the frame scale
  squares, `∏_v ∏_{a = 0}^{ϱ} (κ_v^{2(ϱ - a)}/N)^{k + 2(ϱ - a)}`.

## Main results

* `TauCeti.SecondMoment.Filling.π_mem_integralAdeles`: `π` is integral.
* `TauCeti.SecondMoment.Filling.coe_kappa`: `κ_v` is real.
* `TauCeti.SecondMoment.Filling.kappa_ne_zero`: `κ_v ≠ 0`.
* `TauCeti.SecondMoment.Filling.frameScaleSq_pos`, `frameScaleProd_pos`: the squares of the
  frame scales, and the weighted product `Λ` of them, are positive.
* `TauCeti.SecondMoment.Filling.frameScaleSq_eq_kappa`: the frame scale square is
  `κ_v^{2(ϱ - a)}/N`.
* `TauCeti.SecondMoment.Filling.thousand_le_b`, `two_le_b_pow_nine`, `M_mem_Icc`,
  `ten_pow_five_le`, `mul_finrank_le`, `pow_seven_le_card` and their neighbours: the other size
  conditions.

## Implementation notes

The measures `μ` and `μq` on `G₁` are parameters, as in `TauCeti.BesselSystem`: they stand for a
Haar measure of `G₁` and the measure of `U \ G₁`. Freeness reads `Γ ⊓ g K_X g⁻¹ = ⊥` for the
rational points `Γ` and all `g` (`TauCeti.mackeySubgroup`), and `t` vanishes modulo `w` when
`|t_w| < 1`.

## References

* Adapted from `New.Filling`, `New.Filling.M`, `New.Filling.realM`, `New.Filling.realM_ne_zero`,
  `New.Filling.besselDegree`, `New.Filling.frameScaleSq` and `New.Filling.frameScaleProd` in
  `grh-lean` (revision `72fead1`,
  `grh/src/New/Spanning/Unfolding/Setup.lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.SecondMoment

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ϱ : ℕ)
  (κ : Type*) [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))

/-- **Filling data** over the CM field `E`, for `ϱ` hyperbolic planes and the index set `κ` of
`X₀`, with `k = #κ` and `f` the number of infinite places of `E`. -/
@[ext]
structure Filling where
  /-- The prime `N`. -/
  N : ℕ
  /-- `N` is prime. -/
  prime_N : N.Prime
  /-- `5 ≤ N`. -/
  five_le_N : 5 ≤ N
  /-- The finite idele `π`. -/
  π : 𝔸ᶠ[E]ˣ
  /-- `π conj(π) = N`. -/
  π_mul_star : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = N
  /-- At each finite place `w`, `π_w` is a unit, or `w` has norm `N` and `π_{conj w}` is a unit. -/
  π_unit_or (w : HeightOneSpectrum (𝓞 E)) : Valued.v ((π : 𝔸ᶠ[E]) w) = 1 ∨
    Ideal.absNorm w.asIdeal = N ∧ Valued.v ((π : 𝔸ᶠ[E]) w.conjPlace) = 1
  /-- The primes `p₀, p₁`. -/
  p : Fin 2 → ℕ
  /-- `p_i` is prime. -/
  prime_p (i : Fin 2) : (p i).Prime
  /-- `p_i ≠ N`. -/
  p_ne_N (i : Fin 2) : p i ≠ N
  /-- The parameter `b`. -/
  b : ℝ
  /-- `b¹⁰ ≤ p_i`. -/
  pow_ten_le_p (i : Fin 2) : b ^ 10 ≤ p i
  /-- `p_i ≤ b¹¹`. -/
  p_le_pow_eleven (i : Fin 2) : (p i : ℝ) ≤ b ^ 11
  /-- The places chosen for `p_i`. -/
  chosen : Fin 2 → Finset (HeightOneSpectrum (𝓞 E))
  /-- `f` places are chosen for each `p_i`. -/
  card_chosen (i : Fin 2) : (chosen i).card = Fintype.card (InfinitePlace E)
  /-- The places chosen for `p_i` have norm `p_i`. -/
  absNorm_of_mem_chosen {i : Fin 2} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ chosen i → Ideal.absNorm w.asIdeal = p i
  /-- No place is chosen twice. -/
  disjoint_chosen : Disjoint (chosen 0) (chosen 1)
  /-- No conjugate of a chosen place is chosen. -/
  conjPlace_notMem_chosen {i j : Fin 2} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ chosen i → w.conjPlace ∉ chosen j
  /-- `M = p₀ p₁` divides an integral adele `t` exactly when `t` and `conj t` vanish modulo every
  chosen place. -/
  dvd_iff (t : FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    ((p 0 * p 1 : ℕ) : FiniteAdeleRing.integralAdeles (𝓞 E) E) ∣ t ↔
      ∀ i, ∀ w ∈ chosen i, Valued.v ((t : 𝔸ᶠ[E]) w) < 1 ∧ Valued.v (star (t : 𝔸ᶠ[E]) w) < 1
  /-- The generator `ϖ` of the different. -/
  ϖ : 𝓞 E
  /-- `conj ϖ = -ϖ`. -/
  conj_ϖ : ringOfIntegersComplexConj E ϖ = -ϖ
  /-- `ϖ` generates the different of `E`. -/
  differentIdeal_eq : differentIdeal ℤ (𝓞 E) = Ideal.span {ϖ}
  /-- `(200 f k rd_E)¹⁰⁰⁰ ≤ b`. -/
  pow_le_b : (200 * Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E) ^ 1000 ≤ b
  /-- `2^{-ϱ} ≤ b⁻⁶`. -/
  inv_two_pow_le : 2⁻¹ ^ ϱ ≤ b⁻¹ ^ 6
  /-- `1000 (2ϱ + 2)⁹ ≤ k`. -/
  pow_le_card : 1000 * (2 * ϱ + 2) ^ 9 ≤ Fintype.card κ
  /-- `k ≤ f`. -/
  card_le : Fintype.card κ ≤ Fintype.card (InfinitePlace E)
  /-- The level `K_X`. -/
  level : Subgroup (finiteAdelicUnitaryGroup E κ)
  /-- `K_X` is an open subgroup of the stabiliser of the standard lattice. -/
  isUnitaryLevel : IsUnitaryLevel level
  /-- `K_X` is free. -/
  free (g : finiteAdelicUnitaryGroup E κ) :
    mackeySubgroup g level (FramedHermitianSpace.standard E κ).finiteRationalPoints = ⊥
  /-- A Bessel system with parameters `(b, f)` at each infinite place. -/
  besselSystem : InfinitePlace E → BesselSystem ϱ 1 μ μq b (Fintype.card (InfinitePlace E))

namespace Filling

variable {E ϱ κ μ μq} (S : Filling E ϱ κ μ μq)

/-- The level `M = p₀ p₁`. -/
abbrev M : ℕ := S.p 0 * S.p 1

/-- The real number `κ_v = M v(ϖ)/(2πi)`, where `v(ϖ) = Φ.embedding v ϖ` for a CM type `Φ`,
taken as the real part (`TauCeti.SecondMoment.Filling.coe_kappa`). -/
noncomputable def kappa (Φ : CMType E) (v : InfinitePlace E) : ℝ :=
  (S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I)).re

/-- The product `deg = ∏_v deg_v` of the degrees of the Bessel systems. -/
noncomputable def besselDegree : ℝ := ∏ v, (S.besselSystem v).deg

/-- The defining formula of `TauCeti.SecondMoment.Filling.besselDegree`. -/
theorem besselDegree_def : S.besselDegree = ∏ v, (S.besselSystem v).deg :=
  (rfl)

/-- The product of the degrees is positive. -/
theorem besselDegree_pos : 0 < S.besselDegree :=
  Finset.prod_pos fun v _ ↦ (S.besselSystem v).deg_pos

/-- The defining formula of `TauCeti.SecondMoment.Filling.kappa`. -/
theorem kappa_def (Φ : CMType E) (v : InfinitePlace E) :
    S.kappa Φ v = (S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I)).re :=
  (rfl)

/-- `κ_v` is real: it equals `M v(ϖ)/(2πi)`. -/
theorem coe_kappa (Φ : CMType E) (v : InfinitePlace E) :
    (S.kappa Φ v : ℂ) = S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I) := by
  have h : conj (Φ.embedding v (S.ϖ : E)) = -Φ.embedding v (S.ϖ : E) := by
    rw [← complexEmbedding_complexConj, ← coe_ringOfIntegersComplexConj, S.conj_ϖ]
    simp
  rw [kappa, ← Complex.conj_eq_iff_re]
  simp [h, map_ofNat]

/-- The real number `κ_v = M v(ϖ)/(2πi)` is nonzero. -/
theorem kappa_ne_zero (Φ : CMType E) (v : InfinitePlace E) : S.kappa Φ v ≠ 0 := by
  rw [← Complex.ofReal_ne_zero, S.coe_kappa]
  have hϖ : (S.ϖ : E) ≠ 0 :=
    algebraMap_ne_zero_of_differentIdeal_eq_span (K := ℚ) (L := E) S.differentIdeal_eq
  have hM : (S.M : ℂ) ≠ 0 := by
    simp only [Filling.M, Nat.cast_mul, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
    exact ⟨(S.prime_p 0).ne_zero, (S.prime_p 1).ne_zero⟩
  exact div_ne_zero (mul_ne_zero hM ((map_ne_zero _).mpr hϖ)) Complex.two_pi_I_ne_zero

/-- `π` is an integral finite adele. -/
theorem π_mem_integralAdeles : (S.π : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  -- `π_w` is a unit, or `|π_w| = |N|_w` since `π_{conj w}` is a unit.
  refine FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  obtain h | ⟨-, h⟩ := S.π_unit_or w
  · exact h.le
  have hN := congrArg (fun a : 𝔸ᶠ[E] ↦ Valued.v (a w)) S.π_mul_star
  simp only [FiniteAdeleRing.mul_apply, map_mul, FiniteAdeleRing.valued_star_apply, h,
    mul_one] at hN
  rw [hN, ← HeightOneSpectrum.mem_adicCompletionIntegers]
  exact FiniteAdeleRing.mem_integralAdeles.mp
    ((FiniteAdeleRing.integralAdeles _ E).natCast_mem _) w

include S in
/-- `1000 ≤ k`. -/
theorem thousand_le_card : 1000 ≤ Fintype.card κ :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans S.pow_le_card

include S in
/-- The factors of `200 f k rd_E`: `1 ≤ f`, `1000 ≤ k` and `1 ≤ rd_E`. -/
private theorem factors : (1 : ℝ) ≤ Fintype.card (InfinitePlace E) ∧
    (1000 : ℝ) ≤ Fintype.card κ ∧ 1 ≤ rootDiscr E :=
  ⟨by exact_mod_cast Fintype.card_pos, by exact_mod_cast S.thousand_le_card,
    TauCeti.NumberField.one_le_rootDiscr E⟩

/-- The sizes bounded by `b`, proved together. -/
private theorem le_b : 1000 ≤ S.b ∧ (Fintype.card (InfinitePlace E) : ℝ) ≤ S.b / 1000 ∧
    (Fintype.card κ : ℝ) ≤ S.b ∧ rootDiscr E ≤ S.b ∧ (ϱ + 1 : ℝ) ≤ S.b := by
  obtain ⟨hf, hk, hrd⟩ := S.factors
  have := mul_le_mul hf hk (by norm_num) (by positivity)
  have := mul_le_mul hf hrd zero_le_one (by positivity)
  have := mul_le_mul hk hrd (by norm_num) (by positivity)
  have hb := (le_self_pow₀ (by nlinarith) (by norm_num)).trans S.pow_le_b
  have := S.pow_le_card
  have hϱ : (ϱ + 1 : ℝ) ≤ Fintype.card κ := by
    exact_mod_cast (by nlinarith [Nat.le_self_pow (by norm_num : 9 ≠ 0) (2 * ϱ + 2)] :
      ϱ + 1 ≤ Fintype.card κ)
  rw [le_div_iff₀ (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `1000 ≤ b`. -/
theorem thousand_le_b : 1000 ≤ S.b := S.le_b.1

/-- `2 ≤ b⁹`. -/
theorem two_le_b_pow_nine : 2 ≤ S.b ^ 9 :=
  calc (2 : ℝ) ≤ 1000 := by norm_num
    _ ≤ S.b := S.thousand_le_b
    _ ≤ S.b ^ 9 := le_self_pow₀ (by linarith [S.thousand_le_b]) (by norm_num)

/-- `f ≤ b/1000`. -/
theorem card_infinitePlace_le_div : (Fintype.card (InfinitePlace E) : ℝ) ≤ S.b / 1000 := S.le_b.2.1

/-- `k ≤ b`. -/
theorem card_le_b : (Fintype.card κ : ℝ) ≤ S.b := S.le_b.2.2.1

/-- `rd_E ≤ b`. -/
theorem rootDiscr_le_b : rootDiscr E ≤ S.b := S.le_b.2.2.2.1

/-- `ϱ + 1 ≤ b`. -/
theorem succ_le_b : (ϱ + 1 : ℝ) ≤ S.b := S.le_b.2.2.2.2

/-- `b¹⁹ ≤ M ≤ b²³`. -/
theorem M_mem_Icc : (S.M : ℝ) ∈ Set.Icc (S.b ^ 19) (S.b ^ 23) := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have := pow_le_pow_right₀ hb (by norm_num : 19 ≤ 20)
  have := pow_le_pow_right₀ hb (by norm_num : 22 ≤ 23)
  have := S.pow_ten_le_p 0
  have := S.p_le_pow_eleven 1
  push_cast [M]
  constructor <;> nlinarith [S.pow_ten_le_p 1, S.p_le_pow_eleven 0, (S.p 0).cast_nonneg (α := ℝ),
    pow_pos (by linarith : (0 : ℝ) < S.b) 10]

/-- `b⁶ ≤ 2^ϱ`, a restatement of `2^{-ϱ} ≤ b⁻⁶`. -/
theorem pow_six_le_two_pow : S.b ^ 6 ≤ 2 ^ ϱ := by
  have h := S.inv_two_pow_le
  rw [inv_pow, inv_pow] at h
  exact (inv_le_inv₀ (by positivity) (pow_pos (by linarith [S.thousand_le_b]) 6)).mp h

include S in
/-- `10⁵ ≤ ϱ`, a consequence of the size conditions on `b`. -/
theorem ten_pow_five_le : 10 ^ 5 ≤ ϱ := by
  -- `2¹⁰²⁰⁰⁰ ≤ (200 f k rd_E)⁶⁰⁰⁰ ≤ b⁶ ≤ 2^ϱ`.
  obtain ⟨hf, hk, hrd⟩ := S.factors
  have h1 : (2 : ℝ) ^ 17 ≤
      200 * Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E := by
    nlinarith [mul_le_mul hf hk (by norm_num) (by positivity)]
  have h2 : (2 : ℝ) ^ (17 * 1000 * 6) ≤ 2 ^ ϱ := by
    rw [pow_mul, pow_mul]
    exact (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 _).trans S.pow_le_b) 6).trans S.pow_six_le_two_pow
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
  omega

include S in
/-- `(ϱ + 1)[E : ℚ] ≤ 2^{2ϱ}`. -/
theorem mul_finrank_le : (ϱ + 1) * Module.finrank ℚ E ≤ 2 ^ (2 * ϱ) := by
  have hf : Module.finrank ℚ E ≤ 2 * Fintype.card (InfinitePlace E) := by
    grind [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have h2f : (2 * Fintype.card (InfinitePlace E) : ℝ) ≤ 2 ^ ϱ := by
    nlinarith [S.card_infinitePlace_le_div, S.pow_six_le_two_pow,
      le_self_pow₀ hb (by norm_num : (6 : ℕ) ≠ 0)]
  have hϱ : (ϱ + 1 : ℝ) ≤ 2 ^ ϱ := by exact_mod_cast Nat.lt_two_pow_self
  rw [pow_mul', sq]
  exact (Nat.mul_le_mul_left _ hf).trans
    (by exact_mod_cast mul_le_mul hϱ h2f (by positivity) (by positivity))

include S in
/-- With `n = ϱ + 1`: `10¹⁰ n⁴ ≤ n⁶`. -/
theorem ten_pow_mul_pow_four_le : 10 ^ 10 * (ϱ + 1) ^ 4 ≤ (ϱ + 1) ^ 6 := by
  have h2 : 10 ^ 10 ≤ (ϱ + 1) ^ 2 := by nlinarith [S.ten_pow_five_le]
  nlinarith [Nat.zero_le ((ϱ + 1) ^ 4)]

include S in
/-- With `n = ϱ + 1`: `3 n⁶ + 12 ≤ n⁷`. -/
theorem three_mul_pow_six_add_le : 3 * (ϱ + 1) ^ 6 + 12 ≤ (ϱ + 1) ^ 7 := by
  have hϱ := S.ten_pow_five_le
  rw [pow_succ _ 6]
  nlinarith [Nat.one_le_pow 6 (ϱ + 1) (by omega)]

include S in
/-- With `n = ϱ + 1`: `n⁷ ≤ k`. -/
theorem pow_seven_le_card : (ϱ + 1) ^ 7 ≤ Fintype.card κ :=
  ((Nat.pow_le_pow_right (by omega) (by norm_num : 7 ≤ 9)).trans
    ((Nat.pow_le_pow_left (by omega) 9).trans (Nat.le_mul_of_pos_left _ (by norm_num)))).trans
    S.pow_le_card

/-- For `a ≤ ϱ`, the number `(M |ϖ|_v/2π)^{2(ϱ - a)}/N = κ_v^{2(ϱ - a)}/N`
(`TauCeti.SecondMoment.Filling.frameScaleSq_eq_kappa`), the square of the scale of the `a`-th
frame vector at the infinite place `v`. Here `|ϖ|_v = v ϖ` is the absolute value of `ϖ` at the
infinite place `v`, so that `|κ_v| = M |ϖ|_v/2π`. The even exponent makes the value independent
of the CM type used to read off `κ_v`. For `a > ϱ` the natural subtraction `ϱ - a` is `0`, so the
value is `1/N`. -/
noncomputable def frameScaleSq (v : InfinitePlace E) (a : ℕ) : ℝ :=
  (S.M * v (S.ϖ : E) / (2 * Real.pi)) ^ (2 * (ϱ - a)) / S.N

/-- The defining formula of `TauCeti.SecondMoment.Filling.frameScaleSq`. -/
theorem frameScaleSq_def (v : InfinitePlace E) (a : ℕ) :
    S.frameScaleSq v a = (S.M * v (S.ϖ : E) / (2 * Real.pi)) ^ (2 * (ϱ - a)) / S.N :=
  (rfl)

/-- The frame scale square in terms of `κ_v`: for any CM type `Φ`, it is `κ_v^{2(ϱ - a)}/N`. The
value is independent of `Φ`, which enters `κ_v` only through its sign and so is killed by the even
exponent. -/
theorem frameScaleSq_eq_kappa (Φ : CMType E) (v : InfinitePlace E) (a : ℕ) :
    S.frameScaleSq v a = S.kappa Φ v ^ (2 * (ϱ - a)) / S.N := by
  have habs : (S.M : ℝ) * v (S.ϖ : E) / (2 * Real.pi) = |S.kappa Φ v| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, S.coe_kappa, norm_div, norm_mul,
      Φ.norm_embedding_apply]
    simp [Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le, mul_comm, mul_assoc]
  rw [frameScaleSq, habs, (even_two_mul (ϱ - a)).pow_abs]

/-- The square of a frame scale is positive. -/
theorem frameScaleSq_pos (v : InfinitePlace E) (a : ℕ) : 0 < S.frameScaleSq v a := by
  obtain ⟨Φ⟩ := (inferInstance : Nonempty (CMType E))
  rw [S.frameScaleSq_eq_kappa Φ]
  exact div_pos ((even_two_mul _).pow_pos (S.kappa_ne_zero Φ v)) (Nat.cast_pos.mpr S.prime_N.pos)

/-- The weighted product `Λ = ∏_v ∏_{a = 0}^{ϱ} (κ_v^{2(ϱ - a)}/N)^{k + 2(ϱ - a)}` of the frame
scale squares over the infinite places and the `ϱ + 1` frame vectors, where `k = #κ`. -/
noncomputable def frameScaleProd : ℝ :=
  ∏ v : InfinitePlace E, ∏ a : Fin (ϱ + 1),
    S.frameScaleSq v a ^ (Fintype.card κ + 2 * (ϱ - a))

/-- The defining formula of `TauCeti.SecondMoment.Filling.frameScaleProd`. -/
theorem frameScaleProd_def :
    S.frameScaleProd = ∏ v : InfinitePlace E, ∏ a : Fin (ϱ + 1),
      S.frameScaleSq v a ^ (Fintype.card κ + 2 * (ϱ - a)) :=
  (rfl)

/-- The weighted product `Λ` of the frame scale squares is positive. -/
theorem frameScaleProd_pos : 0 < S.frameScaleProd :=
  Finset.prod_pos fun v _ ↦ Finset.prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _

end Filling

end TauCeti.SecondMoment
