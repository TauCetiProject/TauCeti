/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.Analysis.Polynomial.SupNorm.Basic
public import TauCeti.NumberTheory.NumberField.AdjoinPair

import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Bounds on the house of an algebraic number

This file collects upper bounds on Mathlib's `NumberField.house`, the largest absolute value of the
complex conjugates of an element of a number field, together with the common denominators that
make such bounds available for finitely many algebraic numbers.

Transcendence arguments measure an element `x` of a number field `K` by a *size* `(a, H)`: a
denominator `δ` such that `δ ^ a * x` is an algebraic integer whose house is at most `H`. Products
add exponents and multiply bounds (Mathlib's `NumberField.house_mul_le`, and
`NumberField.house_prod_le_prod_house` for indexed products), sums of elements of a common exponent
add bounds (`NumberField.house_add_le`, `NumberField.house_sum_le_sum_house`), and a `k`-th power
has size `(a k, H ^ k)` (`NumberField.house_pow`). Raising the exponent from `a` to `b` multiplies
the bound by `G ^ (b - a)` for any `G ≥ δ` (`NumberField.house_natCast_pow_mul_le_of_le`); the
integrality of `δ ^ b * x` is that of `δ ^ a * x` times the integer `δ ^ (b - a)`. The house
bounds for products, sums and powers hold for any `δ ∈ K`; raising the exponent is stated for a
natural number `δ`. The integrality half of this bookkeeping holds in any commutative ring
(`IsIntegral.pow_add_mul_mul` and its neighbours), and Liouville's inequality for a number of known
size is `NumberField.one_le_pow_mul_norm_embedding_mul_pow`. These lemmas are the unbundled house
half of the bundled size predicate `AlgSize` in Michail Karatarakis's formalization of Baker's
theorem.

## Main results

* `NumberField.house_le_of_forall_norm_embedding_le`: a uniform upper bound on all complex
  conjugates bounds the house.
* `NumberField.house_le_of_norm_embedding_eq`: if every complex conjugate of `γ` is, up to the
  factor `s ^ d`, the value of an integer polynomial `P` of degree `d` at the corresponding
  conjugate of `g`, then `house γ ≤ s ^ n * ((n + 1) * R ^ n) * H(P)`.
* `NumberField.house_natCast`: the house of a natural number is itself.
* `NumberField.house_prod_le_prod_house`: the house of a finite product is at most the product of
  the houses.
* `NumberField.house_mul_le_of_le`, `NumberField.house_pow_le_of_le`: bounds on the houses of the
  factors of a product, or of the base of a power, bound its house.
* `NumberField.house_finsuppProd_pow_le`: a monomial of total degree at most `d` in elements of
  house at most `C ≥ 1` has house at most `C ^ d`.
* `NumberField.house_pow_add_mul_mul_le`, `NumberField.house_pow_mul_add_le`,
  `NumberField.house_pow_mul_mul_pow_le`, `NumberField.house_pow_mul_sum_le`,
  `NumberField.house_pow_sum_mul_prod_le`: house bounds for products, sums (over a finite set) and
  powers of numbers of known size.
* `NumberField.house_natCast_pow_mul_le_of_le`: raising the exponent of a size.
* `NumberField.exists_natCast_mul_isIntegral_house_le`: finitely many elements of a number field
  have a common denominator `δ ≥ 1` and a bound `G ≥ δ` on the houses of their multiples by `δ`.
* `NumberField.exists_numberField_denominator`: finitely many algebraic numbers in a field of
  characteristic zero lie in a number field inside it, where they have such a common denominator.
* `NumberField.mul_sum_natCast_mul_isIntegral_house_le`,
  `NumberField.pow_sum_mul_prod_pow_isIntegral_house_le`: the sizes of combinations with natural
  coefficients, and of products of powers, of numbers with a common denominator.
* `NumberField.natCast_pow_mul_sum_choose_mul_descFactorial_isIntegral_house_le`: the size of the
  Taylor coefficients of an exponential monomial `(ξ + t) ^ τ * exp (w * t)` with `ξ` and `w` of
  denominator `δ`.

## References

* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, GTM 201, Part D.
* A. Baker, *Transcendental Number Theory*, Chapter 2.
* M. Karatarakis, formalization of Baker's theorem (`mkaratarakis/mathlib4`, branch `baker`,
  commit `1d51891b5be7ceeca95b4583cad39e0681c5e453`,
  `Mathlib/NumberTheory/Transcendental/Baker/AlgSize.lean`, Apache 2.0): the bundled size
  calculus `AlgSize`.
-/

public section

namespace NumberField

open Finset Module Polynomial

/-- If every complex conjugate `φ x` of `x` has norm at most `C` (with `0 ≤ C`), then
`house x ≤ C`. -/
theorem house_le_of_forall_norm_embedding_le {F : Type*} [Field F] [NumberField F] {x : F}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ C) : house x ≤ C := by
  rw [house_eq_sup', ← NNReal.coe_mk C hC, NNReal.coe_le_coe]
  exact Finset.sup'_le Finset.univ_nonempty _ fun φ _ ↦
    NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mk, coe_nnNorm] using h φ)

/-- If every conjugate `σ γ` of `γ` has absolute value `s ^ d * ‖P(σ g)‖`, where `1 ≤ s` and `P` has
degree `d ≤ n`, and `max 1 ‖σ g‖ ≤ R` for every conjugate, then the house of `γ` is at most
`s ^ n * ((n + 1) * R ^ n) * H(P)`. -/
theorem house_le_of_norm_embedding_eq {F : Type*} [Field F] [NumberField F] {g γ : F}
    {R : ℝ} (hR : ∀ σ : F →+* ℂ, max 1 ‖σ g‖ ≤ R) {s : ℝ} (hs1 : 1 ≤ s) {n : ℕ}
    {P : ℤ[X]} (hP : P.natDegree ≤ n)
    (hγ : ∀ σ : F →+* ℂ, ‖σ γ‖ = s ^ P.natDegree * ‖aeval (σ g) P‖) :
    house γ ≤ s ^ n * ((n + 1) * R ^ n) * P.supNorm := by
  have hH := P.supNorm_nonneg
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun φ : F →+* ℂ ↦ ‖φ γ‖₊
  rw [house_eq_sup', hσ, coe_nnNorm, hγ]
  calc s ^ P.natDegree * ‖aeval (σ g) P‖
      ≤ s ^ n * ((n + 1) * P.supNorm * max 1 ‖σ g‖ ^ n) := by
        gcongr
        rw [aeval_def, algebraMap_int_eq, ← eval_map, ← P.supNorm_map (Int.castRingHom ℂ)]
        exact norm_eval_le_add_one_mul_supNorm_mul (natDegree_map_le.trans hP) _
    _ ≤ s ^ n * ((n + 1) * P.supNorm * R ^ n) := by
        gcongr
        exact hR σ
    _ = s ^ n * ((n + 1) * R ^ n) * P.supNorm := by ring

section Size

variable {K : Type*} [Field K] [NumberField K]

/-- The house of a natural number is itself. -/
@[simp]
theorem house_natCast (n : ℕ) : house (n : K) = n := by
  simpa using house_intCast (K := K) n

/-- The house of a product over a finite index set is at most the product of the houses. Mathlib's
`NumberField.house_prod_le` is the case of the product of the elements of a finite subset of
`K`. -/
theorem house_prod_le_prod_house {ι : Type*} (s : Finset ι) (x : ι → K) :
    house (∏ i ∈ s, x i) ≤ ∏ i ∈ s, house (x i) := by
  simpa [house, map_prod] using norm_prod_le s fun i ↦ canonicalEmbedding K (x i)

/-- Bounds on the houses of two factors bound the house of their product. -/
theorem house_mul_le_of_le {x y : K} {X Y : ℝ} (hx : house x ≤ X) (hy : house y ≤ Y) :
    house (x * y) ≤ X * Y :=
  (house_mul_le x y).trans (mul_le_mul hx hy (house_nonneg y) ((house_nonneg x).trans hx))

/-- A bound on the house of `x` bounds the house of its powers. -/
theorem house_pow_le_of_le {x : K} {X : ℝ} (hx : house x ≤ X) (n : ℕ) :
    house (x ^ n) ≤ X ^ n := by
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg x) hx n

/-- A monomial `∏ᵢ xᵢ ^ sᵢ` of total degree at most `d` in elements of house at most `C ≥ 1` has
house at most `C ^ d`. -/
theorem house_finsuppProd_pow_le {ι : Type*} {x : ι → K} {C : ℝ} (hC : 1 ≤ C)
    (hx : ∀ i, house (x i) ≤ C) {s : ι →₀ ℕ} {d : ℕ} (hs : s.degree ≤ d) :
    house (s.prod fun i e ↦ x i ^ e) ≤ C ^ d := by
  rw [Finsupp.prod]
  calc house (∏ i ∈ s.support, x i ^ s i) ≤ ∏ i ∈ s.support, C ^ s i :=
        (house_prod_le_prod_house _ _).trans <| Finset.prod_le_prod₀ (fun _ _ ↦ house_nonneg _)
          fun i _ ↦ house_pow_le_of_le (hx i) _
    _ = C ^ s.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    _ ≤ C ^ d := pow_le_pow_right₀ hC hs

/-- **Raising the exponent of a size.** If `δ ^ a * x` has house at most `H`, `a ≤ b` and `δ ≤ G`,
then `δ ^ b * x` has house at most `G ^ (b - a) * H`. -/
theorem house_natCast_pow_mul_le_of_le {δ a b : ℕ} (hab : a ≤ b) {G H : ℝ} (hδ : δ ≤ G)
    {x : K} (hx : house ((δ : K) ^ a * x) ≤ H) :
    house ((δ : K) ^ b * x) ≤ G ^ (b - a) * H := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((δ : K) ^ a), mul_assoc, ← Nat.cast_pow,
    house_nat_mul, Nat.cast_pow]
  have := house_nonneg ((δ : K) ^ a * x)
  have := (Nat.cast_nonneg δ).trans hδ
  gcongr

section KnownSize

variable {δ α β : K} {a b : ℕ} {H H' : ℝ}

/-- If `δ ^ a * α` has house at most `H`, then `δ ^ (a * k) * α ^ k` has house at most `H ^ k`. -/
theorem house_pow_mul_mul_pow_le (hα : house (δ ^ a * α) ≤ H) (k : ℕ) :
    house (δ ^ (a * k) * α ^ k) ≤ H ^ k := by
  rw [pow_mul, ← mul_pow]
  exact house_pow_le_of_le hα k

/-- If `δ ^ a * f i` has house at most `H i` for every `i ∈ s`, then `δ ^ a * ∑ i ∈ s, f i` has
house at most `∑ i ∈ s, H i`. -/
theorem house_pow_mul_sum_le {ι : Type*} {s : Finset ι} {f : ι → K} {H : ι → ℝ}
    (hf : ∀ i ∈ s, house (δ ^ a * f i) ≤ H i) :
    house (δ ^ a * ∑ i ∈ s, f i) ≤ ∑ i ∈ s, H i := by
  rw [Finset.mul_sum]
  exact (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum hf)

/-- If `δ ^ a * α` has house at most `H` and `δ ^ a * β` has house at most `H'`, then
`δ ^ a * (α + β)` has house at most `H + H'`. -/
theorem house_pow_mul_add_le (hα : house (δ ^ a * α) ≤ H) (hβ : house (δ ^ a * β) ≤ H') :
    house (δ ^ a * (α + β)) ≤ H + H' := by
  simpa [Fin.sum_univ_two] using house_pow_mul_sum_le (s := univ) (f := ![α, β]) (H := ![H, H'])
    (by simp [Fin.forall_fin_two, hα, hβ])

/-- If `δ ^ a i * f i` has house at most `H i` for every `i ∈ s`, then
`δ ^ (∑ i ∈ s, a i) * ∏ i ∈ s, f i` has house at most `∏ i ∈ s, H i`. -/
theorem house_pow_sum_mul_prod_le {ι : Type*} {s : Finset ι} {f : ι → K} {a : ι → ℕ}
    {H : ι → ℝ} (hf : ∀ i ∈ s, house (δ ^ a i * f i) ≤ H i) :
    house (δ ^ (∑ i ∈ s, a i) * ∏ i ∈ s, f i) ≤ ∏ i ∈ s, H i := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact (house_prod_le_prod_house _ _).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ house_nonneg _) hf)

/-- If `δ ^ a * α` has house at most `H` and `δ ^ b * β` has house at most `H'`, then
`δ ^ (a + b) * (α * β)` has house at most `H * H'`. -/
theorem house_pow_add_mul_mul_le (hα : house (δ ^ a * α) ≤ H) (hβ : house (δ ^ b * β) ≤ H') :
    house (δ ^ (a + b) * (α * β)) ≤ H * H' := by
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using
    house_pow_sum_mul_prod_le (s := univ) (f := ![α, β]) (a := ![a, b]) (H := ![H, H'])
      (by simp [Fin.forall_fin_two, hα, hβ])

end KnownSize

/-- **Common denominators.** Finitely many elements `x i` of a number field have a common
denominator `δ ≥ 1`, so that every `δ * x i` is an algebraic integer, and a real bound `G ≥ δ` on
the houses of the `δ * x i`. -/
theorem exists_natCast_mul_isIntegral_house_le {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ δ : ℕ, 1 ≤ δ ∧ ∃ G : ℝ, (δ : ℝ) ≤ G ∧
      ∀ i, IsIntegral ℤ ((δ : K) * x i) ∧ house ((δ : K) * x i) ≤ G := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨y, hy, hint⟩ := exists_integral_multiples ℤ ℚ (L := K) (univ.image x)
  have hδ (i : ι) : IsIntegral ℤ ((y.natAbs : K) * x i) := by
    have h := hint (x i) (mem_image_of_mem x (mem_univ i))
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rwa [hy', Int.cast_natCast] at h
    · rw [hy', Int.cast_neg, Int.cast_natCast, neg_mul] at h
      simpa using h.neg
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, max y.natAbs (∑ i, house ((y.natAbs : K) * x i)),
    le_max_left _ _, fun i ↦ ⟨hδ i, le_max_of_le_right ?_⟩⟩
  exact single_le_sum (fun j _ ↦ house_nonneg ((y.natAbs : K) * x j)) (mem_univ i)

/-- **Algebraic numbers lie in a number field with a common denominator.** Finitely many algebraic
numbers `x i` of a field `Ω` of characteristic zero lie in a number field `F ⊆ Ω` (the proof takes
the field they generate), and as elements `x' i` of `F` they have a common denominator `δ ≥ 1`
and a bound `G ≥ δ` on the houses of the algebraic integers `δ * x' i`. -/
theorem exists_numberField_denominator {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*} [Finite ι]
    (x : ι → Ω) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ (F : IntermediateField ℚ Ω) (_ : NumberField F) (x' : ι → F), (∀ i, (x' i : Ω) = x i) ∧
      ∃ δ : ℕ, 1 ≤ δ ∧ ∃ G : ℝ, (δ : ℝ) ≤ G ∧
        ∀ i, IsIntegral ℤ ((δ : F) * x' i) ∧ house ((δ : F) * x' i) ≤ G := by
  obtain ⟨F, hF, x', hx'⟩ := TauCeti.exists_numberField_comp hx
  exact ⟨F, hF, x', fun i ↦ congr_fun hx' i, exists_natCast_mul_isIntegral_house_le x'⟩

/-! ### Sizes over a common denominator

The lemmas below take numbers `x` with a common denominator `δ` and a bound for the house of
`δ * x`, in the form in which `exists_natCast_mul_isIntegral_house_le` supplies them. -/

section CommonDenominator

/-- **Combinations with natural coefficients.** If every `δ * x i` with `i ∈ s` is an algebraic
integer of house at most `H i`, then for natural numbers `c i` the product
`δ * ∑ i ∈ s, c i * x i` is an algebraic integer of house at most `∑ i ∈ s, c i * H i`. -/
theorem mul_sum_natCast_mul_isIntegral_house_le {ι : Type*} {s : Finset ι} {δ : K} {x : ι → K}
    {H : ι → ℝ} (hx : ∀ i ∈ s, IsIntegral ℤ (δ * x i) ∧ house (δ * x i) ≤ H i) (c : ι → ℕ) :
    IsIntegral ℤ (δ * ∑ i ∈ s, (c i : K) * x i) ∧
      house (δ * ∑ i ∈ s, (c i : K) * x i) ≤ ∑ i ∈ s, c i * H i := by
  have hterm (i : ι) : δ * ((c i : K) * x i) = (c i : K) * (δ * x i) := mul_left_comm _ _ _
  simp only [mul_sum, hterm]
  refine ⟨IsIntegral.sum _ fun i hi ↦ (isIntegral_natCast _).mul (hx i hi).1,
    (house_sum_le_sum_house _ _).trans (sum_le_sum fun i hi ↦ ?_)⟩
  rw [house_nat_mul]
  exact mul_le_mul_of_nonneg_left (hx i hi).2 (Nat.cast_nonneg _)

/-- **Products of powers.** If every `δ * x i` with `i ∈ s` is an algebraic integer of house at
most `H i`, then `δ ^ (∑ i ∈ s, m i) * ∏ i ∈ s, x i ^ m i` is an algebraic integer of house at
most `∏ i ∈ s, H i ^ m i`. -/
theorem pow_sum_mul_prod_pow_isIntegral_house_le {ι : Type*} {s : Finset ι} {δ : K} {x : ι → K}
    {H : ι → ℝ} (hx : ∀ i ∈ s, IsIntegral ℤ (δ * x i) ∧ house (δ * x i) ≤ H i) (m : ι → ℕ) :
    IsIntegral ℤ (δ ^ (∑ i ∈ s, m i) * ∏ i ∈ s, x i ^ m i) ∧
      house (δ ^ (∑ i ∈ s, m i) * ∏ i ∈ s, x i ^ m i) ≤ ∏ i ∈ s, H i ^ m i := by
  have hpow (i : ι) : δ ^ m i * x i ^ m i = (δ * x i) ^ m i := (mul_pow _ _ _).symm
  refine ⟨IsIntegral.pow_sum_mul_prod fun i hi ↦ ?_, house_pow_sum_mul_prod_le fun i hi ↦ ?_⟩
  · rw [hpow]
    exact (hx i hi).1.pow _
  · rw [hpow]
    exact house_pow_le_of_le (hx i hi).2 _

/-- **Taylor coefficients of exponential monomials.** Let `δ` be a natural number such that
`δ * ξ` and `δ * w` are algebraic integers of houses at most `B` and `W`, with `1 ≤ W`. Then
`δ ^ (τ + σ)` times `∑ k ≤ σ, C(τ, k) σ (σ - 1) ⋯ (σ - k + 1) ξ ^ (τ - k) w ^ (σ - k)` is an
algebraic integer of house at most `(δ² σ + B) ^ τ W ^ σ`. The sum is `σ !` times the coefficient
of `t ^ σ` in the expansion of `(ξ + t) ^ τ * exp (w * t)`. -/
theorem natCast_pow_mul_sum_choose_mul_descFactorial_isIntegral_house_le {δ : ℕ} {ξ w : K}
    {B W : ℝ} (hξ : IsIntegral ℤ ((δ : K) * ξ) ∧ house ((δ : K) * ξ) ≤ B)
    (hw : IsIntegral ℤ ((δ : K) * w) ∧ house ((δ : K) * w) ≤ W) (hW : 1 ≤ W) (τ σ : ℕ) :
    IsIntegral ℤ ((δ : K) ^ (τ + σ) * ∑ k ∈ range (σ + 1),
        ((τ.choose k * σ.descFactorial k : ℕ) : K) * ξ ^ (τ - k) * w ^ (σ - k)) ∧
      house ((δ : K) ^ (τ + σ) * ∑ k ∈ range (σ + 1),
        ((τ.choose k * σ.descFactorial k : ℕ) : K) * ξ ^ (τ - k) * w ^ (σ - k)) ≤
        ((δ : ℝ) ^ 2 * σ + B) ^ τ * W ^ σ := by
  have hB : 0 ≤ B := (house_nonneg _).trans hξ.2
  have hterm : ∀ k ∈ range (σ + 1), (δ : K) ^ (τ + σ) *
      (((τ.choose k * σ.descFactorial k : ℕ) : K) * ξ ^ (τ - k) * w ^ (σ - k)) =
        ((τ.choose k * σ.descFactorial k * δ ^ (2 * k) : ℕ) : K) *
          (((δ : K) * ξ) ^ (τ - k) * ((δ : K) * w) ^ (σ - k)) := by
    intro k hk
    obtain hkτ | hkτ := le_or_gt k τ
    · have hτ : τ + σ = 2 * k + (τ - k) + (σ - k) := by
        have := Nat.lt_succ_iff.1 (mem_range.1 hk)
        omega
      rw [hτ]
      push_cast
      ring
    · simp [Nat.choose_eq_zero_of_lt hkτ]
  have hbound : ∀ k ∈ range (σ + 1),
      ((τ.choose k * σ.descFactorial k * δ ^ (2 * k) : ℕ) : ℝ) * (B ^ (τ - k) * W ^ (σ - k)) ≤
        (τ.choose k : ℝ) * σ.descFactorial k * ((δ : ℝ) ^ 2) ^ k * B ^ (τ - k) * W ^ σ := by
    intro k _
    have hWk : W ^ (σ - k) ≤ W ^ σ := pow_le_pow_right₀ hW (Nat.sub_le σ k)
    calc ((τ.choose k * σ.descFactorial k * δ ^ (2 * k) : ℕ) : ℝ) * (B ^ (τ - k) * W ^ (σ - k))
        = (τ.choose k : ℝ) * σ.descFactorial k * ((δ : ℝ) ^ 2) ^ k * B ^ (τ - k) *
          W ^ (σ - k) := by
          push_cast
          ring
      _ ≤ _ := by gcongr
  have hsum := Nat.sum_range_choose_mul_descFactorial_mul_pow_le τ σ (σ + 1)
    (sq_nonneg (δ : ℝ)) hB
  rw [mul_comm (σ : ℝ)] at hsum
  refine ⟨IsIntegral.pow_mul_sum fun k hk ↦ ?_, (house_pow_mul_sum_le fun k hk ↦ ?_).trans
    ((sum_le_sum hbound).trans ?_)⟩
  · rw [hterm k hk]
    exact (isIntegral_natCast _).mul ((hξ.1.pow _).mul (hw.1.pow _))
  · rw [hterm k hk, house_nat_mul]
    exact mul_le_mul_of_nonneg_left
      (house_mul_le_of_le (house_pow_le_of_le hξ.2 _) (house_pow_le_of_le hw.2 _))
      (Nat.cast_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hsum (pow_nonneg (zero_le_one.trans hW) σ)

end CommonDenominator

end Size

end NumberField
