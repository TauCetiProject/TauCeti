/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Half-integer characteristics and parity of theta functions

For integer vectors `a, b : ι → ℤ`, the theta function with the half-integer characteristic
`(a/2, b/2)` has the parity `θ[a/2, b/2](−z|Ω) = (−1)^{a·b} θ[a/2, b/2](z|Ω)`, for every matrix
`Ω` (the series being totalized). The characteristics with `aᵢ, bᵢ ∈ {0, 1}` are called even or
odd according to the parity of `a·b`; the theta constants `θ[a/2, b/2](0|Ω)` of the odd ones
vanish. Of the `4^g` such characteristics, `2^{g−1}(2^g + 1)` are even and `2^{g−1}(2^g − 1)` are
odd (the even count needs `g ≥ 1`: in genus zero the one characteristic is even).

When the quadratic form of `Im Ω` is positive on nonzero real vectors, in particular on the Siegel
upper half space, no theta function with characteristic vanishes identically: restricted to real
`z` it is an absolutely convergent Fourier series with nonzero coefficients. So for `g ≥ 1`
exactly `2^{g−1}(2^g + 1)` of the functions `θ[a/2, b/2](·|Ω)` are even.

## Main results

* `TauCeti.riemannThetaChar_neg_neg`: `θ[−a, −b](−z|Ω) = θ[a, b](z|Ω)`.
* `TauCeti.riemannThetaChar_add_int`: for integer vectors `m, m′`,
  `θ[a + m, b + m′](z|Ω) = e^{2πi a·m′} θ[a, b](z|Ω)`.
* `TauCeti.riemannThetaChar_neg_int_div_two`: `θ[a/2, b/2](−z|Ω) = (−1)^{a·b} θ[a/2, b/2](z|Ω)`
  for integer vectors `a, b`.
* `TauCeti.riemannThetaChar_neg`: the same for `a, b ∈ {0, 1}^g`, with the sign
  `(−1)^{∑ aᵢbᵢ}`.
* `TauCeti.riemannThetaChar_zero_eq_zero_of_odd`: the odd theta constants `θ[a/2, b/2](0|Ω)`,
  for integer vectors `a, b` with `a·b` odd, vanish.
* `TauCeti.card_even_halfCharacteristics`, `TauCeti.card_odd_halfCharacteristics`: the numbers of
  even and odd characteristics.
* `TauCeti.exists_riemannThetaChar_ne_zero`: a theta function with characteristic does not vanish
  identically when the quadratic form of `Im Ω` is positive.
* `TauCeti.riemannThetaChar_neg_eq_iff_even`: for such `Ω` and integer vectors `a, b`,
  `θ[a/2, b/2](·|Ω)` is even exactly when `a·b` is even.
* `TauCeti.card_even_riemannThetaChar`: for `g ≥ 1` exactly `2^{g−1}(2^g + 1)` of the functions
  `θ[a/2, b/2](·|Ω)`, `a, b ∈ {0, 1}^g`, are even.

The parity law and the counts are adapted from `DLMF/RiemannTheta/Basic/Periodicity.lean`
(`riemannThetaChar_neg_half`) and `DLMF/RiemannTheta/CharacteristicParity.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II §1, p. 123, and §3, p. 169.
* J.-I. Igusa, *Theta Functions*, Springer, 1972, Ch. I §10 (0.1), p. 49.
* E. Freitag, *Complex Analysis*, Springer, 2005, Ch. VII, Lemma 7.1, p. 454.
* NIST *Digital Library of Mathematical Functions*, 21.3.6, <https://dlmf.nist.gov/21.3>.
-/

public section

open Complex Matrix
open scoped Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### Changing the characteristic -/

/-- Negating the characteristic and the argument leaves the theta function unchanged:
`θ[−a, −b](−z|Ω) = θ[a, b](z|Ω)`, for every matrix `Ω`. -/
theorem riemannThetaChar_neg_neg (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaChar (-a) (-b) (-z) Ω = riemannThetaChar a b z Ω := by
  rw [riemannThetaChar_def, riemannThetaChar_def, ← (Equiv.neg (ι → ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hu : (fun i ↦ (((-n) i : ℤ) : ℂ) + (((-a) i : ℝ) : ℂ)) = -fun i ↦ (n i : ℂ) + a i := by
    funext i
    simp only [Pi.neg_apply, Int.cast_neg, ofReal_neg, neg_add]
  have hw : (fun i ↦ (-z) i + (((-b) i : ℝ) : ℂ)) = -fun i ↦ z i + b i := by
    funext i
    simp only [Pi.neg_apply, ofReal_neg, neg_add]
  simp only [Equiv.neg_apply, riemannThetaCharTerm_def, hu, hw, mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-- Shifting the characteristic by integer vectors `m, m′` multiplies the theta function by
`e^{2πi a·m′}`; the shift `m` of the first entry contributes no factor:
`θ[a + m, b + m′](z|Ω) = e^{2πi a·m′} θ[a, b](z|Ω)`, for every matrix `Ω`. -/
theorem riemannThetaChar_add_int (a b : ι → ℝ) (m m' : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaChar (fun i ↦ a i + m i) (fun i ↦ b i + m' i) z Ω =
      cexp (2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ intVec m')) * riemannThetaChar a b z Ω := by
  rw [riemannThetaChar_def, riemannThetaChar_def, ← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  set A : ι → ℂ := fun i ↦ (a i : ℂ)
  have hu : (fun i ↦ (n i : ℂ) + ((a i + m i : ℝ) : ℂ)) = intVec (n + m) + A := by
    funext i
    simp only [Pi.add_apply, intVec_apply, Int.cast_add, ofReal_add, ofReal_intCast, A]
    ring
  have hu' : (fun i ↦ (((n + m) i : ℤ) : ℂ) + (a i : ℂ)) = intVec (n + m) + A := by
    funext i
    simp only [Pi.add_apply, intVec_apply, A]
  have hw : (fun i ↦ z i + ((b i + m' i : ℝ) : ℂ)) = (fun i ↦ z i + b i) + intVec m' := by
    funext i
    simp only [Pi.add_apply, intVec_apply, ofReal_add, ofReal_intCast]
    ring
  simp only [Equiv.coe_addRight, riemannThetaCharTerm_def, hu, hu', hw, ← exp_add]
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨(n + m) ⬝ᵥ m', ?_⟩
  simp only [dotProduct_add, add_dotProduct, intVec_dotProduct_intVec]
  ring

/-! ### Parity of half-integer characteristics -/

/-- **Parity** of a theta function with half-integer characteristic: for integer vectors `a, b`,
`θ[a/2, b/2](−z|Ω) = (−1)^{a·b} θ[a/2, b/2](z|Ω)`, for every matrix `Ω` (Igusa, Ch. I §10 (0.1);
DLMF 21.3.6, which takes `aᵢ, bᵢ ∈ {0, 1}`). -/
theorem riemannThetaChar_neg_int_div_two (a b : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) (-z) Ω =
      (-1) ^ (a ⬝ᵥ b) *
        riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) z Ω := by
  set α : ι → ℝ := fun i ↦ (a i : ℝ) / 2
  set β : ι → ℝ := fun i ↦ (b i : ℝ) / 2
  have hα : -α = fun i ↦ α i + ((-a) i : ℤ) := by
    funext i
    simp only [Pi.neg_apply, Int.cast_neg, α]
    ring
  have hβ : -β = fun i ↦ β i + ((-b) i : ℤ) := by
    funext i
    simp only [Pi.neg_apply, Int.cast_neg, β]
    ring
  rw [← riemannThetaChar_neg_neg α β (-z), neg_neg, hα, hβ, riemannThetaChar_add_int]
  congr 1
  rw [← exp_pi_mul_I, ← exp_intCast_mul, exp_eq_exp_iff_exists_int]
  refine ⟨-(a ⬝ᵥ b), ?_⟩
  simp only [dotProduct, intVec_apply, Pi.neg_apply, α, Int.cast_neg, Int.cast_sum,
    Int.cast_mul, ofReal_div, ofReal_intCast, ofReal_ofNat, Finset.mul_sum]
  rw [neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Parity** of a theta function with half-integer characteristic: for `a, b ∈ {0, 1}^g`,
`θ[a/2, b/2](−z|Ω) = (−1)^{a·b} θ[a/2, b/2](z|Ω)`, for every matrix `Ω` (Igusa, Ch. I §10 (0.1);
DLMF 21.3.6). -/
theorem riemannThetaChar_neg (a b : ι → Fin 2) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) (-z) Ω =
      (-1) ^ (∑ i, (a i : ℕ) * (b i : ℕ)) *
        riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) z Ω := by
  have h := riemannThetaChar_neg_int_div_two (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) z Ω
  simpa only [dotProduct, ← Nat.cast_mul, ← Nat.cast_sum, zpow_natCast, Int.cast_natCast] using h

/-- The **odd theta constants vanish**: for integer vectors `a, b` with `a·b` odd,
`θ[a/2, b/2](0|Ω) = 0`, for every matrix `Ω` (Freitag, Ch. VII, Lemma 7.1, which takes
`aᵢ, bᵢ ∈ {0, 1}`). -/
theorem riemannThetaChar_zero_eq_zero_of_odd {a b : ι → ℤ} (hab : Odd (a ⬝ᵥ b))
    (Ω : Matrix ι ι ℂ) :
    riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) 0 Ω = 0 := by
  have h := riemannThetaChar_neg_int_div_two a b 0 Ω
  rw [neg_zero, hab.neg_one_zpow, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h

/-! ### Counting even and odd characteristics -/

/-- The signs `(−1)^{a·b}` of the `4^g` characteristics `a, b ∈ {0, 1}^g` add up to `2^g`. -/
private theorem sum_neg_one_pow_sum_mul [DecidableEq ι] :
    ∑ ab : (ι → Fin 2) × (ι → Fin 2), (-1 : ℤ) ^ (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ)) =
      2 ^ Fintype.card ι := by
  calc ∑ ab : (ι → Fin 2) × (ι → Fin 2), (-1 : ℤ) ^ (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))
      = ∑ a : ι → Fin 2, ∏ i, ∑ c : Fin 2, (-1 : ℤ) ^ ((a i : ℕ) * (c : ℕ)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        simp only [Finset.prod_pow_eq_pow_sum]
    _ = ∏ _i : ι, ∑ d : Fin 2, ∑ c : Fin 2, (-1 : ℤ) ^ ((d : ℕ) * (c : ℕ)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = 2 ^ Fintype.card ι := by
        simp [Fin.sum_univ_two]

/-- The numbers `E` and `O` of even and odd characteristics `a, b ∈ {0, 1}^g` satisfy
`E + O = (2^g)^2 = 4^g` and `E − O = 2^g`. -/
private theorem card_even_halfCharacteristics_add_sub :
    (Nat.card {ab : (ι → Fin 2) × (ι → Fin 2) // Even (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))} : ℤ) +
        Nat.card {ab : (ι → Fin 2) × (ι → Fin 2) // Odd (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))} =
      (2 ^ Fintype.card ι) ^ 2 ∧
    (Nat.card {ab : (ι → Fin 2) × (ι → Fin 2) // Even (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))} : ℤ) -
        Nat.card {ab : (ι → Fin 2) × (ι → Fin 2) // Odd (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))} =
      2 ^ Fintype.card ι := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.not_even_iff_odd]
  refine ⟨?_, ?_⟩
  · rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    simp [Fintype.card_prod, sq]
  · rw [← sum_neg_one_pow_sum_mul, ← Finset.sum_filter_add_sum_filter_not _
      fun ab : (ι → Fin 2) × (ι → Fin 2) ↦ Even (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))]
    rw [Finset.sum_congr rfl fun ab hab ↦ (Finset.mem_filter.1 hab).2.neg_one_pow,
      Finset.sum_congr rfl fun ab hab ↦
        (Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hab).2).neg_one_pow]
    simp [sub_eq_add_neg]

variable (ι) in
/-- Of the `4^g` characteristics `a, b ∈ {0, 1}^g`, `2^{g−1}(2^g + 1)` are **even**, that is, have
`a·b` even, provided `g ≥ 1` (Mumford, Ch. II §3, p. 169). In genus zero the one characteristic
is even. -/
theorem card_even_halfCharacteristics [Nonempty ι] :
    Nat.card {ab : (ι → Fin 2) × (ι → Fin 2) // Even (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))} =
      2 ^ (Fintype.card ι - 1) * (2 ^ Fintype.card ι + 1) := by
  obtain ⟨h₁, h₂⟩ := card_even_halfCharacteristics_add_sub (ι := ι)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  rw [hk, pow_succ] at h₁ h₂
  rw [hk, Nat.add_sub_cancel, pow_succ]
  zify
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  linear_combination h₁ + h₂

variable (ι) in
/-- Of the `4^g` characteristics `a, b ∈ {0, 1}^g`, `2^{g−1}(2^g − 1)` are **odd**, that is, have
`a·b` odd (Mumford, Ch. II §3, p. 169); in genus zero there is none. -/
theorem card_odd_halfCharacteristics :
    Nat.card {ab : (ι → Fin 2) × (ι → Fin 2) // Odd (∑ i, (ab.1 i : ℕ) * (ab.2 i : ℕ))} =
      2 ^ (Fintype.card ι - 1) * (2 ^ Fintype.card ι - 1) := by
  obtain ⟨h₁, h₂⟩ := card_even_halfCharacteristics_add_sub (ι := ι)
  cases hk : Fintype.card ι with
  | zero =>
    rw [hk] at h₁ h₂
    norm_num at h₁ h₂ ⊢
    omega
  | succ k =>
    rw [hk, pow_succ] at h₁ h₂
    rw [Nat.add_sub_cancel]
    zify [Nat.one_le_two_pow]
    rw [pow_succ]
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination h₁ - h₂

/-! ### Nonvanishing -/

/-- On real arguments a term of the theta series is a Fourier monomial of the unit torus, times
the factor `e^{2πi a·x}` common to all terms. -/
private theorem riemannThetaCharTerm_ofReal (a b : ι → ℝ) (Ω : Matrix ι ι ℂ) (x : ι → ℝ)
    (n : ι → ℤ) :
    riemannThetaCharTerm a b (fun i ↦ (x i : ℂ)) Ω n =
      cexp (2 * π * I * ∑ i, (a i : ℂ) * x i) *
        (riemannThetaCharTerm a b 0 Ω n •
          UnitAddTorus.mFourier n fun i ↦ (x i : UnitAddCircle)) := by
  rw [UnitAddTorus.mFourier_coe_apply, smul_eq_mul, riemannThetaCharTerm_def,
    riemannThetaCharTerm_def, ← exp_add, ← exp_add]
  congr 1
  simp only [dotProduct, Pi.zero_apply, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A theta function with characteristic **does not vanish identically** when the quadratic form
of `Im Ω` is positive on nonzero real vectors, in particular on the Siegel upper half space. -/
theorem exists_riemannThetaChar_ne_zero (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    ∃ z, riemannThetaChar a b z Ω ≠ 0 := by
  -- On real `z`, `θ[a, b]` is `e^{2πi a·z}` times an absolutely convergent Fourier series on the
  -- unit torus, whose coefficients are the nonzero terms of `θ[a, b]` at `z = 0`.
  by_contra! h
  have hzero (y : UnitAddTorus ι) :
      ∑' n, riemannThetaCharTerm a b 0 Ω n • UnitAddTorus.mFourier n y = 0 := by
    obtain ⟨x, rfl⟩ : ∃ x : ι → ℝ, (fun i ↦ (x i : UnitAddCircle)) = y :=
      ⟨fun i ↦ (y i).out, funext fun i ↦ QuotientAddGroup.out_eq' (y i)⟩
    have hx := h fun i ↦ (x i : ℂ)
    rw [riemannThetaChar_def] at hx
    simp only [riemannThetaCharTerm_ofReal, tsum_mul_left, mul_eq_zero, exp_ne_zero,
      false_or] at hx
    exact hx
  have h0 := UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
    (summable_norm_riemannThetaCharTerm a b 0 hΩ) 0
  rw [funext hzero, ← Pi.zero_def, UnitAddTorus.mFourierCoeff_zero, riemannThetaCharTerm_def] at h0
  exact exp_ne_zero _ h0.symm

/-! ### Even theta functions -/

/-- When the quadratic form of `Im Ω` is positive on nonzero real vectors, in particular on the
Siegel upper half space, the theta function `θ[a/2, b/2](·|Ω)` with integer vectors `a, b` is even
exactly when `a·b` is even. -/
theorem riemannThetaChar_neg_eq_iff_even (a b : ι → ℤ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    (∀ z, riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) (-z) Ω =
      riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) z Ω) ↔
        Even (a ⬝ᵥ b) := by
  refine ⟨fun h ↦ ?_, fun hab z ↦ by
    rw [riemannThetaChar_neg_int_div_two, hab.neg_one_zpow, one_mul]⟩
  by_contra hab
  obtain ⟨z, hz⟩ := exists_riemannThetaChar_ne_zero (fun i ↦ (a i : ℝ) / 2)
    (fun i ↦ (b i : ℝ) / 2) hΩ
  have hz' := h z
  rw [riemannThetaChar_neg_int_div_two, (Int.not_even_iff_odd.1 hab).neg_one_zpow, neg_one_mul,
    eq_comm, CharZero.eq_neg_self_iff] at hz'
  exact hz hz'

/-- For `g ≥ 1`, when the quadratic form of `Im Ω` is positive on nonzero real vectors, in
particular on the Siegel upper half space, exactly `2^{g−1}(2^g + 1)` of the `4^g` theta functions
`θ[a/2, b/2](·|Ω)`, `a, b ∈ {0, 1}^g`, are even (Mumford, Ch. II §3, p. 169). -/
theorem card_even_riemannThetaChar [Nonempty ι] {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Nat.card {ab : (ι → Fin 2) × (ι → Fin 2) // ∀ z : ι → ℂ,
        riemannThetaChar (fun i ↦ (ab.1 i : ℝ) / 2) (fun i ↦ (ab.2 i : ℝ) / 2) (-z) Ω =
          riemannThetaChar (fun i ↦ (ab.1 i : ℝ) / 2) (fun i ↦ (ab.2 i : ℝ) / 2) z Ω} =
      2 ^ (Fintype.card ι - 1) * (2 ^ Fintype.card ι + 1) := by
  rw [← card_even_halfCharacteristics ι]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun ab ↦ ?_)
  simpa only [dotProduct, ← Nat.cast_mul, ← Nat.cast_sum, Int.even_natCast,
    Int.cast_natCast] using
    riemannThetaChar_neg_eq_iff_even (fun i ↦ (ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ)) hΩ

end TauCeti
