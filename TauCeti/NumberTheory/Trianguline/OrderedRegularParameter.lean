/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Trianguline.GenericParameter
import TauCeti.NumberTheory.Padics.AlgebraicCharacter

/-!
# Ordered-regular parameters of trianguline representations

Let `K` be a finite extension of `ℚ_p` and `E` a coefficient field containing the images of the
embeddings `σ : K → E`, with `x_σ : Kˣ → Eˣ` the character of `σ`. Newton and Thorne call an
ordered tuple `δ = (δ_1, …, δ_n)` of characters `δ_i : Kˣ → Eˣ` **regular** if for all `i < j`
and all nonnegative integers `a_σ` the ratio `δ_i / δ_j` is not `∏_σ x_σ ^ a_σ`. By the
computation of `H⁰` of rank-one `(φ, Γ)`-modules this says that `H⁰(R(δ_j / δ_i)) = 0` whenever
`i < j`, and Newton and Thorne show that a triangulation with such a parameter is unique and
strict.

This condition, called here **ordered regularity**
(`TauCeti.IsOrderedRegularTriangulineParameter`), only tests the ratios in one order and only one
of the two exceptional sets of Breuil, Hellmann and Schraen. Their regularity, tested on both
orders of every pair, implies it for every order of the indices
(`TauCeti.IsRegularTriangulineParameter.isOrderedRegularTriangulineParameter`), but not
conversely, and ordered regularity is not invariant under permutation: over `ℚ_p`, with `x` the
identity character, the pair `(1, x)` is ordered-regular but not regular, and its reversal
`(x, 1)` is not ordered-regular
(`TauCeti.isOrderedRegularTriangulineParameter_one_algebraicCharacter_one_padic`,
`TauCeti.not_isRegularTriangulineParameter_one_algebraicCharacter_one_padic`,
`TauCeti.not_isOrderedRegularTriangulineParameter_pair_algebraicCharacter_mul`).

Newton and Thorne normalize weights with the opposite sign to Breuil, Hellmann and Schraen, so
that the excluded ratios `∏_σ x_σ ^ a_σ`, `a_σ ≥ 0`, are the algebraic characters all of whose
Newton–Thorne weights `-a_σ` are nonpositive.

## Main definitions

* `TauCeti.IsOrderedRegularTriangulineParameter p δ`: for all `i < j`, `δ_i / δ_j` is not
  `∏_σ x_σ ^ a_σ` with all `a_σ ≥ 0`.

## Main results

* `TauCeti.IsRegularTriangulineParameter.isOrderedRegularTriangulineParameter`,
  `TauCeti.IsGenericTriangulineParameter.isOrderedRegularTriangulineParameter`: regular, in
  particular generic, parameters are ordered-regular for every order of the indices.
* `TauCeti.IsOrderedRegularTriangulineParameter.comp`: ordered regularity passes to subfamilies
  along strictly monotone reindexings.
* `TauCeti.isOrderedRegularTriangulineParameter_mul_right_iff`: it depends only on the ratios.
* `TauCeti.isOrderedRegularTriangulineParameter_pair_iff`: the condition for a pair.

## References

* J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  Publ. Math. IHÉS 134 (2021), §2.3.1 and Lemma 2.4.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), §3.7.
* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Proposition 6.2.8.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {K E : Type*} [Ring K] [Algebra ℚ_[p] K] [CommRing E]
  [Algebra ℚ_[p] E] [Fintype (K →ₐ[ℚ_[p]] E)] {ι : Type*}

/-- An ordered tuple `δ = (δ_i)` of characters of `Kˣ` is an **ordered-regular parameter**, that
is regular in the sense of Newton and Thorne, if for all `i < j` and all nonnegative integers
`a_σ` the ratio `δ_i / δ_j` is not the algebraic character `∏_σ x_σ ^ a_σ`. -/
def IsOrderedRegularTriangulineParameter [LT ι] (δ : ι → Kˣ →* Eˣ) : Prop :=
  ∀ ⦃i j : ι⦄, i < j → ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
    δ i / δ j ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))

variable {p}

section LT

variable [LT ι] {δ : ι → Kˣ →* Eˣ}

/-- Unfolds `IsOrderedRegularTriangulineParameter`: for all `i < j` and all nonnegative integers
`a_σ`, the ratio `δ_i / δ_j` is not `∏_σ x_σ ^ a_σ`. -/
theorem isOrderedRegularTriangulineParameter_iff :
    IsOrderedRegularTriangulineParameter p δ ↔ ∀ ⦃i j : ι⦄, i < j →
      ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ, δ i / δ j ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ)) :=
  Iff.rfl

variable (δ) in
/-- Ordered regularity depends only on the ratios `δ_i / δ_j`: twisting every entry by a common
character `χ` does not change it. -/
@[simp]
theorem isOrderedRegularTriangulineParameter_mul_right_iff (χ : Kˣ →* Eˣ) :
    IsOrderedRegularTriangulineParameter p (fun i ↦ δ i * χ) ↔
      IsOrderedRegularTriangulineParameter p δ := by
  have h (i j : ι) : δ i * χ / (δ j * χ) = δ i / δ j :=
    -- `rw`/`simp` cannot use `mul_div_mul_right_eq_div` on `Kˣ →* Eˣ`; see the implementation
    -- notes of `TauCeti.NumberTheory.Trianguline.GenericParameter`.
    mul_div_mul_right_eq_div (δ i) (δ j) χ
  simp only [IsOrderedRegularTriangulineParameter, h]

end LT

section Preorder

variable [Preorder ι] {δ : ι → Kˣ →* Eˣ}

/-- **Regular parameters are ordered-regular.** If no ratio `δ_i / δ_j` with `i ≠ j` is
`∏_σ x_σ ^ (-a_σ)` with all `a_σ ≥ 0`, then in particular no ratio `δ_i / δ_j = (δ_j / δ_i)⁻¹`
with `i < j` is `∏_σ x_σ ^ a_σ`, whatever the order on the indices. -/
theorem IsRegularTriangulineParameter.isOrderedRegularTriangulineParameter
    (h : IsRegularTriangulineParameter p δ) : IsOrderedRegularTriangulineParameter p δ := by
  intro i j hij a he
  refine (isRegularTriangulineParameter_iff.1 h hij.ne' a).1 ?_
  have hneg : (fun σ ↦ -(a σ : ℤ)) = -(fun σ ↦ (a σ : ℤ)) := funext fun _ ↦ by simp
  rw [hneg, algebraicCharacter_neg, ← he]
  -- `δ_j / δ_i = (δ_i / δ_j)⁻¹`; `rw [inv_div]` does not fire on `Kˣ →* Eˣ`.
  exact (inv_div (δ i) (δ j)).symm

/-- **Generic parameters are ordered-regular**, whatever the order on the indices. -/
theorem IsGenericTriangulineParameter.isOrderedRegularTriangulineParameter
    (h : IsGenericTriangulineParameter p δ) : IsOrderedRegularTriangulineParameter p δ :=
  h.isRegularTriangulineParameter.isOrderedRegularTriangulineParameter

/-- A tuple indexed by a type with at most one element, in particular a rank-one parameter, is
ordered-regular. -/
theorem isOrderedRegularTriangulineParameter_of_subsingleton [Subsingleton ι]
    (δ : ι → Kˣ →* Eˣ) : IsOrderedRegularTriangulineParameter p δ :=
  fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim

/-- Ordered regularity passes to subfamilies along strictly monotone reindexings. -/
theorem IsOrderedRegularTriangulineParameter.comp (h : IsOrderedRegularTriangulineParameter p δ)
    {ι' : Type*} [Preorder ι'] {f : ι' → ι} (hf : StrictMono f) :
    IsOrderedRegularTriangulineParameter p (δ ∘ f) :=
  fun _ _ hij ↦ h (hf hij)

end Preorder

section Pair

/-- **Ordered-regular pairs.** A pair `(δ₁, δ₂)` is ordered-regular exactly when `δ₁ / δ₂` is not
`∏_σ x_σ ^ a_σ` for any nonnegative integers `a_σ`; the reversed ratio `δ₂ / δ₁` is not tested. -/
theorem isOrderedRegularTriangulineParameter_pair_iff (δ₁ δ₂ : Kˣ →* Eˣ) :
    IsOrderedRegularTriangulineParameter p ![δ₁, δ₂] ↔
      ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ, δ₁ / δ₂ ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ)) := by
  refine ⟨fun h ↦ h (i := 0) (j := 1) Fin.zero_lt_one, fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij
  exact h

/-- If `δ₁ / δ₂ = ∏_σ x_σ ^ a_σ` with all `a_σ ≥ 0`, then the pair `(δ₁, δ₂)` is not
ordered-regular, whatever the reversed pair `(δ₂, δ₁)` does. -/
theorem not_isOrderedRegularTriangulineParameter_pair_algebraicCharacter_mul
    (a : (K →ₐ[ℚ_[p]] E) → ℕ) (δ : Kˣ →* Eˣ) :
    ¬IsOrderedRegularTriangulineParameter p
      ![algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ)) * δ, δ] := by
  rw [isOrderedRegularTriangulineParameter_pair_iff]
  -- `rw [mul_div_cancel_right]` does not fire on `Kˣ →* Eˣ`.
  exact fun h ↦ h a (mul_div_cancel_right _ δ)

end Pair

section Padic

/-! ### The pairs `(1, x)` and `(x, 1)` over `ℚ_p`

Over `K = E = ℚ_p` the algebraic character `x = TauCeti.algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] 1`
is the identity character. The pair `(1, x)` is ordered-regular, since `1 / x = x⁻¹` is not a
nonnegative power of `x`, but it is not regular, and its reversal `(x, 1)` is not
ordered-regular. -/

/-- Over `ℚ_p`, the pair `(1, x)`, with `x` the identity character, is ordered-regular: its ratio
`x⁻¹` is not `x ^ a` for any `a ≥ 0`. Its reversal `(x, 1)` is not ordered-regular by
`TauCeti.not_isOrderedRegularTriangulineParameter_pair_algebraicCharacter_mul`. -/
theorem isOrderedRegularTriangulineParameter_one_algebraicCharacter_one_padic :
    IsOrderedRegularTriangulineParameter p ![1, algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] 1] := by
  rw [isOrderedRegularTriangulineParameter_pair_iff]
  intro a he
  have hp : (1 / algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] 1) (padicPrimeUnit p) =
      (padicPrimeUnit p)⁻¹ := by
    simp [algebraicCharacter_self]
  have hu (u : ℤ_[p]ˣ) : (1 / algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] 1)
      (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ (-1 : ℤ) := by
    simp [algebraicCharacter_self]
  have := ((eq_algebraicCharacter_padic_iff hp hu _).1 he).1
  omega

/-- Over `ℚ_p`, the pair `(1, x)`, with `x` the identity character, is not regular in the sense of
Breuil, Hellmann and Schraen: its ratio `x⁻¹` is excluded. So ordered regularity does not imply
regularity, by `TauCeti.isOrderedRegularTriangulineParameter_one_algebraicCharacter_one_padic`. -/
theorem not_isRegularTriangulineParameter_one_algebraicCharacter_one_padic :
    ¬IsRegularTriangulineParameter p ![1, algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] 1] := by
  rw [isRegularTriangulineParameter_pair_iff]
  intro h
  refine (h 1).1.1 ?_
  have h1 : (fun σ ↦ -((1 : (ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p]) → ℕ) σ : ℤ)) = -1 := funext fun _ ↦ by simp
  rw [h1, algebraicCharacter_neg]
  exact one_div (algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] 1)

end Padic

end TauCeti
