/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The reversal of Lusztig's half algebra

The anti-involution `star` of the free algebra, which fixes the generators and reverses words,
preserves the radical of Lusztig's form. It descends to an anti-involution `halfReverse` of the
half algebra, which exchanges the left and right skew derivatives and preserves the multidegree. It
is an isometry for each of the forms with `(θᵢ, θⱼ) = δᵢⱼ cᵢ`, in particular for Lusztig's form.

## Main definitions and results

* `halfReverse`: the anti-involution of `Half χ hχ` fixing the generators, as a linear equivalence.
* `halfReverseOpHom`: the same map as an algebra map to the opposite algebra.
* `halfReverse_mul`: it reverses products.
* `halfReverse_conj_conj`, `halfReverse_conj_mulLeft`, `halfReverse_conj_mulRight`: conjugation by
  it is an involution and exchanges left and right multiplications.
* `halfRemove_halfReverse`, `halfRemoveRight_halfReverse`: it exchanges the skew derivatives.
* `halfReverse_mem_halfGradedPiece_iff`, `decompose_halfReverse`: it preserves the multidegree.
* `halfReverse_quantumDividedPower`: it commutes with quantum divided powers.
* `halfPairingWithNorms_halfReverse`, `halfPairing_halfReverse`,
  `CartanDatum.lusztigHalfPairing_halfReverse`: it is an isometry.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 1.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra MulOpposite Polynomial

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R)
  (hχ : ∀ i j, χ i j = χ j i)

/-- The reversal as an algebra map to the opposite algebra, `x ↦ op (halfReverse x)`
(`halfReverseOpHom_apply`). -/
def halfReverseOpHom : Half χ hχ →ₐ[R] (Half χ hχ)ᵐᵒᵖ :=
  HalfQuotient.reverseOpHom (halfIdeal χ hχ) fun _ hx => star_mem_halfIdeal χ hχ hx

/-- The anti-involution of the half algebra fixing every generator, as a linear equivalence. It
reverses products (`halfReverse_mul`). For the algebra defined by the quantum Serre relations this
is `halfSerreReverse`. -/
def halfReverse : Half χ hχ ≃ₗ[R] Half χ hχ :=
  HalfQuotient.reverse (halfIdeal χ hχ) fun _ hx => star_mem_halfIdeal χ hχ hx

@[simp]
theorem halfReverseOpHom_apply (x : Half χ hχ) :
    halfReverseOpHom χ hχ x = op (halfReverse χ hχ x) :=
  HalfQuotient.reverseOpHom_apply _ _ x

/-- The reversal is computed by `star` on any free representative. -/
@[simp]
theorem halfReverse_halfMk (x : FreeAlgebra R I) :
    halfReverse χ hχ (halfMk χ hχ x) = halfMk χ hχ (star x) := by
  simp only [halfMk_def, Ideal.Quotient.mkₐ_eq_mk, halfReverse, HalfQuotient.reverse_mk]

@[simp]
theorem halfReverse_halfReverse (x : Half χ hχ) :
    halfReverse χ hχ (halfReverse χ hχ x) = x :=
  HalfQuotient.reverse_reverse _ _ x

@[simp]
theorem halfReverse_symm : (halfReverse χ hχ).symm = halfReverse χ hχ :=
  LinearEquiv.ext fun x => (halfReverse χ hχ).symm_apply_eq.2 (halfReverse_halfReverse χ hχ x).symm

@[simp]
theorem halfReverse_mul (x y : Half χ hχ) :
    halfReverse χ hχ (x * y) = halfReverse χ hχ y * halfReverse χ hχ x :=
  HalfQuotient.reverse_mul _ _ x y

/-- Conjugation by the reversal is an involution. -/
@[simp]
theorem halfReverse_conj_conj (g : Module.End R (Half χ hχ)) :
    (halfReverse χ hχ).conj ((halfReverse χ hχ).conj g) = g := by
  ext x
  simp [LinearEquiv.conj_apply_apply]

/-- The reversal conjugates left multiplication by `x` into right multiplication by the reversal of
`x`. -/
@[simp]
theorem halfReverse_conj_mulLeft (x : Half χ hχ) :
    (halfReverse χ hχ).conj (LinearMap.mulLeft R x) =
      LinearMap.mulRight R (halfReverse χ hχ x) := by
  ext y
  simp [LinearEquiv.conj_apply_apply]

/-- The reversal conjugates right multiplication by `x` into left multiplication by the reversal of
`x`. -/
@[simp]
theorem halfReverse_conj_mulRight (x : Half χ hχ) :
    (halfReverse χ hχ).conj (LinearMap.mulRight R x) =
      LinearMap.mulLeft R (halfReverse χ hχ x) := by
  ext y
  simp [LinearEquiv.conj_apply_apply]

@[simp]
theorem halfReverse_one : halfReverse χ hχ 1 = 1 :=
  HalfQuotient.reverse_one _ _

@[simp]
theorem halfReverse_generator (i : I) :
    halfReverse χ hχ (halfGenerator χ hχ i) = halfGenerator χ hχ i := by
  simp [← halfMk_ι]

@[simp]
theorem halfReverse_pow (x : Half χ hχ) (n : ℕ) :
    halfReverse χ hχ (x ^ n) = halfReverse χ hχ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, halfReverse_mul, ih, pow_succ']

/-- The reversal fixes polynomials in `θᵢ`. -/
@[simp]
theorem halfReverse_aeval_halfGenerator (i : I) (f : R[X]) :
    halfReverse χ hχ (aeval (halfGenerator χ hχ i) f) = aeval (halfGenerator χ hχ i) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n c => simp [aeval_monomial, ← Algebra.smul_def]

variable {χ hχ} in
/-- The reversal preserves `R[θᵢ]`. -/
@[simp]
theorem halfReverse_mem_adjoin_halfGenerator_iff {i : I} {x : Half χ hχ} :
    halfReverse χ hχ x ∈ Algebra.adjoin R {halfGenerator χ hχ i} ↔
      x ∈ Algebra.adjoin R {halfGenerator χ hχ i} := by
  have h (x : Half χ hχ) (hx : x ∈ Algebra.adjoin R {halfGenerator χ hχ i}) :
      halfReverse χ hχ x ∈ Algebra.adjoin R {halfGenerator χ hχ i} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, (halfReverse_aeval_halfGenerator χ hχ i f).symm⟩
  exact ⟨fun hx => by simpa using h _ hx, h x⟩

/-- The reversal exchanges the skew derivatives: `Lᵢ ∘ σ = σ ∘ Rᵢ`. -/
@[simp]
theorem halfRemove_halfReverse (i : I) (x : Half χ hχ) :
    halfRemove χ hχ i (halfReverse χ hχ x) = halfReverse χ hχ (halfRemoveRight χ hχ i x) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  simp [freeRemoveRight_eq_star]

/-- The reversal exchanges the skew derivatives: `Rᵢ ∘ σ = σ ∘ Lᵢ`. -/
@[simp]
theorem halfRemoveRight_halfReverse (i : I) (x : Half χ hχ) :
    halfRemoveRight χ hχ i (halfReverse χ hχ x) = halfReverse χ hχ (halfRemove χ hχ i x) := by
  rw [← (halfReverse χ hχ).injective.eq_iff, ← halfRemove_halfReverse, halfReverse_halfReverse,
    halfReverse_halfReverse]

variable {χ hχ} in
/-- The reversal of the half algebra preserves the multidegree. -/
@[simp high]
theorem halfReverse_mem_halfGradedPiece_iff {ν : I →₀ ℕ} {x : Half χ hχ} :
    halfReverse χ hχ x ∈ halfGradedPiece χ hχ ν ↔ x ∈ halfGradedPiece χ hχ ν :=
  HalfQuotient.reverse_mem_quotientPiece_iff _ _

variable {χ hχ} in
/-- The reversal of the half algebra commutes with the projections to the multidegrees. -/
theorem decompose_halfReverse (ν : I →₀ ℕ) (x : Half χ hχ) :
    (DirectSum.decompose (halfGradedPiece χ hχ) (halfReverse χ hχ x) ν : Half χ hχ) =
      halfReverse χ hχ (DirectSum.decompose (halfGradedPiece χ hχ) x ν) :=
  HalfQuotient.decompose_reverse _ _ ν x

/-- The reversal commutes with quantum divided powers. In particular it fixes those of the
generators. -/
@[simp]
theorem halfReverse_quantumDividedPower {K : Type*} [Field K] (χ : I → I → K)
    (hχ : ∀ i j, χ i j = χ j i) (t : K) (x : Half χ hχ) (n : ℕ) :
    halfReverse χ hχ (quantumDividedPower t x n) =
      quantumDividedPower t (halfReverse χ hχ x) n := by
  simp only [quantumDividedPower_def, map_smul, halfReverse_pow]

/-! ### The reversal is an isometry -/

/-- The reversal is an isometry for the form with `(θᵢ, θⱼ) = δᵢⱼ cᵢ`, for all scalars `cᵢ`. -/
@[simp]
theorem halfPairingWithNorms_halfReverse (c : I → R) (x y : Half χ hχ) :
    halfPairingWithNorms χ hχ c (halfReverse χ hχ x) (halfReverse χ hχ y) =
      halfPairingWithNorms χ hχ c x y := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  simp only [halfReverse_halfMk, halfPairingWithNorms_halfMk, freePairingWithNorms_star_star χ c hχ]

/-- The reversal is an isometry for the form in which the generators are orthonormal. -/
@[simp]
theorem halfPairing_halfReverse (x y : Half χ hχ) :
    halfPairing χ hχ (halfReverse χ hχ x) (halfReverse χ hχ y) = halfPairing χ hχ x y := by
  simpa only [halfPairingWithNorms_one] using halfPairingWithNorms_halfReverse χ hχ 1 x y

/-- The reversal is an isometry for Lusztig's form. -/
@[simp]
theorem CartanDatum.lusztigHalfPairing_halfReverse {X Y K : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Field K] (D : CartanDatum I X Y) (q : K)
    (x y : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    D.lusztigHalfPairing q (halfReverse _ _ x) (halfReverse _ _ y) =
      D.lusztigHalfPairing q x y := by
  rw [D.lusztigHalfPairing_def, halfPairingWithNorms_halfReverse]

end TauCeti
