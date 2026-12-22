/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Star.Free

/-!
# The reversal of Lusztig's half algebra

The anti-involution `star` of the free algebra, which fixes the generators and reverses words,
preserves the radical of Lusztig's form. It descends to an anti-involution `halfReverse` of the
half algebra, which exchanges the left and right skew derivatives.

## Main definitions and results

* `halfReverse`: the anti-involution of `Half χ hχ` fixing the generators, as a linear equivalence.
* `halfReverseOpHom`: the same map as an algebra map to the opposite algebra.
* `halfReverse_mul`: it reverses products.
* `halfRemove_halfReverse`, `halfRemoveRight_halfReverse`: it exchanges the skew derivatives.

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
  halfLift χ hχ ((AlgHom.op (halfMk χ hχ)).comp (starHom (R := R) (X := I)).toAlgHom) fun x hx => by
    simpa [halfMk_eq_zero_iff, starHom_apply] using (star_mem_halfRadical_iff hχ).2 hx

private theorem unop_halfReverseOpHom_halfMk (x : FreeAlgebra R I) :
    unop (halfReverseOpHom χ hχ (halfMk χ hχ x)) = halfMk χ hχ (star x) := by
  simp [halfReverseOpHom, starHom_apply]

/-- The anti-involution of the half algebra fixing every generator, as a linear equivalence. It
reverses products (`halfReverse_mul`). -/
def halfReverse : Half χ hχ ≃ₗ[R] Half χ hχ :=
  LinearEquiv.ofInvolutive
    ((opLinearEquiv R).symm.toLinearMap ∘ₗ (halfReverseOpHom χ hχ).toLinearMap) fun x => by
      obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
      simp [unop_halfReverseOpHom_halfMk]

@[simp]
theorem halfReverseOpHom_apply (x : Half χ hχ) :
    halfReverseOpHom χ hχ x = op (halfReverse χ hχ x) := (rfl)

/-- The reversal is computed by `star` on any free representative. -/
@[simp]
theorem halfReverse_halfMk (x : FreeAlgebra R I) :
    halfReverse χ hχ (halfMk χ hχ x) = halfMk χ hχ (star x) :=
  unop_halfReverseOpHom_halfMk χ hχ x

@[simp]
theorem halfReverse_halfReverse (x : Half χ hχ) :
    halfReverse χ hχ (halfReverse χ hχ x) = x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  simp

@[simp]
theorem halfReverse_symm : (halfReverse χ hχ).symm = halfReverse χ hχ :=
  LinearEquiv.ext fun x => (halfReverse χ hχ).symm_apply_eq.2 (halfReverse_halfReverse χ hχ x).symm

@[simp]
theorem halfReverse_mul (x y : Half χ hχ) :
    halfReverse χ hχ (x * y) = halfReverse χ hχ y * halfReverse χ hχ x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  simp [← map_mul]

@[simp]
theorem halfReverse_one : halfReverse χ hχ 1 = 1 := by
  simpa using halfReverse_halfMk χ hχ 1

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

end TauCeti
