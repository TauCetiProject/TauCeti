/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Crossed cocycles on the integers

Let `α : Multiplicative ℤ →* MulAut H` be an action of the integers on a group `H`. Because the
integers are free on one generator, a crossed cocycle is determined by its value at the generator
`ofAdd 1`, and every value occurs. This gives an equivalence between crossed cocycles and `H`,
which is compatible with equivariant change of coefficients and with gauge.

## Main results

* `TauCeti.CrossedCocycle.ofZPow`: the crossed cocycle with prescribed value at `ofAdd 1`. Its
  value at `n` is the first coordinate of the power `(a, ofAdd 1) ^ n` in `H ⋊[α] ℤ`
  (`TauCeti.CrossedCocycle.ofZPow_apply`).
* `TauCeti.CrossedCocycle.ext_ofAdd_one`: crossed cocycles with the same value at `ofAdd 1` agree.
* `TauCeti.CrossedCocycle.zpowEquiv`: evaluation at `ofAdd 1` is an equivalence
  `CrossedCocycle α ≃ H`.
* `TauCeti.CrossedCocycle.map_ofZPow`: the equivalence commutes with equivariant change of
  coefficients.
* `TauCeti.CrossedCocycle.smul_ofZPow`: gauge by `h` sends the cocycle with value `a` to the
  cocycle with value `h * a * (α (ofAdd 1) h)⁻¹`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §VIII.1.1.
-/

public section

open Multiplicative SemidirectProduct

namespace TauCeti.CrossedCocycle

variable {H H' : Type*} [Group H] [Group H'] {α : Multiplicative ℤ →* MulAut H}
  {α' : Multiplicative ℤ →* MulAut H'}

/-- The crossed cocycle for `α` with value `a` at the generator `ofAdd 1`: the first coordinate
of the image of `n` under the homomorphism `n ↦ (a, ofAdd 1) ^ n` to `H ⋊[α] ℤ`. -/
def ofZPow (a : H) : CrossedCocycle α :=
  ofSemidirectHom (β := α) (η := MonoidHom.id _)
    (zpowersHom (H ⋊[α] Multiplicative ℤ) ⟨a, ofAdd 1⟩)
    (MonoidHom.ext_mint (by simp))

/-- The value at `n` is the first coordinate of `(a, ofAdd 1) ^ n` in `H ⋊[α] ℤ`. -/
theorem ofZPow_apply (a : H) (n : Multiplicative ℤ) :
    ofZPow (α := α) a n = ((⟨a, ofAdd 1⟩ : H ⋊[α] Multiplicative ℤ) ^ n.toAdd).left := by
  rw [ofZPow, ofSemidirectHom_apply (β := α) (η := MonoidHom.id (Multiplicative ℤ)),
    zpowersHom_apply]

/-- The extension takes the prescribed value at the generator. -/
@[simp]
theorem ofZPow_ofAdd_one (a : H) : ofZPow (α := α) a (ofAdd 1) = a := by
  rw [ofZPow_apply]
  simp

/-- Two crossed cocycles on `Multiplicative ℤ` are equal if they agree at the generator. -/
theorem ext_ofAdd_one {c c' : CrossedCocycle α} (h : c (ofAdd 1) = c' (ofAdd 1)) : c = c' := by
  apply toSemidirectHom_injective (β := α) (η := MonoidHom.id (Multiplicative ℤ))
  refine MonoidHom.ext_mint (SemidirectProduct.ext ?_ ?_)
  · simpa only [left_toSemidirectHom] using h
  · simp only [right_toSemidirectHom]

/-- The extension of the value `1` is the unit crossed cocycle. -/
@[simp]
theorem ofZPow_one : ofZPow (α := α) (1 : H) = 1 :=
  ext_ofAdd_one (by simp)

/-- Evaluation at the generator `ofAdd 1` identifies crossed cocycles for `α` with elements
of `H`. -/
def zpowEquiv : CrossedCocycle α ≃ H where
  toFun c := c (ofAdd 1)
  invFun := ofZPow
  left_inv c := ext_ofAdd_one (ofZPow_ofAdd_one (α := α) (c (ofAdd 1)))
  right_inv a := ofZPow_ofAdd_one a

/-- The forward equivalence evaluates the cocycle at the generator. -/
@[simp]
theorem zpowEquiv_apply (c : CrossedCocycle α) : zpowEquiv c = c (ofAdd 1) :=
  (rfl)

/-- The inverse equivalence extends the prescribed value at the generator. -/
@[simp]
theorem zpowEquiv_symm_apply (a : H) : (zpowEquiv (α := α)).symm a = ofZPow a :=
  (rfl)

/-- An equivariant homomorphism sends the cocycle with value `a` to the cocycle with value
`f a`. -/
theorem map_ofZPow (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (a : H) :
    (ofZPow (α := α) a).map f hf = ofZPow (f a) :=
  ext_ofAdd_one (by simp)

/-- Gauge by `h` sends the cocycle with value `a` to the cocycle with value
`h * a * (α (ofAdd 1) h)⁻¹`. -/
theorem smul_ofZPow (h a : H) :
    h • ofZPow (α := α) a = ofZPow (h * a * (α (ofAdd 1) h)⁻¹) :=
  ext_ofAdd_one (by simp)

end TauCeti.CrossedCocycle
