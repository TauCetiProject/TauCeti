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

* `TauCeti.CrossedCocycle.ofMint`: the crossed cocycle with prescribed value at `ofAdd 1`. Its
  value at `n` is the first coordinate of the power `(a, ofAdd 1) ^ n` in `H ⋊[α] ℤ`
  (`TauCeti.CrossedCocycle.ofMint_apply`).
* `TauCeti.CrossedCocycle.ext_mint`: crossed cocycles with the same value at `ofAdd 1` agree.
* `TauCeti.CrossedCocycle.mintEquiv`: evaluation at `ofAdd 1` is an equivalence
  `CrossedCocycle α ≃ H`.
* `TauCeti.CrossedCocycle.ofMint_mintEquiv`: a crossed cocycle is the extension of its value at
  `ofAdd 1`.
* `TauCeti.CrossedCocycle.map_ofMint`: the equivalence commutes with equivariant change of
  coefficients.
* `TauCeti.CrossedCocycle.smul_ofMint`: gauge by `h` sends the cocycle with value `a` to the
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
def ofMint (a : H) : CrossedCocycle α :=
  ofSemidirectHom (β := α) (η := MonoidHom.id _)
    (zpowersHom (H ⋊[α] Multiplicative ℤ) ⟨a, ofAdd 1⟩)
    (MonoidHom.ext_mint (by simp))

/-- The value at `n` is the first coordinate of `(a, ofAdd 1) ^ n` in `H ⋊[α] ℤ`. -/
theorem ofMint_apply (a : H) (n : Multiplicative ℤ) :
    ofMint (α := α) a n = ((⟨a, ofAdd 1⟩ : H ⋊[α] Multiplicative ℤ) ^ n.toAdd).left := by
  rw [ofMint, ofSemidirectHom_apply (β := α) (η := MonoidHom.id (Multiplicative ℤ)),
    zpowersHom_apply]

/-- The extension takes the prescribed value at the generator. -/
@[simp]
theorem ofMint_ofAdd_one (a : H) : ofMint (α := α) a (ofAdd 1) = a := by
  rw [ofMint_apply]
  simp

/-- Two crossed cocycles on `Multiplicative ℤ` are equal if they agree at the generator. -/
@[ext]
theorem ext_mint {c c' : CrossedCocycle α} (h : c (ofAdd 1) = c' (ofAdd 1)) : c = c' := by
  apply toSemidirectHom_injective (β := α) (η := MonoidHom.id (Multiplicative ℤ))
  refine MonoidHom.ext_mint (SemidirectProduct.ext ?_ ?_)
  · simpa only [left_toSemidirectHom] using h
  · simp only [right_toSemidirectHom]

/-- The extension of the value `1` is the unit crossed cocycle. -/
@[simp]
theorem ofMint_one : ofMint (α := α) (1 : H) = 1 :=
  ext_mint (by simp)

/-- Evaluation at the generator `ofAdd 1` identifies crossed cocycles for `α` with elements
of `H`. -/
def mintEquiv : CrossedCocycle α ≃ H where
  toFun c := c (ofAdd 1)
  invFun := ofMint
  left_inv _ := ext_mint (by simp)
  right_inv a := ofMint_ofAdd_one a

/-- The forward equivalence evaluates the cocycle at the generator. -/
@[simp]
theorem mintEquiv_apply (c : CrossedCocycle α) : mintEquiv c = c (ofAdd 1) :=
  (rfl)

/-- The inverse equivalence extends the prescribed value at the generator. -/
@[simp]
theorem mintEquiv_symm_apply (a : H) : (mintEquiv (α := α)).symm a = ofMint a :=
  (rfl)

/-- A crossed cocycle is the extension of its value at the generator. This is not a simp lemma,
because `mintEquiv_apply` rewrites its left-hand side. -/
theorem ofMint_mintEquiv (c : CrossedCocycle α) : ofMint (mintEquiv c) = c :=
  mintEquiv.symm_apply_apply c

/-- An equivariant homomorphism sends the cocycle with value `a` to the cocycle with value
`f a`. -/
@[simp]
theorem map_ofMint (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (a : H) :
    (ofMint (α := α) a).map f hf = ofMint (f a) :=
  ext_mint (by simp)

/-- Gauge by `h` sends the cocycle with value `a` to the cocycle with value
`h * a * (α (ofAdd 1) h)⁻¹`. -/
@[simp]
theorem smul_ofMint (h a : H) :
    h • ofMint (α := α) a = ofMint (h * a * (α (ofAdd 1) h)⁻¹) :=
  ext_mint (by simp)

end TauCeti.CrossedCocycle
