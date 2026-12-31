/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.GroupTheory.GroupExtension.Of.Symmetric

/-!
# Semicharacters of an integral alternating form

Let `E` be an alternating bilinear form with integral values on an abelian group `A`. A
*semicharacter* for `E` is a map `χ : A → U(1)` with `χ (a + b) = (-1) ^ E (a, b) χ (a) χ (b)`. This
file proves that every such `E` has a semicharacter
(`LinearMap.BilinForm.IsAlt.exists_semicharacter`). The group `A` need not be free or finitely
generated.

The function `(-1) ^ E (a, b)` is a `2`-cocycle of `A` with values in `U(1)`, and it is symmetric
because `E (b, a) = -E (a, b)`. As `U(1)` is divisible, a symmetric `2`-cocycle is a coboundary
(`TauCeti.isCoboundary₂_of_isCocycle₂_of_symm`).

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.2.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open scoped Real

/-- **Semicharacters exist**: for an alternating bilinear form `E` with integral values on an
abelian group `A`, there is a map `χ : A → U(1)` with
`χ (a + b) = exp (πi E (a, b)) χ (a) χ (b)`, where `exp (πi E (a, b)) = (-1) ^ E (a, b)`. -/
theorem LinearMap.BilinForm.IsAlt.exists_semicharacter {A : Type*} [AddCommGroup A]
    {E : LinearMap.BilinForm ℤ A} (hE : E.IsAlt) :
    ∃ χ : A → Circle, ∀ a b, χ (a + b) = Circle.exp (π * E a b) * χ a * χ b := by
  let _ : SMul (Multiplicative A) (Additive Circle) := ⟨fun _ d ↦ d⟩
  have htriv (g : Multiplicative A) (d : Additive Circle) : g • d = d := rfl
  let f : Multiplicative A × Multiplicative A → Additive Circle :=
    fun p ↦ .ofMul (Circle.exp (π * E p.1.toAdd p.2.toAdd))
  have hf : groupCohomology.IsCocycle₂ f := fun a b c ↦ by
    simp only [f, htriv, toAdd_mul, map_add, LinearMap.add_apply, Int.cast_add, mul_add,
      Circle.exp_add, ofMul_mul]
    abel
  have hsymm (a b) : f (a, b) = f (b, a) := by
    -- The two exponents differ by an even multiple of `πi`.
    refine congrArg Additive.ofMul (div_eq_one.1 ?_)
    rw [← Circle.exp_sub, ← hE.neg_eq a.toAdd b.toAdd, Int.cast_neg,
      show π * E a.toAdd b.toAdd - π * -(E a.toAdd b.toAdd : ℝ) = 2 * π * E a.toAdd b.toAdd by ring,
      Circle.exp_two_pi_mul_int]
  obtain ⟨x, hx⟩ := TauCeti.isCoboundary₂_of_isCocycle₂_of_symm htriv hf hsymm
  refine ⟨fun a ↦ (x (.ofAdd a)).toMul⁻¹, fun a b ↦ ?_⟩
  have h : (x (.ofAdd b)).toMul / (x (.ofAdd (a + b))).toMul * (x (.ofAdd a)).toMul =
      Circle.exp (π * E a b) := by
    simpa only [f, htriv, ← ofAdd_add, toMul_add, toMul_sub, toMul_ofMul, toAdd_ofAdd] using
      congrArg Additive.toMul (hx (.ofAdd a) (.ofAdd b))
  rw [← h, mul_inv_cancel_right, div_eq_mul_inv, mul_comm (x (.ofAdd b)).toMul,
    mul_inv_cancel_right]
