/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Additive characters on natural-number linear combinations

An additive character whose values on a family `a i` are the powers `u ^ n i` of one unit `u` takes
the value `u ^ (∑ᵢ νᵢ nᵢ)` at `∑ᵢ νᵢ aᵢ`. The same holds in the first variable of a bicharacter with
values in a commutative monoid.

## Main results

* `AddChar.map_linearCombination_eq_zpow`: the value of the character at `∑ᵢ νᵢ aᵢ`.
* `AddChar.map_linearCombination_apply_eq_zpow`: the value of a bicharacter at `∑ᵢ νᵢ aᵢ` in the
  first variable.
-/

public section

namespace AddChar

variable {ι A M : Type*} [AddCommMonoid A] [Monoid M]

/-- If `χ (a i) = u ^ n i` for every `i`, with a unit `u` and integers `n i`, then
`χ (∑ᵢ νᵢ aᵢ) = u ^ (∑ᵢ νᵢ nᵢ)`. -/
theorem map_linearCombination_eq_zpow {χ : AddChar A M} {a : ι → A} {n : ι → ℤ} {u : Mˣ}
    (h : ∀ i, χ (a i) = ↑(u ^ n i)) (ν : ι →₀ ℕ) :
    χ (Finsupp.linearCombination ℕ a ν) = ↑(u ^ Finsupp.linearCombination ℕ n ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add ν ν' hν hν' => simp [map_add_eq_mul, hν, hν', zpow_add]
  | single i m => simp [map_nsmul_eq_pow, h, zpow_mul']

/-- If `β (a i) b = u ^ n i` for every `i`, with a unit `u` and integers `n i`, then
`β (∑ᵢ νᵢ aᵢ) b = u ^ (∑ᵢ νᵢ nᵢ)`. For the second variable, assuming `[AddCommMonoid B]`, apply
`map_linearCombination_eq_zpow` to `β x` for fixed `x : A`. -/
theorem map_linearCombination_apply_eq_zpow {B M : Type*} [AddMonoid B] [CommMonoid M]
    {β : AddChar A (AddChar B M)} {a : ι → A} {b : B} {n : ι → ℤ} {u : Mˣ}
    (h : ∀ i, β (a i) b = ↑(u ^ n i)) (ν : ι →₀ ℕ) :
    β (Finsupp.linearCombination ℕ a ν) b = ↑(u ^ Finsupp.linearCombination ℕ n ν) := by
  -- The character `x ↦ β x b`.
  let ev := FunLike.evalMonoidHom (AddChar B M) b
  have hev (x : A) : ev.compAddChar β x = β x b := congrFun (MonoidHom.coe_compAddChar ev β) x
  rw [← hev]
  exact map_linearCombination_eq_zpow (fun i => (hev _).trans (h i)) ν

end AddChar
