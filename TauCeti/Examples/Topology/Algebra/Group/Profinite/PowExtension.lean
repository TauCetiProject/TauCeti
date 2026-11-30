/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.PowExtension
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Examples: unramified characters `Φ ↦ α` that do and do not exist

An unramified character of the absolute Galois group of a local field with `Φ ↦ α` exists exactly
when `n ↦ α ^ n` extends continuously to `ℤ̂`. These examples check the criteria of
`TauCeti.Topology.Algebra.Group.Profinite.ZHat.PowExtension` on the values named in the Checks of
ArithmeticGaloisRepresentations §2.2.

* In `ℚ_p`, `n ↦ p ^ n` does not extend (so there is no unramified `ℚ_p^×`-valued character with
  `Φ ↦ p`), while `n ↦ (1 + p) ^ n` does.
* In a discrete group, an element of infinite order, here the generator of `ℤ` written
  multiplicatively, never extends; the discrete topology is what rules out `α = 1 + ℓ`.
-/

public section

namespace TauCeti.Examples.ZHatPowExtension

open TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- There is no continuous homomorphism `ℤ̂ → ℚ_p` sending the generator to `p`: `‖p‖ < 1`. -/
theorem not_exists_hom_gen_eq_prime : ¬∃ ψ : zHat.{0} →ₜ* ℚ_[p], ψ zHat.gen = p := by
  rw [zHat.exists_hom_gen_iff_norm_eq_one]
  exact (Padic.norm_p_lt_one (p := p)).ne

/-- `n ↦ (1 + p) ^ n` extends to a continuous homomorphism `ℤ̂ → ℚ_p`: `‖1 + p‖ = 1`. -/
theorem exists_hom_gen_eq_one_add_prime : ∃ ψ : zHat.{0} →ₜ* ℚ_[p], ψ zHat.gen = 1 + p := by
  rw [zHat.exists_hom_gen_iff_norm_eq_one]
  have h : ‖(p : ℚ_[p])‖ ≠ ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact (Padic.norm_p_lt_one (p := p)).ne
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.symm, norm_one,
    max_eq_left (Padic.norm_p_lt_one (p := p)).le]

/-- In a discrete group an element of infinite order has no extension to `ℤ̂`: here the generator
of `ℤ`, written multiplicatively. -/
theorem not_exists_hom_gen_eq_ofAdd_one :
    ¬∃ ψ : zHat.{0} →ₜ* Multiplicative ℤ, ψ zHat.gen = Multiplicative.ofAdd 1 := by
  rw [zHat.exists_hom_gen_iff_isOfFinOrder]
  intro h
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  rw [← ofAdd_nsmul, nsmul_one, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff] at h
  omega

end TauCeti.Examples.ZHatPowExtension
