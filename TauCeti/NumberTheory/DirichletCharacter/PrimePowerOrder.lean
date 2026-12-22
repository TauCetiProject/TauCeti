/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Reduction of values of Dirichlet characters of `ℓ`-power order

Let `ψ` be a complex Dirichlet character modulo `M` with `ψ^(ℓ^a) = 1`. Its value at an integer
`n` coprime to `M` is an `ℓ^a`-th root of unity, hence an algebraic integer. Since the
`ℓ^a`-th power map is injective on a reduced ring of exponential characteristic `ℓ`, this value
reduces to `1` under every ring homomorphism from the algebraic integers `integralClosure ℤ ℂ`
to such a ring. Twisting by such a character therefore does not change residual eigenvalues.

## Main results

* `DirichletCharacter.exists_coe_eq_apply_and_map_eq_one`: the value of a character of
  `ℓ`-power order at an integer coprime to the modulus is an algebraic integer reducing to `1`.
-/

public section

namespace DirichletCharacter

variable {F : Type*} [CommRing F] [IsReduced F] {ℓ : ℕ} [ExpChar F ℓ] {M : ℕ}

/-- **The values of a character of `ℓ`-power order reduce to `1` modulo `ℓ`.** If
`ψ^(ℓ^a) = 1` and `n` is coprime to the modulus, then `ψ(n)` is an algebraic integer whose image
under any ring homomorphism to a reduced ring of exponential characteristic `ℓ` is `1`. -/
theorem exists_coe_eq_apply_and_map_eq_one {ψ : DirichletCharacter ℂ M} {a : ℕ}
    (hψ : ψ ^ ℓ ^ a = 1) (red : integralClosure ℤ ℂ →+* F) {n : ℕ} (hnM : n.Coprime M) :
    ∃ z : integralClosure ℤ ℂ, (z : ℂ) = ψ n ∧ red z = 1 := by
  have hℓ : 0 < ℓ ^ a := pow_pos (expChar_pos F ℓ) a
  have hpow : ψ n ^ ℓ ^ a = 1 := by
    rw [← ZMod.coe_unitOfCoprime n hnM, ← MulChar.pow_apply_coe, hψ, MulChar.one_apply_coe]
  set z : integralClosure ℤ ℂ :=
    ⟨ψ n, (mem_integralClosure_iff ℤ ℂ).mpr (IsIntegral.of_pow hℓ (hpow ▸ isIntegral_one))⟩
  have hz : z ^ ℓ ^ a = 1 := Subtype.ext hpow
  refine ⟨z, rfl, iterateFrobenius_inj F ℓ a ?_⟩
  rw [map_one, iterateFrobenius_def, ← map_pow, hz, map_one]

end DirichletCharacter
