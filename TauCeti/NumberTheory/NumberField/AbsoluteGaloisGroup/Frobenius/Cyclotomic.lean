/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# The cyclotomic character mod `N` at Frobenius elements

Let `F` be a number field, `O` the integral closure of `𝓞 F` in `F^alg` and `Q` an ideal of `O`
not containing `N`. An arithmetic Frobenius `σ ∈ G_F` at `Q` acts on the `N`-th roots of unity,
which are integral, as `ζ ↦ ζ ^ q` with `q` the norm of `Q ∩ 𝓞 F` (Mathlib's
`AlgHom.IsArithFrobAt.apply_of_pow_eq_one`). Hence the cyclotomic character mod `N` takes the
value `q mod N` at `σ`. Over `ℚ` this says `χ_N(Frob_p) = p mod N`.

## Main results

* `TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_absNorm`: `χ_N(σ) = N(Q ∩ 𝓞 F) mod N`
  for an arithmetic Frobenius `σ` at `Q` with `N ∉ Q`.
-/

public section

open NumberField

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F] (N : ℕ) [NeZero N]
  {σ : Field.absoluteGaloisGroup F} {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- **The cyclotomic character mod `N` at a Frobenius element.** If `σ ∈ G_F` is an arithmetic
Frobenius at an ideal `Q` of `O` with `N ∉ Q`, then `χ_N(σ)` is the norm of `Q ∩ 𝓞 F` mod `N`. -/
theorem localModularCyclotomicCharacter_eq_absNorm (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hN : (N : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (localModularCyclotomicCharacter F N σ : ZMod N) = Ideal.absNorm (Q.under (𝓞 F)) := by
  refine (localModularCyclotomicCharacter_unique F N σ fun ζ hζ ↦ ?_).symm
  have hζN : (ζ : AlgebraicClosure F) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity N ζ).mp hζ, Units.val_one]
  let x : integralClosure (𝓞 F) (AlgebraicClosure F) :=
    ⟨ζ, IsIntegral.of_pow (NeZero.pos N) (hζN ▸ isIntegral_one)⟩
  have hx : x ^ N = 1 := Subtype.ext (by simpa using hζN)
  have hσx := (isArithFrobAtIntegralPrime_iff.mp hσ).apply_of_pow_eq_one hx hN
  rw [AlgEquiv.toAlgHom_apply] at hσx
  have hσζ := congrArg Subtype.val hσx
  rw [coe_toIntegralClosure_apply, SubmonoidClass.coe_pow] at hσζ
  have : Infinite (𝓞 F) := .of_injective _ Nat.cast_injective
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ZMod.val_natCast,
    ← pow_eq_pow_mod _ hζN]
  exact hσζ

end TauCeti.GaloisRep
