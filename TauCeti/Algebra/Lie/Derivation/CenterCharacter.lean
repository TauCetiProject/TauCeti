/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Center
import Mathlib.Tactic.LinearCombination

/-!
# First-order motion of central characters

Let `A` be an associative algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra and `e ∈ S` a scalar with `e * e = 0`. A derivation `D` of `A` preserves
`Z`, and moves a character `χ : Z → S` to the character

`z ↦ χ z + e * χ (D z)`,

which is `χ`, extended to `S ⊗[k] Z`, composed with the automorphism `1 + e D`. If `χ` is the
central character of an `S`-linear family of modules, this is the central character of the family
obtained by restricting scalars along `1 + e D`.

The motion depends only on the class of `D` modulo inner derivations, sums of derivations go to
composites, and it is natural in `S`. For two square-zero scalars `e` and `f`, the motions along
`D`, `E`, `-D`, `-E`, performed in this order, compose to the motion along `⁅D, E⁆` with parameter
`e * f`. Over the dual numbers and for the parameter `ε`, the motion of a constant character is
`TauCeti.derivationLieAlgebra.characterDeformation`
(`TauCeti.derivationLieAlgebra.characterDeformation_eq_firstOrderCharacter`).

## Main definitions

* `TauCeti.derivationLieAlgebra.firstOrderCharacter e he D χ`: the character `χ + e (χ ∘ D)`.

## Main results

* `TauCeti.derivationLieAlgebra.firstOrderCharacter_add`: sums of derivations go to composites.
* `TauCeti.derivationLieAlgebra.comp_firstOrderCharacter`: naturality in the coefficients.
* `TauCeti.derivationLieAlgebra.firstOrderCharacter_commutator`: the composite of the four motions
  is the motion along the bracket.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), for the infinitesimal motion
  of central characters of modules at the critical level.
-/

public section

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k A S : Type*} [CommRing k] [Ring A] [Algebra k A] [CommRing S] [Algebra k S]

/-- The first-order motion `z ↦ χ z + e * χ (D z)` of a character `χ` of the center along a
derivation `D`, for a square-zero scalar `e`. -/
def firstOrderCharacter (e : S) (he : e * e = 0) (D : derivationLieAlgebra k A)
    (χ : Subalgebra.center k A →ₐ[k] S) : Subalgebra.center k A →ₐ[k] S :=
  AlgHom.ofLinearMap
    (χ.toLinearMap + LinearMap.mulLeft k e ∘ₗ χ.toLinearMap ∘ₗ (restrictCenter k A D).toLinearMap)
    (by simp) fun z w => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Derivation.coeFn_coe, LinearMap.mulLeft_apply,
        Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      linear_combination -(χ (restrictCenter k A D z) * χ (restrictCenter k A D w)) * he

variable (e : S) (he : e * e = 0) (D E : derivationLieAlgebra k A)
  (χ : Subalgebra.center k A →ₐ[k] S)

/-- The value of the moved character. -/
@[simp]
theorem firstOrderCharacter_apply (z : Subalgebra.center k A) :
    firstOrderCharacter e he D χ z = χ z + e * χ (restrictCenter k A D z) :=
  (rfl)

/-- The motion along the zero derivation is trivial. -/
@[simp]
theorem firstOrderCharacter_zero : firstOrderCharacter e he 0 χ = χ := by
  ext z
  simp

/-- **Sums of derivations go to composites** of the motions of a character. -/
theorem firstOrderCharacter_add :
    firstOrderCharacter e he (D + E) χ =
      firstOrderCharacter e he E (firstOrderCharacter e he D χ) := by
  ext z
  simp only [firstOrderCharacter_apply, map_add, _root_.add_apply]
  linear_combination -(χ (restrictCenter k A D (restrictCenter k A E z))) * he

/-- The motion along `-D` undoes the motion along `D`. -/
@[simp]
theorem firstOrderCharacter_neg_firstOrderCharacter :
    firstOrderCharacter e he (-D) (firstOrderCharacter e he D χ) = χ := by
  rw [← firstOrderCharacter_add, add_neg_cancel, firstOrderCharacter_zero]

/-- The motion along `D` undoes the motion along `-D`. -/
@[simp]
theorem firstOrderCharacter_firstOrderCharacter_neg :
    firstOrderCharacter e he D (firstOrderCharacter e he (-D) χ) = χ := by
  rw [← firstOrderCharacter_add, neg_add_cancel, firstOrderCharacter_zero]

/-- The motion of a character does not change when an inner derivation is added. -/
@[simp]
theorem firstOrderCharacter_add_innerDerivation (b : A) :
    firstOrderCharacter e he (D + innerDerivation k b) χ = firstOrderCharacter e he D χ := by
  ext z
  simp

/-- The motion is constant exactly when `e` kills all the values `χ (D z)`. -/
theorem firstOrderCharacter_eq_self_iff :
    firstOrderCharacter e he D χ = χ ↔ ∀ z, e * χ (restrictCenter k A D z) = 0 := by
  simp [AlgHom.ext_iff]

/-- The motion of a character is natural in the coefficients. -/
theorem comp_firstOrderCharacter {T : Type*} [CommRing T] [Algebra k T] (f : S →ₐ[k] T) :
    f.comp (firstOrderCharacter e he D χ) =
      firstOrderCharacter (f e) (by rw [← map_mul, he, map_zero]) D (f.comp χ) := by
  ext z
  simp

/-- Naturality of the motion of a character, with the scalar and the characters over `T` given up to
equalities. -/
theorem firstOrderCharacter_eq_of_comp_eq {T : Type*} [CommRing T] [Algebra k T] {f : S →ₐ[k] T}
    {e' : T} (hf : f e = e') {χ χ' : Subalgebra.center k A →ₐ[k] S}
    {ψ ψ' : Subalgebra.center k A →ₐ[k] T} (h : firstOrderCharacter e he D χ = χ')
    (hχ : f.comp χ = ψ) (hχ' : f.comp χ' = ψ') :
    firstOrderCharacter e' (by rw [← hf, ← map_mul, he, map_zero]) D ψ = ψ' := by
  subst hf h hχ hχ'
  exact (comp_firstOrderCharacter e he D χ f).symm

/-- **The commutator of two motions.** For square-zero scalars `e` and `f`, moving a character
along `D` with parameter `e`, then along `E` with parameter `f`, and then back along `D` and along
`E`, moves it along `⁅D, E⁆` with parameter `e * f`. -/
theorem firstOrderCharacter_commutator {f : S} (hf : f * f = 0) :
    firstOrderCharacter f hf (-E) (firstOrderCharacter e he (-D)
        (firstOrderCharacter f hf E (firstOrderCharacter e he D χ))) =
      firstOrderCharacter (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) ⁅D, E⁆ χ := by
  ext z
  simp only [firstOrderCharacter_apply, map_neg, _root_.neg_apply, LieHom.map_lie]
  set d := restrictCenter k A D
  set d' := restrictCenter k A E
  have hlie : χ (⁅d, d'⁆ z) = χ (d (d' z)) - χ (d' (d z)) := by
    rw [← map_sub]
    exact congrArg χ (Derivation.commutator_apply z)
  rw [hlie]
  linear_combination
    (-χ (d (d z)) - f * χ (d (d' (d z))) + f * χ (d (d (d' z))) +
      f * f * χ (d (d' (d (d' z))))) * he +
      (-χ (d' (d' z)) - e * χ (d (d' (d' z))) + e * χ (d' (d (d' z)))) * hf

end TauCeti.derivationLieAlgebra
