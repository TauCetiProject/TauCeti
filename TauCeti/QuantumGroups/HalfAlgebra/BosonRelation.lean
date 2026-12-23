/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# The boson relations of the skew derivatives of the half algebra

Let `f` be the half algebra of a symmetric bicharacter `χ` over a commutative ring. Its left and
right skew derivatives `Lᵢ` and `Rᵢ` satisfy

`Lᵢ (θⱼ x) = δᵢⱼ x + χ i j θⱼ Lᵢ x`, `Rᵢ (x θⱼ) = δᵢⱼ x + χ i j Rᵢ x θⱼ`.

Each relation, together with the value `0` at `1`, determines the operator. For the bicharacter
`q^(-(αᵢ, αⱼ))` the first one is Kashiwara's `q`-boson relation.

## Main results

* `TauCeti.halfRemove_generator_mul`, `TauCeti.halfRemoveRight_mul_generator`: the relations.
* `TauCeti.eq_halfRemove_of_generator_mul`, `TauCeti.eq_halfRemoveRight_of_mul_generator`:
  uniqueness.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

namespace TauCeti

variable {R I : Type*} [CommRing R] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- **The boson relation** `Lᵢ (θⱼ x) = δᵢⱼ x + χ i j θⱼ Lᵢ x` of the left skew derivative. -/
theorem halfRemove_generator_mul (i j : I) (x : Half χ hχ) :
    halfRemove χ hχ i (halfGenerator χ hχ j * x) =
      (if i = j then x else 0) + χ i j • (halfGenerator χ hχ j * halfRemove χ hχ i x) := by
  rw [SigmaDerivation.leibniz, halfRemove_generator, halfScale_generator, smul_mul_assoc, add_comm]
  split_ifs <;> simp

/-- **The boson relation** `Rᵢ (x θⱼ) = δᵢⱼ x + χ i j Rᵢ x θⱼ` of the right skew derivative. -/
theorem halfRemoveRight_mul_generator (i j : I) (x : Half χ hχ) :
    halfRemoveRight χ hχ i (x * halfGenerator χ hχ j) =
      (if i = j then x else 0) + χ i j • (halfRemoveRight χ hχ i x * halfGenerator χ hχ j) := by
  rw [halfRemoveRight_mul, halfRemoveRight_generator, halfScale_generator, mul_smul_comm]
  split_ifs <;> simp

variable {χ hχ}

/-- Two linear maps out of the half algebra agree if they agree on the products of generators. -/
private theorem linearMap_ext_prod {M : Type*} [AddCommMonoid M] [Module R M]
    {g h : Half χ hχ →ₗ[R] M}
    (H : ∀ l : List I, g (l.map (halfGenerator χ hχ)).prod = h (l.map (halfGenerator χ hχ)).prod) :
    g = h := by
  have key : g ∘ₗ (halfMk χ hχ).toLinearMap = h ∘ₗ (halfMk χ hχ).toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid R I).ext fun w => ?_
    simpa [basisFreeMonoid_apply, map_list_prod, Function.comp_def] using H w.toList
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  exact LinearMap.congr_fun key a

/-- The left skew derivative `Lᵢ` is the only linear map that vanishes at `1` and satisfies the
boson relation for left multiplication by the generators. -/
theorem eq_halfRemove_of_generator_mul {i : I} {g : Half χ hχ →ₗ[R] Half χ hχ} (h1 : g 1 = 0)
    (hg : ∀ j x, g (halfGenerator χ hχ j * x) =
      (if i = j then x else 0) + χ i j • (halfGenerator χ hχ j * g x)) :
    g = (halfRemove χ hχ i).toLinearMap := by
  refine linearMap_ext_prod fun l => ?_
  induction l with
  | nil => simp [h1]
  | cons j l ih =>
    rw [SigmaDerivation.coe_toLinearMap] at ih ⊢
    rw [List.map_cons, List.prod_cons, hg, ih, halfRemove_generator_mul]

/-- The right skew derivative `Rᵢ` is the only linear map that vanishes at `1` and satisfies the
boson relation for right multiplication by the generators. -/
theorem eq_halfRemoveRight_of_mul_generator {i : I} {g : Half χ hχ →ₗ[R] Half χ hχ}
    (h1 : g 1 = 0)
    (hg : ∀ j x, g (x * halfGenerator χ hχ j) =
      (if i = j then x else 0) + χ i j • (g x * halfGenerator χ hχ j)) :
    g = halfRemoveRight χ hχ i := by
  refine linearMap_ext_prod fun l => ?_
  induction l using List.reverseRecOn with
  | nil => simp [h1]
  | append_singleton l j ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hg, ih,
      halfRemoveRight_mul_generator]

end TauCeti
