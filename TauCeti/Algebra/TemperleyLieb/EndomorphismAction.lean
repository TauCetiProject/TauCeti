/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Basic
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Morphisms killed by the Temperley–Lieb generators

Let the Temperley–Lieb algebra act on an object `X` of a linear category, by an algebra homomorphism
`ρ : TemperleyLieb R δ n →ₐ[R] End X`. On a morphism out of `X`, or into `X`, which the images of
all generators kill, every element `x` acts as the scalar `TemperleyLieb.aug x`.

For an action on an algebra by multiplication, the corresponding statements are
`TauCeti.TemperleyLieb.map_mul_eq_aug_smul_of_map_e_mul_eq_zero` and
`TauCeti.TemperleyLieb.mul_map_eq_aug_smul_of_mul_map_e_eq_zero`.

## Main results

* `TauCeti.TemperleyLieb.asHom_comp_eq_aug_smul`: the statement for morphisms out of `X`.
* `TauCeti.TemperleyLieb.comp_asHom_eq_aug_smul`: the statement for morphisms into `X`.
-/

public section

open CategoryTheory

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommSemiring R] {δ : R} {n : ℕ}
  {C : Type*} [Category* C] [Preadditive C] [Linear R C] {X W : C}

/-- If the images of the generators vanish before a morphism `r` out of `X`, then the
Temperley–Lieb algebra acts before `r` through its augmentation. -/
theorem asHom_comp_eq_aug_smul (ρ : TemperleyLieb R δ n →ₐ[R] End X) {r : X ⟶ W}
    (hr : ∀ i, (ρ (e δ i)).asHom ≫ r = 0) (x : TemperleyLieb R δ n) :
    (ρ x).asHom ≫ r = aug x • r := by
  induction x using TemperleyLieb.induction with
  | e i => rw [hr, aug_e, zero_smul]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, End.algebraMap_asHom, Linear.smul_comp, Category.id_comp,
      Algebra.algebraMap_self_apply]
  | add x y hx hy =>
    rw [map_add, map_add, add_smul, ← hx, ← hy, End.add_asHom, Preadditive.add_comp]
  | mul x y hx hy =>
    rw [map_mul, map_mul, End.mul_asHom, Category.assoc, hx, Linear.comp_smul, hy, smul_smul]

/-- If the images of the generators vanish after a morphism `r` into `X`, then the Temperley–Lieb
algebra acts after `r` through its augmentation. -/
theorem comp_asHom_eq_aug_smul (ρ : TemperleyLieb R δ n →ₐ[R] End X) {r : W ⟶ X}
    (hr : ∀ i, r ≫ (ρ (e δ i)).asHom = 0) (x : TemperleyLieb R δ n) :
    r ≫ (ρ x).asHom = aug x • r := by
  induction x using TemperleyLieb.induction with
  | e i => rw [hr, aug_e, zero_smul]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, End.algebraMap_asHom, Linear.comp_smul, Category.comp_id,
      Algebra.algebraMap_self_apply]
  | add x y hx hy =>
    rw [map_add, map_add, add_smul, ← hx, ← hy, End.add_asHom, Preadditive.comp_add]
  | mul x y hx hy =>
    rw [map_mul, map_mul, End.mul_asHom, ← Category.assoc, hy, Linear.smul_comp, hx, smul_smul,
      mul_comm]

end TauCeti.TemperleyLieb
