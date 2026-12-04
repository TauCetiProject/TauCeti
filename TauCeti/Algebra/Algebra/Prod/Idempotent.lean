/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebra maps out of `R × R` are idempotents

An `R`-algebra map `R × R →ₐ[R] A` is determined by the image `e` of the idempotent `(1, 0)`, and
every idempotent `e` of `A` arises, from `(a, b) ↦ a e + b (1 - e)`. Geometrically, morphisms
`Spec A ⟶ Spec R ⊔ Spec R` over `Spec R` are the decompositions of `Spec A` into two clopen
pieces.

## Main declarations

* `AlgHom.prodEquivIdempotent`: `(R × R →ₐ[R] A) ≃ {e : A // IsIdempotentElem e}`.
-/

public section

namespace AlgHom

variable {R : Type*} [CommSemiring R] (A : Type*) [CommRing A] [Algebra R A]

/-- **Algebra maps out of `R × R` are idempotents.** An `R`-algebra map `R × R →ₐ[R] A` is
determined by the idempotent image `e` of `(1, 0)`, and an idempotent `e` gives the algebra map
`(a, b) ↦ a e + b (1 - e)`.

The body is exposed so that the generated `simps` lemmas compute both directions. -/
@[expose, simps apply_coe symm_apply_apply]
noncomputable def prodEquivIdempotent : (R × R →ₐ[R] A) ≃ {e : A // IsIdempotentElem e} where
  toFun f := ⟨f (1, 0), by rw [IsIdempotentElem, ← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]⟩
  invFun e :=
    { toFun p := algebraMap R A p.1 * e + algebraMap R A p.2 * (1 - e)
      map_one' := by simp
      map_mul' p q := by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        linear_combination (algebraMap R A p.1 - algebraMap R A p.2) *
          (algebraMap R A q.2 - algebraMap R A q.1) * e.property.eq
      map_zero' := by simp
      map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      commutes' r := by
        simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        rw [← mul_add, add_sub_cancel, mul_one] }
  left_inv f := by
    ext ⟨a, b⟩
    have hp : ((a, b) : R × R) =
        algebraMap R (R × R) a * (1, 0) + algebraMap R (R × R) b * (0, 1) := by
      ext <;> simp
    have h01 : f (0, 1) = 1 - f (1, 0) := by
      rw [eq_sub_iff_add_eq, ← map_add, ← map_one f]
      congr 1
      ext <;> simp
    -- The round trip evaluates by the definition of the inverse map.
    change algebraMap R A a * f (1, 0) + algebraMap R A b * (1 - f (1, 0)) = f (a, b)
    rw [hp, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, h01]
  right_inv e := by ext; simp

end AlgHom
