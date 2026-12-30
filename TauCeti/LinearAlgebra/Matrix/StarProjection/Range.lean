/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Uniqueness of matrix star projections by fixed vectors and column ranges

Two matrix star projections over a star semiring with the same fixed vectors are equal
(`IsStarProjection.eq_of_forall_mulVec_eq_self_iff`), hence whenever their `Matrix.mulVecBilin`
ranges agree for any compatible scalar action (`IsStarProjection.eq_of_range_mulVecBilin_eq`).
Over a commutative star semiring, this specializes to `Matrix.mulVecLin`
(`IsStarProjection.eq_of_range_mulVecLin_eq`).
-/

public section

open Matrix

namespace IsStarProjection

variable {n R : Type*} [Fintype n]

/-- Two star projection matrices with the same fixed-point vectors are equal. -/
theorem eq_of_forall_mulVec_eq_self_iff [Semiring R] [StarRing R]
    {P Q : Matrix n n R} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : ∀ v, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  have hmul : ∀ {A B : Matrix n n R}, IsStarProjection B →
      (∀ v, B *ᵥ v = v → A *ᵥ v = v) → A * B = B := fun {A B} hB hBA =>
    ext_iff_mulVec.mpr fun v => by
      rw [← mulVec_mulVec]
      exact hBA (B *ᵥ v) (by rw [mulVec_mulVec, hB.isIdempotentElem.eq])
  have hPQ : P * Q = Q := hmul hQ fun v hv => (h v).2 hv
  have hQP : Q * P = P := hmul hP fun v hv => (h v).1 hv
  have hc := (hP.isStarProjection_mul_iff_commute hQ).mp (by rwa [hPQ])
  exact hQP.symm.trans (hc.eq.symm.trans hPQ)

/-- Two star projection matrices whose `mulVecBilin` ranges agree are equal. -/
theorem eq_of_range_mulVecBilin_eq (R S : Type*) {A : Type*}
    [Semiring R] [Semiring S] [Semiring A] [StarRing A] [Module R A] [Module S A]
    [SMulCommClass S R A] [SMulCommClass S A A] [IsScalarTower R A A]
    {P Q : Matrix n n A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : LinearMap.range (P.mulVecBilin R S) = LinearMap.range (Q.mulVecBilin R S)) :
    P = Q :=
  hP.eq_of_forall_mulVec_eq_self_iff hQ fun v => by
    simpa only [LinearMap.IsIdempotentElem.mem_range_iff (hP.isIdempotentElem.mulVecBilin R S),
      LinearMap.IsIdempotentElem.mem_range_iff (hQ.isIdempotentElem.mulVecBilin R S),
      mulVecBilin_apply] using SetLike.ext_iff.1 h v

/-- Two star projection matrices whose `mulVecLin` ranges agree are equal. -/
theorem eq_of_range_mulVecLin_eq [CommSemiring R] [StarRing R]
    {P Q : Matrix n n R} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q :=
  hP.eq_of_range_mulVecBilin_eq R R hQ h

end IsStarProjection
