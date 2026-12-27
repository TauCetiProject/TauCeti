/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Subfields of a quaternion algebra that stays a division algebra

Let `F` be a field, `B = ℍ[F,a,b]` and `f : K →ₐ[F] B` an embedding of a field `K`. If `E` is a
field over `F` such that `ℍ[E,a,b]` is a division algebra, then `E ⊗[F] K` has no zero divisors. It
is a field, because `K` is finite over `F`.

## Main results

* `TauCeti.QuaternionAlgebra.isField_tensorProduct_of_forall_isUnit`: `E ⊗[F] K` is a field if
  `ℍ[E,a,b]` is a division algebra.
* `TauCeti.QuaternionAlgebra.not_isSquare_of_forall_isUnit`: if moreover `x ∈ K` is not in
  `F` and `x * x = d` with `d ∈ F`, then `d` is not a square in `E`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Proposition 14.6.7.
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {a b : F}

/-- **Subfields stay fields where the quaternion algebra stays a division algebra.** If a field `K`
embeds in `ℍ[F,a,b]` and `ℍ[E,a,b]` is a division algebra for a field `E` over `F`, then `E ⊗[F] K`
is a field. -/
theorem isField_tensorProduct_of_forall_isUnit (f : K →ₐ[F] ℍ[F,a,b])
    (E : Type*) [Field E] [Algebra F E]
    (h : ∀ x : ℍ[E,algebraMap F E a,algebraMap F E b], x ≠ 0 → IsUnit x) :
    IsField (E ⊗[F] K) := by
  have : NoZeroDivisors ℍ[E,algebraMap F E a,algebraMap F E b] :=
    ⟨fun {x y} hxy ↦ (eq_or_ne x 0).imp_right fun hx ↦ (h x hx).mul_right_eq_zero.1 hxy⟩
  let e := baseChangeTwoParams F E a b
  have : NoZeroDivisors (E ⊗[F] ℍ[F,a,b]) :=
    e.injective.noZeroDivisors e (map_zero e) (map_mul e)
  have := isDomain_tensorProduct_of_injective_algHom f f.toRingHom.injective E
  -- `K` is finite over `F`, because it embeds in a finite-dimensional algebra
  have : Module.Finite F K := Module.Finite.of_injective f.toLinearMap f.toRingHom.injective
  exact isField_of_isIntegral_of_isField' (Field.toIsField E)

/-- If `F(√d)` embeds in `ℍ[F,a,b]` and `ℍ[E,a,b]` is a division algebra for a field `E` over `F`,
then `d` is not a square in `E`: here `x ∈ K` is not in `F` and `x * x = d`. -/
theorem not_isSquare_of_forall_isUnit (f : K →ₐ[F] ℍ[F,a,b])
    (E : Type*) [Field E] [Algebra F E]
    (h : ∀ x : ℍ[E,algebraMap F E a,algebraMap F E b], x ≠ 0 → IsUnit x)
    {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d : F} (hxd : x * x = algebraMap F K d) :
    ¬IsSquare (algebraMap F E d) := by
  have := (isField_tensorProduct_of_forall_isUnit f E h).isDomain
  exact not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd E

end TauCeti.QuaternionAlgebra
