/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.Bialgebra.Primitive
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Skew-primitive elements and group-like elements

An element `a` of a coalgebra is `(g, h)`-skew-primitive when `Δ a = g ⊗ a + a ⊗ h` and
`ε a = 0`. For the coordinate Hopf algebra of an affine group and group-like elements `g` and `h`,
which are characters of the group, such an element is the off-diagonal coefficient of a
two-dimensional representation `[[g, a], [0, h]]`, an extension of the character `h` by the
character `g`. The element `g - h` is always `(g, h)`-skew-primitive; it is the coefficient of an
extension that splits.

This file relates skew-primitive elements at group-like elements to primitive elements, the
`(1, 1)`-skew-primitive ones, which for a coordinate Hopf algebra are the additive characters of
the group.

* In a bialgebra, multiplying on the left by a group-like element `u` carries
  `(g, h)`-skew-primitive elements to `(u g, u h)`-skew-primitive elements, and similarly on the
  right. In a Hopf algebra a group-like element `g` is invertible
  with inverse its antipode, so the `(g, g)`-skew-primitive elements are the multiples `g x` of the
  primitive elements `x`.
* In a cocommutative coalgebra over a field, a `(g, h)`-skew-primitive element with `g ≠ h` is a
  scalar multiple of `g - h`.

Together: in a cocommutative Hopf algebra over a field that has no nonzero primitive element,
every skew-primitive element at a group-like element `g` and an element `h` is a multiple of
`g - h`. In terms of representations, every extension of one character by another splits.

## Main declarations

* `Coalgebra.IsSkewPrimitiveElem.mul_left`, `Coalgebra.IsSkewPrimitiveElem.mul_right`:
  multiplication by a group-like element.
* `Coalgebra.IsSkewPrimitiveElem.isPrimitiveElem_antipode_mul`: in a Hopf algebra, a
  `(g, g)`-skew-primitive element is `g` times a primitive element.
* `Coalgebra.IsSkewPrimitiveElem.exists_eq_smul_sub`: in a cocommutative coalgebra over a field,
  a `(g, h)`-skew-primitive element with `g ≠ h` is a multiple of `g - h`.
* `Coalgebra.IsSkewPrimitiveElem.exists_eq_smul_sub_of_skewPrimitive_one_eq_bot`: in a
  cocommutative Hopf algebra over a field without nonzero primitive elements, every
  skew-primitive element at a group-like element `g` and an element `h` is a multiple of `g - h`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.18, where the last statement is the step
  showing that a commutative group without additive characters is of multiplicative type.
-/

public section

open scoped TensorProduct

namespace Coalgebra.IsSkewPrimitiveElem

section Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] {u g h a : A}

/-- In a bialgebra, left multiplication by a group-like element `u` carries a
`(g, h)`-skew-primitive element to a `(u * g, u * h)`-skew-primitive element. -/
theorem mul_left (hu : IsGroupLikeElem R u) (ha : IsSkewPrimitiveElem R g h a) :
    IsSkewPrimitiveElem R (u * g) (u * h) (u * a) where
  counit_eq_zero := by rw [Bialgebra.counit_mul, ha.counit_eq_zero, mul_zero]
  comul_eq_tmul_add_tmul := by
    rw [Bialgebra.comul_mul, hu.comul_eq_tmul_self, ha.comul_eq_tmul_add_tmul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- In a bialgebra, right multiplication by a group-like element `u` carries a
`(g, h)`-skew-primitive element to a `(g * u, h * u)`-skew-primitive element. -/
theorem mul_right (ha : IsSkewPrimitiveElem R g h a) (hu : IsGroupLikeElem R u) :
    IsSkewPrimitiveElem R (g * u) (h * u) (a * u) where
  counit_eq_zero := by rw [Bialgebra.counit_mul, ha.counit_eq_zero, zero_mul]
  comul_eq_tmul_add_tmul := by
    rw [Bialgebra.comul_mul, hu.comul_eq_tmul_self, ha.comul_eq_tmul_add_tmul, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

end Bialgebra

section HopfAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] {g a : A}

/-- In a Hopf algebra, a `(g, g)`-skew-primitive element at a group-like element `g` is `g` times
a primitive element: multiplying it by the inverse `antipode R g` of `g` gives a primitive
element. -/
theorem isPrimitiveElem_antipode_mul (hg : IsGroupLikeElem R g)
    (ha : IsSkewPrimitiveElem R g g a) :
    Bialgebra.IsPrimitiveElem R (HopfAlgebra.antipode R g * a) := by
  have h := ha.mul_left hg.antipode
  rwa [hg.antipode_mul_cancel] at h

end HopfAlgebra

section Cocomm

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [Coalgebra.IsCocomm k C] {g h a : C}

/-- **In a cocommutative coalgebra over a field, a `(g, h)`-skew-primitive element with `g ≠ h`
is a scalar multiple of `g - h`.** The elements `g` and `h` need not be group-like. -/
theorem exists_eq_smul_sub (ha : IsSkewPrimitiveElem k g h a) (hgh : g ≠ h) :
    ∃ c : k, a = c • (g - h) := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k (sub_ne_zero.mpr hgh)
  -- Cocommutativity exchanges the two terms of `Δ a = g ⊗ a + a ⊗ h`.
  have hcomm : (g - h) ⊗ₜ[k] a = a ⊗ₜ[k] (g - h) := by
    have h1 := Coalgebra.comm_comul (R := k) a
    rw [ha.comul_eq_tmul_add_tmul, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
      at h1
    rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_eq_sub_iff_add_eq_add]
    exact h1.symm
  -- Contract the first factor against a functional taking `g - h` to `1`.
  have h2 := congrArg (fun z ↦ TensorProduct.lid k C (ψ.rTensor C z)) hcomm
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hψ, one_smul] at h2
  exact ⟨ψ a, h2⟩

end Cocomm

section CocommHopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
  {g h a : H}

/-- **In a cocommutative Hopf algebra over a field without nonzero primitive elements, every
`(g, h)`-skew-primitive element with `g` group-like is a scalar multiple of `g - h`.** In
particular a `(g, g)`-skew-primitive element is zero. -/
theorem exists_eq_smul_sub_of_skewPrimitive_one_eq_bot
    (hP : skewPrimitive k (1 : H) 1 = ⊥) (hg : IsGroupLikeElem k g)
    (ha : IsSkewPrimitiveElem k g h a) : ∃ c : k, a = c • (g - h) := by
  obtain rfl | hgh := eq_or_ne g h
  · have h0 : HopfAlgebra.antipode k g * a = 0 :=
      (Submodule.eq_bot_iff _).mp hP _ (ha.isPrimitiveElem_antipode_mul hg)
    refine ⟨0, ?_⟩
    rw [zero_smul, ← one_mul a, ← hg.mul_antipode_cancel, mul_assoc, h0, mul_zero]
  · exact ha.exists_eq_smul_sub hgh

end CocommHopfAlgebra

end Coalgebra.IsSkewPrimitiveElem
